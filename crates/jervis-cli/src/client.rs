//! Small reference client for the local versioned NDJSON bus.

use std::path::Path;

use anyhow::{Context, Result, bail};
use jervis_proto::{
    ClientFrame, MAX_FRAME_BYTES, Outcome, ServerFrame, Target, Versioned, decode_frame,
    method_requires_idempotency, new_id,
};
use serde::Serialize;
use serde_json::Value;
use tokio::io::{AsyncBufReadExt, AsyncWriteExt, BufReader};
use tokio::net::UnixStream;
use tokio::net::unix::{OwnedReadHalf, OwnedWriteHalf};

pub struct Client {
    reader: BufReader<OwnedReadHalf>,
    writer: OwnedWriteHalf,
    next_id: u64,
    pub node_id: String,
    pub node_name: String,
    pub daemon_version: String,
}

impl Client {
    /// Connect to the local daemon and complete the versioned client handshake.
    pub async fn connect(path: &Path, name: &str) -> Result<Self> {
        let stream = UnixStream::connect(path)
            .await
            .with_context(|| format!("connecting to {} — is jervisd running?", path.display()))?;
        let (read_half, writer) = stream.into_split();
        let mut client = Self {
            reader: BufReader::new(read_half),
            writer,
            next_id: 0,
            node_id: String::new(),
            node_name: String::new(),
            daemon_version: String::new(),
        };

        let welcome = client
            .next_frame()
            .await?
            .context("jervisd closed the local connection before its welcome")?;
        welcome.validate_version().map_err(anyhow::Error::new)?;
        match welcome.frame {
            ServerFrame::Welcome {
                node_id,
                node_name,
                version,
            } => {
                client.node_id = node_id;
                client.node_name = node_name;
                client.daemon_version = version;
            }
            other => bail!("expected daemon welcome, received {other:?}"),
        }
        client
            .send_frame(&Versioned::new(ClientFrame::Hello {
                name: name.to_owned(),
            }))
            .await?;
        Ok(client)
    }

    /// Send one request and wait for the response with its exact request id.
    pub async fn call(
        &mut self,
        target: Target,
        method: &str,
        params: Value,
        idempotency_key: Option<String>,
        timeout_ms: Option<u64>,
    ) -> Result<Value> {
        self.next_id = self.next_id.wrapping_add(1);
        let id = self.next_id;
        let idempotency_key = if method_requires_idempotency(method) {
            Some(idempotency_key.unwrap_or_else(new_id))
        } else {
            idempotency_key
        };
        self.send_frame(&Versioned::new(ClientFrame::Call {
            id,
            target: target.to_string(),
            method: method.to_owned(),
            params,
            idempotency_key,
            timeout_ms,
        }))
        .await?;

        loop {
            let frame = self
                .next_frame()
                .await?
                .context("jervisd closed the connection before replying")?;
            frame.validate_version().map_err(anyhow::Error::new)?;
            match frame.frame {
                ServerFrame::Result {
                    id: response_id,
                    outcome: response_outcome,
                } if response_id == id => {
                    return outcome(response_outcome);
                }
                // Events and responses for no longer interested requests can share a
                // connection. A one-shot caller ignores them rather than misattributing
                // them to this invocation.
                _ => {}
            }
        }
    }

    async fn send_frame<T: Serialize>(&mut self, frame: &Versioned<T>) -> Result<()> {
        let mut bytes = serde_json::to_vec(frame)?;
        anyhow::ensure!(
            bytes.len() <= MAX_FRAME_BYTES,
            "local RPC frame is too large"
        );
        bytes.push(b'\n');
        self.writer.write_all(&bytes).await?;
        self.writer.flush().await?;
        Ok(())
    }

    async fn next_frame(&mut self) -> Result<Option<Versioned<ServerFrame>>> {
        let mut bytes = Vec::new();
        let count = self.reader.read_until(b'\n', &mut bytes).await?;
        if count == 0 {
            return Ok(None);
        }
        decode_frame(&bytes).map(Some).map_err(anyhow::Error::new)
    }
}

fn outcome(outcome: Outcome) -> Result<Value> {
    outcome.into_result().map_err(anyhow::Error::new)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rpc_errors_remain_structured_in_cli_errors() {
        let error = jervis_proto::RpcError::forbidden("session.start");
        let result = outcome(Outcome::err(error)).unwrap_err();
        assert!(result.to_string().contains("forbidden"));
        assert!(result.to_string().contains("session.start"));
    }
}
