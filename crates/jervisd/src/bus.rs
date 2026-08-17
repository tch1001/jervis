//! Private Unix NDJSON bus used by CLIs, native-agent adapters, and GUI providers.
//!
//! The containing directory is `0700` and the socket is `0600`, making the local uid the
//! credential. Every frame is versioned and length-bounded; concurrent replies share one
//! writer task so JSON lines can never interleave.

use std::io;
use std::os::unix::fs::PermissionsExt;
use std::path::Path;
use std::sync::Arc;
use std::time::Duration;

use anyhow::{Context, Result, bail};
use jervis_proto::{
    ClientFrame, MAX_FRAME_BYTES, Outcome, RpcRequest, ServerFrame, Target, Versioned,
    validate_request,
};
use tokio::io::{AsyncBufReadExt, AsyncWrite, AsyncWriteExt, BufReader};
use tokio::net::{UnixListener, UnixStream};
use tokio::sync::mpsc;

use crate::registry::ClientId;
use crate::router::{Caller, Router};

const CLIENT_QUEUE: usize = 128;

pub async fn serve(path: &Path, router: Arc<Router>) -> Result<()> {
    let listener = bind(path).await?;
    loop {
        let (stream, _) = listener.accept().await.context("accepting local client")?;
        let router = router.clone();
        tokio::spawn(async move {
            if let Err(error) = handle(stream, router).await {
                tracing::debug!(%error, "local bus client disconnected");
            }
        });
    }
}

async fn bind(path: &Path) -> Result<UnixListener> {
    if path.exists() {
        if UnixStream::connect(path).await.is_ok() {
            bail!("another jervisd is already listening on {}", path.display());
        }
        std::fs::remove_file(path)
            .with_context(|| format!("removing stale socket {}", path.display()))?;
    }
    if let Some(parent) = path.parent() {
        std::fs::create_dir_all(parent)?;
        std::fs::set_permissions(parent, std::fs::Permissions::from_mode(0o700))?;
    }
    let listener = UnixListener::bind(path)
        .with_context(|| format!("binding local bus {}", path.display()))?;
    std::fs::set_permissions(path, std::fs::Permissions::from_mode(0o600))?;
    Ok(listener)
}

async fn handle(stream: UnixStream, router: Arc<Router>) -> Result<()> {
    let (read_half, mut write_half) = stream.into_split();
    let (tx, mut rx) = mpsc::channel::<ServerFrame>(CLIENT_QUEUE);
    let client_id = router.registry().attach("anonymous".into(), tx.clone());
    let writer = tokio::spawn(async move {
        while let Some(frame) = rx.recv().await {
            if write_frame(&mut write_half, &Versioned::new(frame))
                .await
                .is_err()
            {
                break;
            }
        }
    });

    tx.send(ServerFrame::Welcome {
        node_id: router.node_id().into(),
        node_name: router.node_name().into(),
        version: env!("CARGO_PKG_VERSION").into(),
    })
    .await?;

    let result = read_loop(BufReader::new(read_half), &router, client_id, &tx).await;
    if let Some(capability) = router.registry().detach(client_id) {
        router.registry().publish(
            "capability.changed",
            &serde_json::json!({"capability": capability, "state": "gone"}),
        );
    }
    drop(tx);
    let _ = writer.await;
    result
}

async fn read_loop(
    mut reader: BufReader<tokio::net::unix::OwnedReadHalf>,
    router: &Arc<Router>,
    client_id: ClientId,
    tx: &mpsc::Sender<ServerFrame>,
) -> Result<()> {
    while let Some(versioned) = read_frame::<_, ClientFrame>(&mut reader).await? {
        if let Err(error) = versioned.validate_version() {
            tracing::warn!(%error, "local client used unsupported protocol version");
            break;
        }
        match versioned.frame {
            ClientFrame::Hello { name } => router.registry().rename(client_id, name),
            ClientFrame::Register {
                capability,
                methods,
                exclusive,
            } => match router
                .registry()
                .register(client_id, capability.clone(), methods, exclusive)
            {
                Ok(methods) => {
                    let dispatches_wakes = methods.iter().any(|method| method == "wake.dispatch");
                    router.registry().publish(
                        "capability.changed",
                        &serde_json::json!({"capability": capability, "state": "up"}),
                    );
                    tx.send(ServerFrame::Registered {
                        capability,
                        methods,
                    })
                    .await?;
                    if dispatches_wakes {
                        let router = router.clone();
                        tokio::spawn(async move {
                            router.retry_pending_wakes().await;
                        });
                    }
                }
                Err(error) => {
                    tx.send(ServerFrame::Rejected {
                        capability,
                        reason: error.to_string(),
                    })
                    .await?;
                }
            },
            ClientFrame::Subscribe { topics } => {
                router.registry().subscribe(client_id, topics);
                router.republish_pending_wakes();
            }
            ClientFrame::Result { id, outcome } => {
                router.registry().complete(client_id, id, outcome);
            }
            ClientFrame::Event { topic, payload } => {
                router.registry().publish(&topic, &payload);
            }
            ClientFrame::Call {
                id,
                target,
                method,
                params,
                idempotency_key,
                timeout_ms,
            } => {
                let request = RpcRequest {
                    id: id.to_string(),
                    target: Target::parse(&target),
                    method,
                    params,
                    idempotency_key,
                    timeout_ms,
                };
                if let Err(error) = validate_request(&request) {
                    tx.send(ServerFrame::Result {
                        id,
                        outcome: Outcome::err(error),
                    })
                    .await?;
                    continue;
                }
                let router = router.clone();
                let tx = tx.clone();
                tokio::spawn(async move {
                    let result = router
                        .call(
                            Caller::Local,
                            request.target,
                            &request.method,
                            request.params,
                            request.idempotency_key,
                            request.timeout_ms.map(Duration::from_millis),
                        )
                        .await;
                    let _ = tx
                        .send(ServerFrame::Result {
                            id,
                            outcome: Outcome::from(result),
                        })
                        .await;
                });
            }
        }
    }
    Ok(())
}

async fn write_frame<W, T>(writer: &mut W, frame: &T) -> io::Result<()>
where
    W: AsyncWrite + Unpin,
    T: serde::Serialize,
{
    let mut encoded = serde_json::to_vec(frame).map_err(io::Error::other)?;
    if encoded.len() > MAX_FRAME_BYTES {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "frame exceeds MAX_FRAME_BYTES",
        ));
    }
    encoded.push(b'\n');
    writer.write_all(&encoded).await?;
    writer.flush().await
}

async fn read_frame<R, T>(reader: &mut BufReader<R>) -> io::Result<Option<Versioned<T>>>
where
    R: tokio::io::AsyncRead + Unpin,
    T: serde::de::DeserializeOwned,
{
    let mut line = Vec::new();
    loop {
        let available = reader.fill_buf().await?;
        if available.is_empty() {
            if line.is_empty() {
                return Ok(None);
            }
            return Err(io::Error::new(
                io::ErrorKind::UnexpectedEof,
                "unterminated NDJSON frame",
            ));
        }
        let (take, finished) = match available.iter().position(|byte| *byte == b'\n') {
            Some(index) => (index + 1, true),
            None => (available.len(), false),
        };
        line.extend_from_slice(&available[..take]);
        reader.consume(take);
        let payload_len = line.len().saturating_sub(usize::from(finished));
        if payload_len > MAX_FRAME_BYTES {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "frame exceeds MAX_FRAME_BYTES",
            ));
        }
        if finished {
            break;
        }
    }
    while line
        .last()
        .is_some_and(|byte| *byte == b'\n' || *byte == b'\r')
    {
        line.pop();
    }
    serde_json::from_slice(&line)
        .map(Some)
        .map_err(|error| io::Error::new(io::ErrorKind::InvalidData, error))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::agents::AgentRegistry;
    use crate::audit::AuditLog;
    use crate::config::Config;
    use crate::idempotency::IdempotencyLedger;
    use crate::mesh::Mesh;
    use crate::notifications::NotificationHub;
    use crate::peers::PeerBook;
    use crate::registry::Registry;
    use crate::router::RouterParts;
    use crate::sessions::SessionManager;
    use crate::store::Store;
    use std::os::unix::fs::PermissionsExt;
    use tokio::net::UnixStream;

    fn test_router(root: &Path) -> Arc<Router> {
        Router::new(RouterParts {
            node_id: "test-node".into(),
            node_name: "test".into(),
            store: Store::open(&root.join("state")).unwrap(),
            peers: PeerBook::load(&root.join("peers.toml")).unwrap(),
            mesh: Mesh::disconnected(),
            registry: Registry::new(),
            sessions: SessionManager::new(Config::default().commands),
            notifications: NotificationHub::new(),
            audit: AuditLog::open(&root.join("audit.ndjson")).unwrap(),
            idempotency: IdempotencyLedger::open(&root.join("idempotency.json")).unwrap(),
            timeout: Duration::from_millis(250),
            agents: AgentRegistry::new(Duration::from_secs(120)),
        })
    }

    async fn connected() -> (tempfile::TempDir, UnixStream) {
        let directory = tempfile::tempdir().unwrap();
        let socket = directory.path().join("run/jervisd.sock");
        let router = test_router(directory.path());
        let path = socket.clone();
        tokio::spawn(async move {
            let _ = serve(&path, router).await;
        });
        for _ in 0..100 {
            if let Ok(stream) = UnixStream::connect(&socket).await {
                return (directory, stream);
            }
            tokio::time::sleep(Duration::from_millis(10)).await;
        }
        panic!("bus socket did not become ready");
    }

    #[tokio::test]
    async fn local_client_is_welcomed_and_can_call_node_info() {
        let (_directory, stream) = connected().await;
        let (read, mut write) = stream.into_split();
        let mut reader = BufReader::new(read);
        let welcome: Versioned<ServerFrame> = read_frame(&mut reader).await.unwrap().unwrap();
        assert!(matches!(welcome.frame, ServerFrame::Welcome { .. }));
        write_frame(
            &mut write,
            &Versioned::new(ClientFrame::Call {
                id: 7,
                target: "local".into(),
                method: "node.info".into(),
                params: serde_json::json!({}),
                idempotency_key: None,
                timeout_ms: None,
            }),
        )
        .await
        .unwrap();
        let response: Versioned<ServerFrame> = read_frame(&mut reader).await.unwrap().unwrap();
        let ServerFrame::Result { id, outcome } = response.frame else {
            panic!("expected result frame");
        };
        assert_eq!(id, 7);
        assert_eq!(outcome.into_result().unwrap()["name"], "test");
    }

    #[tokio::test]
    async fn socket_is_private() {
        let (directory, _stream) = connected().await;
        let mode = std::fs::metadata(directory.path().join("run/jervisd.sock"))
            .unwrap()
            .permissions()
            .mode()
            & 0o777;
        assert_eq!(mode, 0o600);
    }

    #[tokio::test]
    async fn oversized_unterminated_frames_are_rejected_without_unbounded_reading() {
        let bytes = vec![b'x'; MAX_FRAME_BYTES + 1];
        let mut reader = BufReader::new(std::io::Cursor::new(bytes));
        let result: io::Result<Option<Versioned<ClientFrame>>> = read_frame(&mut reader).await;
        assert_eq!(result.unwrap_err().kind(), io::ErrorKind::InvalidData);
    }
}
