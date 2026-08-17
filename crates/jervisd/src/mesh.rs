//! Authenticated peer transport below the daemon router.
//!
//! Everything above [`Mesh`] speaks ordinary RPC values. Iroh identity, QUIC streams,
//! relay fallback, and handshake hooks are contained here so another encrypted transport
//! can implement [`Transport`] without changing a call site.

use std::collections::HashMap;
use std::future::Future;
use std::pin::Pin;
use std::sync::{Arc, Mutex};
use std::time::Duration;

use anyhow::{Context, Result};
use iroh::endpoint::{AfterHandshakeOutcome, Connection, EndpointHooks};
use iroh::protocol::{AcceptError, ProtocolHandler, Router as IrohRouter};
use iroh::{Endpoint, EndpointId, SecretKey};
use jervis_proto::{MAX_FRAME_BYTES, Outcome, RPC_ALPN, RpcError};
use serde::{Deserialize, Serialize};
use serde_json::Value;

use crate::config::Config;
use crate::peers::PeerBook;

const CLOSE_NOT_ALLOWED: u32 = 403;

type RpcFuture<'a> = Pin<Box<dyn Future<Output = Result<Value, RpcError>> + Send + 'a>>;
pub type InboundFuture<'a> = Pin<Box<dyn Future<Output = Outcome> + Send + 'a>>;

/// Network implementation boundary consumed by the router.
pub trait Transport: Send + Sync {
    fn call<'a>(
        &'a self,
        peer: EndpointId,
        method: &'a str,
        params: Value,
        idempotency_key: Option<String>,
        timeout: Duration,
    ) -> RpcFuture<'a>;
}

/// Callback used by the transport after authentication and frame validation.
pub trait InboundRpc: Send + Sync {
    fn call_from_peer<'a>(
        &'a self,
        peer: EndpointId,
        method: String,
        params: Value,
        idempotency_key: Option<String>,
        timeout: Duration,
    ) -> InboundFuture<'a>;
}

#[derive(Clone)]
pub struct Mesh {
    transport: Arc<dyn Transport>,
}

impl std::fmt::Debug for Mesh {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.debug_struct("Mesh").finish_non_exhaustive()
    }
}

impl Mesh {
    fn new(transport: Arc<dyn Transport>) -> Self {
        Self { transport }
    }

    pub fn disconnected() -> Self {
        Self::new(Arc::new(DisconnectedTransport))
    }

    pub async fn call(
        &self,
        peer: EndpointId,
        method: &str,
        params: Value,
        idempotency_key: Option<String>,
        timeout: Duration,
    ) -> Result<Value, RpcError> {
        self.transport
            .call(peer, method, params, idempotency_key, timeout)
            .await
    }
}

#[derive(Debug)]
struct DisconnectedTransport;

impl Transport for DisconnectedTransport {
    fn call<'a>(
        &'a self,
        peer: EndpointId,
        _method: &'a str,
        _params: Value,
        _idempotency_key: Option<String>,
        _timeout: Duration,
    ) -> RpcFuture<'a> {
        Box::pin(async move { Err(RpcError::unreachable(&peer.to_string())) })
    }
}

#[derive(Debug)]
struct IrohTransport {
    endpoint: Endpoint,
    peers: PeerBook,
    connections: Mutex<HashMap<EndpointId, Connection>>,
}

impl IrohTransport {
    async fn call_inner(&self, peer: EndpointId, request: MeshRequest) -> Result<Value, RpcError> {
        let body =
            serde_json::to_vec(&request).map_err(|error| RpcError::internal(error.to_string()))?;
        if body.len() > MAX_FRAME_BYTES {
            return Err(RpcError::bad_request("mesh request exceeds frame limit"));
        }

        let mut last_error = None;
        for attempt in 0..2 {
            let cached = attempt == 0 && self.has_cached(peer);
            let connection = match self.connection(peer, attempt > 0).await {
                Ok(connection) => connection,
                Err(error) => {
                    last_error = Some(error);
                    break;
                }
            };
            match round_trip(&connection, &body).await {
                Ok(value) => {
                    self.peers
                        .mark(peer, true, Some(connection_path(&connection)));
                    return Ok(value);
                }
                Err(error) => {
                    self.forget(peer);
                    last_error = Some(error);
                    if !cached {
                        break;
                    }
                }
            }
        }
        self.peers.mark(peer, false, None);
        Err(last_error.unwrap_or_else(|| RpcError::unreachable(&peer.to_string())))
    }

    async fn connection(
        &self,
        peer: EndpointId,
        force_fresh: bool,
    ) -> Result<Connection, RpcError> {
        if !force_fresh
            && let Some(connection) = self
                .connections
                .lock()
                .expect("connection cache poisoned")
                .get(&peer)
                .cloned()
            && connection.close_reason().is_none()
        {
            return Ok(connection);
        }
        self.forget(peer);
        let connection = self
            .endpoint
            .connect(peer, RPC_ALPN)
            .await
            .map_err(|error| RpcError::new("unreachable", error.to_string()))?;
        self.connections
            .lock()
            .expect("connection cache poisoned")
            .insert(peer, connection.clone());
        Ok(connection)
    }

    fn has_cached(&self, peer: EndpointId) -> bool {
        self.connections
            .lock()
            .expect("connection cache poisoned")
            .contains_key(&peer)
    }

    fn forget(&self, peer: EndpointId) {
        self.connections
            .lock()
            .expect("connection cache poisoned")
            .remove(&peer);
    }
}

impl Transport for IrohTransport {
    fn call<'a>(
        &'a self,
        peer: EndpointId,
        method: &'a str,
        params: Value,
        idempotency_key: Option<String>,
        timeout: Duration,
    ) -> RpcFuture<'a> {
        let request = MeshRequest {
            method: method.to_owned(),
            params,
            idempotency_key,
            timeout_ms: timeout.as_millis().try_into().unwrap_or(u64::MAX),
        };
        Box::pin(async move {
            tokio::time::timeout(timeout, self.call_inner(peer, request))
                .await
                .unwrap_or_else(|_| Err(RpcError::unreachable(&peer.to_string())))
        })
    }
}

#[derive(Debug, Serialize, Deserialize)]
struct MeshRequest {
    method: String,
    #[serde(default)]
    params: Value,
    #[serde(default)]
    idempotency_key: Option<String>,
    timeout_ms: u64,
}

#[derive(Debug, Serialize, Deserialize)]
struct MeshResponse {
    #[serde(flatten)]
    outcome: Outcome,
}

async fn round_trip(connection: &Connection, body: &[u8]) -> Result<Value, RpcError> {
    let (mut send, mut receive) = connection
        .open_bi()
        .await
        .map_err(|error| RpcError::new("stream_failed", error.to_string()))?;
    send.write_all(body)
        .await
        .map_err(|error| RpcError::new("stream_failed", error.to_string()))?;
    send.finish()
        .map_err(|error| RpcError::new("stream_failed", error.to_string()))?;
    let response = receive
        .read_to_end(MAX_FRAME_BYTES)
        .await
        .map_err(|error| RpcError::new("stream_failed", error.to_string()))?;
    let response: MeshResponse = serde_json::from_slice(&response)
        .map_err(|error| RpcError::new("bad_response", error.to_string()))?;
    response.outcome.into_result()
}

fn connection_path(connection: &Connection) -> String {
    let paths = connection.paths();
    let path = paths
        .iter()
        .find(|path| path.is_selected())
        .or_else(|| paths.iter().next());
    match path {
        Some(path) if path.is_ip() => "direct".into(),
        Some(path) if path.is_relay() => "relay".into(),
        Some(_) => "custom".into(),
        None => "unknown".into(),
    }
}

#[derive(Debug, Clone)]
struct AllowlistHook {
    peers: PeerBook,
}

impl EndpointHooks for AllowlistHook {
    async fn after_handshake<'a>(&'a self, connection: &'a Connection) -> AfterHandshakeOutcome {
        let peer = connection.remote_id();
        if self.peers.is_allowed(&peer) {
            AfterHandshakeOutcome::Accept
        } else {
            tracing::warn!(%peer, "rejected unknown peer before RPC decoding");
            AfterHandshakeOutcome::Reject {
                error_code: CLOSE_NOT_ALLOWED.into(),
                reason: b"peer is not allowlisted".to_vec(),
            }
        }
    }
}

#[derive(Clone)]
struct RpcProtocol {
    handler: Arc<dyn InboundRpc>,
    peers: PeerBook,
}

impl std::fmt::Debug for RpcProtocol {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("RpcProtocol")
            .finish_non_exhaustive()
    }
}

impl ProtocolHandler for RpcProtocol {
    async fn accept(&self, connection: Connection) -> Result<(), AcceptError> {
        let peer = connection.remote_id();
        self.peers
            .mark(peer, true, Some(connection_path(&connection)));
        loop {
            let (mut send, mut receive) = match connection.accept_bi().await {
                Ok(streams) => streams,
                Err(_) => return Ok(()),
            };
            let handler = self.handler.clone();
            tokio::spawn(async move {
                let outcome = match receive.read_to_end(MAX_FRAME_BYTES).await {
                    Ok(bytes) => match serde_json::from_slice::<MeshRequest>(&bytes) {
                        Ok(request) => {
                            handler
                                .call_from_peer(
                                    peer,
                                    request.method,
                                    request.params,
                                    request.idempotency_key,
                                    Duration::from_millis(request.timeout_ms),
                                )
                                .await
                        }
                        Err(error) => Outcome::err(RpcError::bad_request(error.to_string())),
                    },
                    Err(error) => Outcome::err(RpcError::new("stream_failed", error.to_string())),
                };
                let bytes = serde_json::to_vec(&MeshResponse { outcome }).unwrap_or_else(|_| {
                    b"{\"error\":{\"code\":\"internal\",\"message\":\"encode failed\",\"retryable\":false}}".to_vec()
                });
                if send.write_all(&bytes).await.is_ok() {
                    let _ = send.finish();
                }
            });
        }
    }
}

/// Owns the endpoint and its inbound protocol task for orderly shutdown.
pub struct MeshHandle {
    pub mesh: Mesh,
    endpoint: Option<Endpoint>,
    router: Option<IrohRouter>,
}

impl MeshHandle {
    pub fn serve(&mut self, handler: Arc<dyn InboundRpc>, peers: PeerBook) {
        let Some(endpoint) = &self.endpoint else {
            return;
        };
        self.router = Some(
            IrohRouter::builder(endpoint.clone())
                .accept(RPC_ALPN, RpcProtocol { handler, peers })
                .spawn(),
        );
    }

    pub async fn shutdown(self) {
        if let Some(router) = self.router {
            let _ = router.shutdown().await;
        }
        if let Some(endpoint) = self.endpoint {
            endpoint.close().await;
        }
    }
}

pub async fn build(config: &Config, secret_key: SecretKey, peers: PeerBook) -> Result<MeshHandle> {
    if !config.mesh {
        return Ok(MeshHandle {
            mesh: Mesh::disconnected(),
            endpoint: None,
            router: None,
        });
    }
    let endpoint = Endpoint::builder(iroh::endpoint::presets::N0)
        .secret_key(secret_key)
        .alpns(vec![RPC_ALPN.to_vec()])
        .hooks(AllowlistHook {
            peers: peers.clone(),
        })
        .bind()
        .await
        .context("binding iroh endpoint")?;
    if config.mdns {
        // iroh's N0 preset supplies internet discovery. LAN mDNS is intentionally a
        // plug-in seam until it can be included without growing the embedded binary.
        tracing::debug!("mDNS requested; using configured iroh discovery services");
    }
    let transport = Arc::new(IrohTransport {
        endpoint: endpoint.clone(),
        peers,
        connections: Mutex::new(HashMap::new()),
    });
    Ok(MeshHandle {
        mesh: Mesh::new(transport),
        endpoint: Some(endpoint),
        router: None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[tokio::test]
    async fn disconnected_transport_fails_immediately() {
        let peer = SecretKey::generate().public();
        let error = Mesh::disconnected()
            .call(
                peer,
                "node.info",
                Value::Null,
                None,
                Duration::from_millis(10),
            )
            .await
            .unwrap_err();
        assert_eq!(error.code, "unreachable");
    }
}
