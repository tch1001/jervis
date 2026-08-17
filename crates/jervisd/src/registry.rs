//! Live local capability registry and bounded provider dispatch.
//!
//! Adapters are ordinary Unix-bus clients. They advertise namespaced methods, receive
//! routed requests, and answer on the same connection. Bounded `try_send` plus router
//! timeouts ensure a wedged desktop adapter cannot wedge a headless daemon.

use std::collections::HashMap;
use std::sync::{Arc, Mutex};

use jervis_proto::{Outcome, RpcError, ServerFrame};
use tokio::sync::{mpsc, oneshot};

pub type ClientId = u64;
pub type ClientTx = mpsc::Sender<ServerFrame>;

#[derive(Debug)]
struct Client {
    name: String,
    tx: ClientTx,
    capability: Option<String>,
    methods: Vec<String>,
    subscriptions: Vec<String>,
}

#[derive(Debug)]
struct Pending {
    owner: ClientId,
    reply: oneshot::Sender<Outcome>,
}

#[derive(Debug, Default)]
struct Inner {
    next_client_id: ClientId,
    next_call_id: u64,
    clients: HashMap<ClientId, Client>,
    methods: HashMap<String, ClientId>,
    pending: HashMap<u64, Pending>,
}

#[derive(Debug, Clone, Default)]
pub struct Registry {
    inner: Arc<Mutex<Inner>>,
}

pub enum DispatchStart {
    Sent {
        call_id: u64,
        reply: oneshot::Receiver<Outcome>,
    },
    NoProvider,
    ProviderGone,
}

impl Registry {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn attach(&self, name: String, tx: ClientTx) -> ClientId {
        let mut inner = self.lock();
        inner.next_client_id = inner.next_client_id.saturating_add(1);
        let id = inner.next_client_id;
        inner.clients.insert(
            id,
            Client {
                name,
                tx,
                capability: None,
                methods: Vec::new(),
                subscriptions: Vec::new(),
            },
        );
        id
    }

    pub fn rename(&self, id: ClientId, name: String) {
        if let Some(client) = self.lock().clients.get_mut(&id) {
            client.name = name;
        }
    }

    pub fn detach(&self, id: ClientId) -> Option<String> {
        let mut inner = self.lock();
        let client = inner.clients.remove(&id)?;
        for method in &client.methods {
            if inner.methods.get(method) == Some(&id) {
                inner.methods.remove(method);
            }
        }
        let pending: Vec<_> = inner
            .pending
            .iter()
            .filter_map(|(call_id, request)| (request.owner == id).then_some(*call_id))
            .collect();
        for call_id in pending {
            if let Some(request) = inner.pending.remove(&call_id) {
                let _ = request.reply.send(Outcome::err(RpcError::new(
                    "provider_gone",
                    "capability provider disconnected",
                )));
            }
        }
        client.capability
    }

    pub fn register(
        &self,
        id: ClientId,
        capability: String,
        methods: Vec<String>,
        exclusive: bool,
    ) -> Result<Vec<String>, RpcError> {
        if capability.trim().is_empty() {
            return Err(RpcError::bad_request("capability name is empty"));
        }
        if methods
            .iter()
            .any(|method| method.trim().is_empty() || !method.contains('.'))
        {
            return Err(RpcError::bad_request(
                "provider methods must use namespace.verb names",
            ));
        }
        let mut inner = self.lock();
        if exclusive
            && let Some((_, current)) = inner.clients.iter().find(|(other, current)| {
                **other != id && current.capability.as_deref() == Some(&capability)
            })
        {
            return Err(RpcError::conflict(format!(
                "capability `{capability}` is already provided by `{}`",
                current.name
            )));
        }
        let client = inner
            .clients
            .get_mut(&id)
            .ok_or_else(|| RpcError::internal("provider disconnected while registering"))?;
        client.capability = Some(capability);
        for method in &methods {
            if !client.methods.contains(method) {
                client.methods.push(method.clone());
            }
        }
        let claimed = client.methods.clone();
        for method in methods {
            inner.methods.insert(method, id);
        }
        Ok(claimed)
    }

    pub fn subscribe(&self, id: ClientId, topics: Vec<String>) {
        if let Some(client) = self.lock().clients.get_mut(&id) {
            for topic in topics {
                if !client.subscriptions.contains(&topic) {
                    client.subscriptions.push(topic);
                }
            }
        }
    }

    pub fn dispatch(
        &self,
        method: &str,
        params: serde_json::Value,
        idempotency_key: Option<String>,
    ) -> DispatchStart {
        let mut inner = self.lock();
        let Some(&client_id) = inner.methods.get(method) else {
            return DispatchStart::NoProvider;
        };
        inner.next_call_id = inner.next_call_id.saturating_add(1);
        let call_id = inner.next_call_id;
        let Some(client) = inner.clients.get(&client_id) else {
            return DispatchStart::NoProvider;
        };
        if client
            .tx
            .try_send(ServerFrame::Call {
                id: call_id,
                method: method.to_owned(),
                params,
                idempotency_key,
            })
            .is_err()
        {
            return DispatchStart::ProviderGone;
        }
        let (reply, receiver) = oneshot::channel();
        inner.pending.insert(
            call_id,
            Pending {
                owner: client_id,
                reply,
            },
        );
        DispatchStart::Sent {
            call_id,
            reply: receiver,
        }
    }

    pub fn has_method(&self, method: &str) -> bool {
        self.lock().methods.contains_key(method)
    }

    pub fn complete(&self, client_id: ClientId, call_id: u64, outcome: Outcome) {
        let mut inner = self.lock();
        if inner.pending.get(&call_id).map(|pending| pending.owner) != Some(client_id) {
            return;
        }
        if let Some(pending) = inner.pending.remove(&call_id) {
            let _ = pending.reply.send(outcome);
        }
    }

    pub fn abandon(&self, call_id: u64) {
        self.lock().pending.remove(&call_id);
    }

    pub fn publish(&self, topic: &str, payload: &serde_json::Value) {
        let frame = ServerFrame::Event {
            topic: topic.to_owned(),
            payload: payload.clone(),
        };
        let inner = self.lock();
        for client in inner.clients.values() {
            if client
                .subscriptions
                .iter()
                .any(|pattern| topic_matches(pattern, topic))
            {
                let _ = client.tx.try_send(frame.clone());
            }
        }
    }

    pub fn capabilities(&self) -> Vec<jervis_proto::Capability> {
        let inner = self.lock();
        let mut capabilities: Vec<_> = inner
            .clients
            .values()
            .filter_map(|client| {
                client
                    .capability
                    .as_ref()
                    .map(|name| jervis_proto::Capability {
                        name: name.clone(),
                        methods: client.methods.clone(),
                        attributes: Default::default(),
                    })
            })
            .collect();
        capabilities.sort_by(|a, b| a.name.cmp(&b.name));
        capabilities
    }

    fn lock(&self) -> std::sync::MutexGuard<'_, Inner> {
        self.inner.lock().expect("capability registry poisoned")
    }
}

pub fn topic_matches(pattern: &str, topic: &str) -> bool {
    match pattern.strip_suffix('*') {
        Some(prefix) => topic.starts_with(prefix),
        None => pattern == topic,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[tokio::test]
    async fn a_registered_provider_receives_and_completes_a_call() {
        let registry = Registry::new();
        let (tx, mut rx) = mpsc::channel(2);
        let client = registry.attach("gui".into(), tx);
        registry
            .register(client, "gui".into(), vec!["gui.open".into()], true)
            .unwrap();
        let DispatchStart::Sent { call_id, reply } =
            registry.dispatch("gui.open", json!({}), Some("once".into()))
        else {
            panic!("provider was not dispatched");
        };
        assert!(matches!(rx.recv().await.unwrap(), ServerFrame::Call { .. }));
        registry.complete(client, call_id, Outcome::ok(json!({"opened": true})));
        assert_eq!(reply.await.unwrap().into_result().unwrap()["opened"], true);
    }

    #[test]
    fn subscriptions_accept_exact_and_prefix_topics() {
        assert!(topic_matches("agent.*", "agent.detected"));
        assert!(topic_matches("wake.requested", "wake.requested"));
        assert!(!topic_matches("agent.*", "work.updated"));
    }
}
