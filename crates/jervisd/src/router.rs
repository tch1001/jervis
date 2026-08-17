//! One authorization, idempotency, audit, and dispatch path for local and remote calls.
//!
//! A surface never needs to know whether a target is this process, a local adapter, or
//! another device. Peer scope checks and mutation controls happen before either built-ins
//! or providers, so adding a provider cannot create a bypass around daemon policy.

use std::path::PathBuf;
use std::sync::Arc;
use std::time::Duration;

use iroh::EndpointId;
use jervis_proto::methods;
use jervis_proto::{
    ActorRef, Agent, AgentAddress, AgentStatus, DeliveryStatus, Device, DeviceKind, InboxKind,
    InboxMessage, Outcome, Priority, Reachability, RpcError, Session, SessionKind, SessionStatus,
    Target, WakeChannel, WakeRequest, WakeStatus, WakeTarget, WorkEvent, WorkEventKind, WorkItem,
    WorkStatus, WorkspaceRef, method_requires_idempotency, new_id, now_ms, scope_allows,
};
use serde::Deserialize;
use serde::de::DeserializeOwned;
use serde_json::{Value, json};
use uuid::Uuid;

use crate::agents::AgentRegistry;
use crate::audit::AuditLog;
use crate::idempotency::{Begin, IdempotencyLedger};
use crate::mesh::{InboundFuture, InboundRpc, Mesh};
use crate::notifications::NotificationHub;
use crate::peers::{PeerBook, PeerEntry};
use crate::registry::{DispatchStart, Registry};
use crate::sessions::{SessionManager, SessionView};
use crate::store::{ProjectionOptions, Store};

const DEFAULT_LEASE_SECS: u64 = 20 * 60;
const MAX_LEASE_SECS: u64 = 24 * 60 * 60;
const MAX_PERSISTED_RPC_BYTES: usize = 1024 * 1024;
const MAX_PERSISTED_STRING_BYTES: usize = 256 * 1024;
const LOCAL_ONLY: &[&str] = &["peer.add", "peer.remove", "agent.heartbeat"];

#[derive(Debug, Clone)]
pub enum Caller {
    Local,
    Peer(EndpointId),
}

impl Caller {
    fn key(&self) -> String {
        match self {
            Self::Local => "local".into(),
            Self::Peer(peer) => format!("peer:{peer}"),
        }
    }

    fn device_id(&self, local_id: &str) -> String {
        match self {
            Self::Local => local_id.to_owned(),
            Self::Peer(peer) => peer.to_string(),
        }
    }

    fn is_local(&self) -> bool {
        matches!(self, Self::Local)
    }
}

pub struct RouterParts {
    pub node_id: String,
    pub node_name: String,
    pub store: Store,
    pub peers: PeerBook,
    pub mesh: Mesh,
    pub registry: Registry,
    pub sessions: SessionManager,
    pub notifications: NotificationHub,
    pub audit: AuditLog,
    pub idempotency: IdempotencyLedger,
    pub timeout: Duration,
    pub agents: AgentRegistry,
}

#[derive(Debug)]
pub struct Router {
    node_id: String,
    node_name: String,
    store: Store,
    peers: PeerBook,
    mesh: Mesh,
    registry: Registry,
    sessions: SessionManager,
    notifications: NotificationHub,
    audit: AuditLog,
    idempotency: IdempotencyLedger,
    timeout: Duration,
    agents: AgentRegistry,
}

impl Router {
    pub fn new(parts: RouterParts) -> Arc<Self> {
        Arc::new(Self {
            node_id: parts.node_id,
            node_name: parts.node_name,
            store: parts.store,
            peers: parts.peers,
            mesh: parts.mesh,
            registry: parts.registry,
            sessions: parts.sessions,
            notifications: parts.notifications,
            audit: parts.audit,
            idempotency: parts.idempotency,
            timeout: parts.timeout,
            agents: parts.agents,
        })
    }

    pub fn node_id(&self) -> &str {
        &self.node_id
    }

    pub fn node_name(&self) -> &str {
        &self.node_name
    }

    pub fn registry(&self) -> &Registry {
        &self.registry
    }

    pub fn peers(&self) -> &PeerBook {
        &self.peers
    }

    pub fn device(&self) -> Device {
        Device {
            id: self.node_id.clone(),
            name: self.node_name.clone(),
            kind: DeviceKind::Unknown,
            platform: std::env::consts::OS.into(),
            architecture: std::env::consts::ARCH.into(),
            daemon_version: env!("CARGO_PKG_VERSION").into(),
            reachability: Reachability::Online,
            capabilities: self.registry.capabilities(),
            labels: Default::default(),
            last_seen_ms: now_ms(),
        }
    }

    /// Re-emits unexpired durable wake requests after a subscriber connects.
    ///
    /// Event delivery is at-least-once; consumers deduplicate by the stable request id.
    pub fn republish_pending_wakes(&self) {
        let timestamp = now_ms();
        for wake in self.store.wakes().into_iter().filter(|wake| {
            matches!(wake.status, WakeStatus::Pending | WakeStatus::Dispatched)
                && wake
                    .request
                    .expires_at_ms
                    .is_none_or(|expiry| expiry > timestamp)
        }) {
            if let Ok(payload) = to_value(&wake.request) {
                self.registry.publish("wake.requested", &payload);
            }
        }
    }

    /// Retries pending wakes when a `wake.dispatch` provider comes online.
    pub async fn retry_pending_wakes(&self) {
        let timestamp = now_ms();
        for wake in self.store.wakes().into_iter().filter(|wake| {
            matches!(wake.status, WakeStatus::Pending | WakeStatus::Dispatched)
                && wake
                    .request
                    .expires_at_ms
                    .is_none_or(|expiry| expiry > timestamp)
        }) {
            let request_id = wake.request.id.clone();
            let payload = match to_value(wake.request) {
                Ok(value) => value,
                Err(error) => {
                    tracing::error!(%error, %request_id, "could not encode pending wake");
                    continue;
                }
            };
            let result = self
                .dispatch_provider(
                    "wake.dispatch",
                    payload,
                    Some(format!("wake-retry:{request_id}")),
                    Some(self.timeout),
                )
                .await;
            if let Err(error) = self.store.complete_wake(
                &request_id,
                result.is_ok(),
                result.as_ref().err().map(ToString::to_string),
                format!("wake-retry-complete:{request_id}"),
            ) {
                tracing::error!(%error, %request_id, "could not persist retried wake outcome");
            }
        }
    }

    pub async fn call(
        &self,
        caller: Caller,
        target: Target,
        method: &str,
        params: Value,
        idempotency_key: Option<String>,
        timeout: Option<Duration>,
    ) -> Result<Value, RpcError> {
        match target {
            Target::Local => {
                self.call_here(caller, method, params, idempotency_key, timeout)
                    .await
            }
            Target::Device(target) if target == self.node_id || target == self.node_name => {
                self.call_here(caller, method, params, idempotency_key, timeout)
                    .await
            }
            Target::Device(target) => {
                if !caller.is_local() {
                    return Err(RpcError::new(
                        "no_relaying",
                        "a peer cannot route through this device to a third device",
                    ));
                }
                let peer = self
                    .peers
                    .resolve(&target)
                    .ok_or_else(|| RpcError::unreachable(&target))?;
                self.mesh
                    .call(
                        peer,
                        method,
                        params,
                        idempotency_key,
                        timeout.unwrap_or(self.timeout),
                    )
                    .await
            }
            Target::All => {
                if !caller.is_local() {
                    return Err(RpcError::new(
                        "no_relaying",
                        "a peer cannot broadcast through another device",
                    ));
                }
                if is_mutation(method) {
                    return Err(RpcError::bad_request(
                        "mutating calls cannot use the `all` target",
                    ));
                }
                self.call_all(method, params, timeout).await
            }
        }
    }

    async fn call_all(
        &self,
        method: &str,
        params: Value,
        timeout: Option<Duration>,
    ) -> Result<Value, RpcError> {
        let mut results = serde_json::Map::new();
        results.insert(
            self.node_name.clone(),
            outcome_json(
                self.call_here(Caller::Local, method, params.clone(), None, timeout)
                    .await,
            ),
        );
        let mut calls = tokio::task::JoinSet::new();
        for peer in self.peers.ids() {
            let mesh = self.mesh.clone();
            let method = method.to_owned();
            let params = params.clone();
            let deadline = timeout.unwrap_or(self.timeout);
            calls.spawn(async move {
                let result = mesh.call(peer, &method, params, None, deadline).await;
                (peer.to_string(), result)
            });
        }
        while let Some(joined) = calls.join_next().await {
            match joined {
                Ok((peer, result)) => {
                    let name = peer
                        .parse::<EndpointId>()
                        .ok()
                        .and_then(|id| self.peers.name_of(&id))
                        .unwrap_or(peer);
                    results.insert(name, outcome_json(result));
                }
                Err(error) => {
                    results.insert(
                        "join_error".into(),
                        outcome_json(Err(RpcError::internal(error.to_string()))),
                    );
                }
            }
        }
        Ok(Value::Object(results))
    }

    async fn call_here(
        &self,
        caller: Caller,
        method: &str,
        params: Value,
        idempotency_key: Option<String>,
        timeout: Option<Duration>,
    ) -> Result<Value, RpcError> {
        if let Caller::Peer(peer) = &caller {
            if LOCAL_ONLY.contains(&method) {
                return Err(RpcError::new(
                    "local_only",
                    format!("`{method}` may only be called locally"),
                ));
            }
            if !scope_allows(&self.peers.scopes(peer), method) {
                return Err(RpcError::forbidden(method));
            }
        }

        if !is_mutation(method) {
            return self
                .execute_here(&caller, method, params, None, timeout)
                .await;
        }

        validate_persistent_content(method, &params)?;

        let key = idempotency_key
            .as_deref()
            .filter(|key| !key.trim().is_empty())
            .ok_or_else(|| RpcError::bad_request("mutating method requires idempotency_key"))?;
        let caller_key = caller.key();
        if let Some(outcome) = self.store.lookup_outcome(&caller_key, method, key) {
            return outcome.into_result();
        }
        let guard = match self.idempotency.begin(&caller_key, method, key)? {
            Begin::Replay(outcome) => return outcome.into_result(),
            Begin::Execute(guard) => guard,
        };
        let subject = audit_subject(&params);
        self.audit
            .record(&caller_key, method, subject.clone(), key, "started")
            .map_err(|error| RpcError::internal(format!("audit unavailable: {error}")))?;

        let result = self
            .execute_here(
                &caller,
                method,
                params,
                Some(scoped_effect_key(&caller_key, method, key)),
                timeout,
            )
            .await;
        let outcome = Outcome::from(result);
        let audit_outcome = outcome
            .error
            .as_ref()
            .map_or("ok", |error| error.code.as_str());
        if let Err(error) = self
            .audit
            .record(&caller_key, method, subject, key, audit_outcome)
        {
            tracing::error!(%error, %method, "could not append completion audit event");
        }
        if let Err(error) = self
            .store
            .remember_outcome(&caller_key, method, key, outcome.clone())
        {
            tracing::error!(%error, %method, "could not append durable RPC outcome");
        }
        guard.finish(outcome)?.into_result()
    }

    async fn execute_here(
        &self,
        caller: &Caller,
        method: &str,
        params: Value,
        effect_key: Option<String>,
        timeout: Option<Duration>,
    ) -> Result<Value, RpcError> {
        match method {
            methods::NODE_INFO => to_value(self.device()),
            methods::MESH_PEERS => to_value(self.peers.list()),
            methods::DEVICE_LIST => self.device_list(),
            methods::AGENT_LIST => to_value(self.agents()),
            methods::AGENT_GET => self.agent_get(params),
            methods::AGENT_REGISTER => {
                self.agent_register(caller, params, required_key(effect_key)?)
            }
            "agent.heartbeat" => self.agent_heartbeat(params),
            methods::SESSION_LIST => self.session_list().await,
            methods::SESSION_GET => self.session_get(params).await,
            methods::SESSION_START => {
                self.session_start(caller, params, required_key(effect_key)?)
                    .await
            }
            methods::SESSION_SEND => self.session_send(params, effect_key, timeout).await,
            methods::SESSION_STOP => self.session_stop(params, effect_key, timeout).await,
            methods::SESSION_HELP_LOGIN => {
                reject_secret_fields(&params)?;
                let request = parse::<HelpLoginParams>(params)?;
                self.dispatch_provider(
                    method,
                    json!({"session_id": request.session_id}),
                    effect_key,
                    timeout,
                )
                .await
            }
            "session.observe" => self.session_observe(caller, params, required_key(effect_key)?),
            methods::WORK_CREATE => self.work_create(caller, params, required_key(effect_key)?),
            methods::WORK_GET => self.work_get(params),
            methods::WORK_LIST => self.work_list(params),
            methods::WORK_EVENTS => self.work_events(params),
            methods::WORK_APPEND_EVENT => {
                self.work_append(caller, params, required_key(effect_key)?)
            }
            methods::WORK_CLAIM => self.work_claim(caller, params, required_key(effect_key)?),
            methods::WORK_RENEW => self.work_renew(caller, params, required_key(effect_key)?),
            methods::WORK_RELEASE => self.work_release(caller, params, required_key(effect_key)?),
            methods::WORK_CONTEXT => self.work_context(params),
            methods::INBOX_SEND => self.inbox_send(caller, params, required_key(effect_key)?),
            methods::INBOX_LIST => self.inbox_list(params),
            methods::INBOX_ACK => self.inbox_ack(params, required_key(effect_key)?),
            methods::WAKE_SEND => {
                self.wake_send(caller, params, required_key(effect_key)?, timeout)
                    .await
            }
            "peer.add" => self.peer_add(params),
            "peer.remove" => self.peer_remove(params),
            _ => {
                self.dispatch_provider(method, params, effect_key, timeout)
                    .await
            }
        }
    }

    async fn dispatch_provider(
        &self,
        method: &str,
        params: Value,
        idempotency_key: Option<String>,
        timeout: Option<Duration>,
    ) -> Result<Value, RpcError> {
        match self.registry.dispatch(method, params, idempotency_key) {
            DispatchStart::NoProvider => Err(RpcError::no_such_method(method)),
            DispatchStart::ProviderGone => Err(RpcError::new(
                "provider_gone",
                format!("provider for `{method}` is not responding"),
            )),
            DispatchStart::Sent { call_id, reply } => {
                let deadline = timeout.unwrap_or(self.timeout);
                match tokio::time::timeout(deadline, reply).await {
                    Ok(Ok(outcome)) => outcome.into_result(),
                    Ok(Err(_)) => Err(RpcError::new(
                        "provider_gone",
                        format!("provider for `{method}` disconnected"),
                    )),
                    Err(_) => {
                        self.registry.abandon(call_id);
                        Err(RpcError::new(
                            "timeout",
                            format!("`{method}` did not answer within {deadline:?}"),
                        ))
                    }
                }
            }
        }
    }

    fn device_list(&self) -> Result<Value, RpcError> {
        let mut devices = self.store.devices();
        devices.retain(|device| device.id != self.node_id);
        devices.push(self.device());
        for peer in self.peers.list() {
            if devices.iter().any(|device| device.id == peer.entry.id) {
                continue;
            }
            devices.push(Device {
                id: peer.entry.id,
                name: peer.entry.name,
                kind: DeviceKind::Unknown,
                platform: String::new(),
                architecture: String::new(),
                daemon_version: String::new(),
                reachability: if peer.status.reachable {
                    Reachability::Online
                } else if peer.status.failures > 0 {
                    Reachability::Asleep
                } else {
                    Reachability::Unknown
                },
                capabilities: vec![],
                labels: Default::default(),
                last_seen_ms: peer
                    .status
                    .last_seen_unix_ms
                    .and_then(|value| value.try_into().ok())
                    .unwrap_or_default(),
            });
        }
        devices.sort_by(|a, b| a.name.cmp(&b.name));
        to_value(devices)
    }

    fn agent_get(&self, params: Value) -> Result<Value, RpcError> {
        let id = parse::<IdParam>(params)?.id;
        self.agents()
            .into_iter()
            .find(|agent| agent.id == id)
            .ok_or_else(|| RpcError::not_found("agent", &id))
            .and_then(to_value)
    }

    fn agents(&self) -> Vec<Agent> {
        let live = self.agents.list();
        let mut agents: Vec<_> = self
            .store
            .agents()
            .into_iter()
            .map(|mut agent| {
                if let Some(current) = live.iter().find(|current| current.id == agent.id) {
                    return current.clone();
                }
                if !matches!(agent.status, AgentStatus::LoggedOut | AgentStatus::Stopped) {
                    agent.status = AgentStatus::Stopped;
                }
                agent
            })
            .collect();
        for current in live {
            if !agents.iter().any(|agent| agent.id == current.id) {
                agents.push(current);
            }
        }
        agents
    }

    fn agent_register(
        &self,
        caller: &Caller,
        params: Value,
        key: String,
    ) -> Result<Value, RpcError> {
        let mut agent = parse::<AgentRegisterParams>(params)?.agent;
        if agent.id.trim().is_empty() || agent.name.trim().is_empty() {
            return Err(RpcError::bad_request("agent id and name are required"));
        }
        agent.device_id = caller.device_id(&self.node_id);
        let timestamp = now_ms();
        if agent.discovered_at_ms == 0 {
            agent.discovered_at_ms = timestamp;
        }
        agent = self.agents.announce(agent);
        self.store
            .upsert_agent(agent.clone(), key)
            .map_err(domain_error)?;
        self.registry
            .publish("agent.observed", &to_value(agent.clone())?);
        to_value(agent)
    }

    fn agent_heartbeat(&self, params: Value) -> Result<Value, RpcError> {
        let id = parse::<AgentHeartbeatParams>(params)?.agent_id;
        if let Some(agent) = self.agents.heartbeat(&id) {
            return to_value(agent);
        }
        let agent = self
            .store
            .agents()
            .into_iter()
            .find(|agent| agent.id == id)
            .ok_or_else(|| RpcError::not_found("agent", &id))?;
        to_value(self.agents.announce(agent))
    }

    async fn session_list(&self) -> Result<Value, RpcError> {
        let mut sessions = self.store.sessions();
        for managed in self.sessions.list().await {
            let session = managed_session(&self.node_id, managed);
            if let Some(existing) = sessions.iter_mut().find(|item| item.id == session.id) {
                *existing = session;
            } else {
                sessions.push(session);
            }
        }
        to_value(sessions)
    }

    async fn session_get(&self, params: Value) -> Result<Value, RpcError> {
        let id = parse::<IdParam>(params)?.id;
        let sessions: Vec<Session> = serde_json::from_value(self.session_list().await?)
            .map_err(|error| RpcError::internal(error.to_string()))?;
        sessions
            .into_iter()
            .find(|session| session.id == id)
            .ok_or_else(|| RpcError::not_found("session", &id))
            .and_then(to_value)
    }

    async fn session_start(
        &self,
        caller: &Caller,
        params: Value,
        key: String,
    ) -> Result<Value, RpcError> {
        let request = parse::<SessionStartParams>(params)?;
        let started = self
            .sessions
            .start(&request.profile, request.cwd.as_deref(), !caller.is_local())
            .await
            .map_err(domain_error)?;
        let session = managed_session(&self.node_id, started);
        self.store
            .upsert_session(session.clone(), format!("session-observed:{key}"))
            .map_err(domain_error)?;
        self.registry
            .publish("session.started", &to_value(session.clone())?);
        to_value(session)
    }

    async fn session_send(
        &self,
        params: Value,
        effect_key: Option<String>,
        timeout: Option<Duration>,
    ) -> Result<Value, RpcError> {
        let request = parse::<SessionSendParams>(params.clone())?;
        if let Ok(id) = request.id.parse::<Uuid>()
            && self
                .sessions
                .list()
                .await
                .iter()
                .any(|session| session.id == id)
        {
            self.sessions
                .send(id, &request.text)
                .await
                .map_err(domain_error)?;
            return Ok(json!({"sent": true, "session_id": request.id}));
        }
        self.dispatch_provider(methods::SESSION_SEND, params, effect_key, timeout)
            .await
    }

    async fn session_stop(
        &self,
        params: Value,
        effect_key: Option<String>,
        timeout: Option<Duration>,
    ) -> Result<Value, RpcError> {
        let request = parse::<IdParam>(params.clone())?;
        let observation_key = effect_key
            .as_ref()
            .map(|key| format!("{key}:stopped"))
            .ok_or_else(|| RpcError::internal("session.stop lost idempotency key"))?;
        if let Ok(id) = request.id.parse::<Uuid>()
            && self.sessions.stop(id).await.map_err(domain_error)?
        {
            self.mark_session_stopped(&request.id, observation_key)?;
            return Ok(json!({"stopped": true, "session_id": request.id}));
        }
        let result = self
            .dispatch_provider(methods::SESSION_STOP, params, effect_key, timeout)
            .await?;
        self.mark_session_stopped(&request.id, observation_key)?;
        Ok(result)
    }

    fn mark_session_stopped(&self, id: &str, key: String) -> Result<(), RpcError> {
        let Some(mut session) = self
            .store
            .sessions()
            .into_iter()
            .find(|session| session.id == id)
        else {
            return Ok(());
        };
        session.status = SessionStatus::Stopped;
        session.last_seen_ms = now_ms();
        self.store
            .upsert_session(session.clone(), key)
            .map_err(domain_error)?;
        self.registry
            .publish("session.stopped", &to_value(session)?);
        Ok(())
    }

    fn session_observe(
        &self,
        caller: &Caller,
        params: Value,
        key: String,
    ) -> Result<Value, RpcError> {
        let mut session = parse::<SessionObserveParams>(params)?.session;
        session.device_id = caller.device_id(&self.node_id);
        session.last_seen_ms = now_ms();
        if session.started_at_ms == 0 {
            session.started_at_ms = session.last_seen_ms;
        }
        self.store
            .upsert_session(session.clone(), key)
            .map_err(domain_error)?;
        self.registry
            .publish("session.observed", &to_value(session.clone())?);
        to_value(session)
    }

    fn work_create(&self, caller: &Caller, params: Value, key: String) -> Result<Value, RpcError> {
        let request = parse::<CreateWorkParams>(params)?;
        if request.title.trim().is_empty() || request.objective.trim().is_empty() {
            return Err(RpcError::bad_request(
                "work title and objective are required",
            ));
        }
        let mut item = WorkItem::new(request.title, request.objective, self.node_id.clone());
        item.parent_id = request.parent_id;
        item.dependencies = request.dependencies;
        item.completion_criteria = request.completion_criteria;
        item.labels = request.labels;
        item.workspaces = request.workspaces;
        if let Some(priority) = request.priority {
            item.priority = priority;
        }
        let actor = stamped_actor(caller, &self.node_id, request.actor);
        self.store
            .create_work(item.clone(), actor, key)
            .map_err(domain_error)?;
        let stored = self
            .store
            .get_work(&item.id)
            .ok_or_else(|| RpcError::internal("created work item was not projected"))?;
        self.registry
            .publish("work.updated", &to_value(stored.clone())?);
        to_value(stored)
    }

    fn work_get(&self, params: Value) -> Result<Value, RpcError> {
        let id = parse::<WorkIdParam>(params)?.work_id;
        self.store
            .get_work(&id)
            .ok_or_else(|| RpcError::not_found("work item", &id))
            .and_then(to_value)
    }

    fn work_list(&self, params: Value) -> Result<Value, RpcError> {
        let filter = if params.is_null() || params == json!({}) {
            WorkListParams::default()
        } else {
            parse(params)?
        };
        let mut items = self.store.list_work();
        if let Some(status) = filter.status {
            items.retain(|item| item.status == status);
        }
        items.sort_by_key(|item| std::cmp::Reverse(item.updated_at_ms));
        to_value(items)
    }

    fn work_events(&self, params: Value) -> Result<Value, RpcError> {
        let request = parse::<WorkEventsParams>(params)?;
        let events: Vec<_> = self
            .store
            .work_events(&request.work_id)
            .into_iter()
            .filter(|event| event.sequence > request.after_sequence.unwrap_or_default())
            .collect();
        to_value(events)
    }

    fn work_append(&self, caller: &Caller, params: Value, key: String) -> Result<Value, RpcError> {
        let request = parse::<AppendWorkParams>(params)?;
        let mut event = WorkEvent::new(
            request.work_id.clone(),
            stamped_actor(caller, &self.node_id, request.actor),
            key,
            request.kind,
        );
        event.supersedes = request.supersedes;
        self.store.append_work_event(event).map_err(domain_error)?;
        let item = self
            .store
            .get_work(&request.work_id)
            .ok_or_else(|| RpcError::not_found("work item", &request.work_id))?;
        self.registry
            .publish("work.updated", &to_value(item.clone())?);
        to_value(item)
    }

    fn work_claim(&self, caller: &Caller, params: Value, key: String) -> Result<Value, RpcError> {
        let request = parse::<ClaimParams>(params)?;
        let ttl = lease_ttl_ms(request.lease_secs)?;
        let actor = stamped_actor(caller, &self.node_id, request.actor);
        let lease = self
            .store
            .claim(
                &request.work_id,
                &request.holder_agent_id,
                request.holder_session_id.as_deref(),
                ttl,
                actor,
                key,
            )
            .map_err(domain_error)?;
        to_value(lease)
    }

    fn work_renew(&self, caller: &Caller, params: Value, key: String) -> Result<Value, RpcError> {
        let request = parse::<RenewParams>(params)?;
        let item = self
            .store
            .get_work(&request.work_id)
            .ok_or_else(|| RpcError::not_found("work item", &request.work_id))?;
        let holder = item
            .lease
            .as_ref()
            .filter(|lease| lease.id == request.lease_id)
            .map(|lease| lease.holder_agent_id.as_str())
            .ok_or_else(|| RpcError::conflict("lease id does not match current lease"))?;
        let lease = self
            .store
            .renew_lease(
                &request.work_id,
                &request.lease_id,
                holder,
                lease_ttl_ms(request.lease_secs)?,
                stamped_actor(caller, &self.node_id, request.actor),
                key,
            )
            .map_err(domain_error)?;
        to_value(lease)
    }

    fn work_release(&self, caller: &Caller, params: Value, key: String) -> Result<Value, RpcError> {
        let request = parse::<ReleaseParams>(params)?;
        let item = self
            .store
            .get_work(&request.work_id)
            .ok_or_else(|| RpcError::not_found("work item", &request.work_id))?;
        let holder = item
            .lease
            .as_ref()
            .filter(|lease| lease.id == request.lease_id)
            .map(|lease| lease.holder_agent_id.as_str())
            .ok_or_else(|| RpcError::conflict("lease id does not match current lease"))?;
        self.store
            .release_lease_as(
                &request.work_id,
                &request.lease_id,
                (!caller.is_local()).then_some(holder),
                request.reason,
                stamped_actor(caller, &self.node_id, request.actor),
                key,
            )
            .map_err(domain_error)?;
        self.work_get(json!({"work_id": request.work_id}))
    }

    fn work_context(&self, params: Value) -> Result<Value, RpcError> {
        let request = parse::<ContextParams>(params)?;
        let recipient = request.agent_id.map(|agent_id| AgentAddress {
            device_id: self.node_id.clone(),
            agent_id: Some(agent_id),
            session_id: request.session_id,
        });
        self.store
            .context(
                &request.work_id,
                recipient.as_ref(),
                ProjectionOptions::default(),
            )
            .map_err(domain_error)
            .and_then(to_value)
    }

    fn inbox_send(&self, caller: &Caller, params: Value, key: String) -> Result<Value, RpcError> {
        let request = parse::<InboxSendParams>(params)?;
        if request.body.trim().is_empty() {
            return Err(RpcError::bad_request("inbox body cannot be empty"));
        }
        let mut from = request.from;
        from.device_id = caller.device_id(&self.node_id);
        let message = InboxMessage {
            id: new_id(),
            from,
            to: request.to,
            work_id: request.work_id,
            kind: request.kind,
            body: request.body,
            artifact_ids: request.artifact_ids,
            created_at_ms: now_ms(),
            expires_at_ms: request.expires_at_ms,
            requires_ack: request.requires_ack,
        };
        self.store
            .send_inbox(message.clone(), key)
            .map_err(domain_error)?;
        self.registry
            .publish("inbox.sent", &to_value(message.clone())?);
        to_value(message)
    }

    fn inbox_list(&self, params: Value) -> Result<Value, RpcError> {
        let request = if params.is_null() || params == json!({}) {
            InboxListParams::default()
        } else {
            parse(params)?
        };
        let recipient = AgentAddress {
            device_id: request.device_id.unwrap_or_else(|| self.node_id.clone()),
            agent_id: request.agent_id,
            session_id: request.session_id,
        };
        let mut inbox = self.store.inbox(&recipient, now_ms());
        if !request.include_acknowledged {
            inbox
                .entries
                .retain(|entry| entry.status != DeliveryStatus::Acknowledged);
        }
        to_value(inbox)
    }

    fn inbox_ack(&self, params: Value, key: String) -> Result<Value, RpcError> {
        let request = parse::<InboxAckParams>(params)?;
        let exists = self
            .store
            .inbox_for(&request.to, now_ms())
            .iter()
            .any(|entry| entry.message.id == request.message_id);
        if !exists {
            return Err(RpcError::not_found("inbox message", &request.message_id));
        }
        self.store
            .acknowledge_inbox_for(&request.message_id, &request.to, now_ms(), key)
            .map_err(domain_error)?;
        Ok(json!({"acknowledged": true, "message_id": request.message_id}))
    }

    async fn wake_send(
        &self,
        caller: &Caller,
        params: Value,
        key: String,
        timeout: Option<Duration>,
    ) -> Result<Value, RpcError> {
        let request = parse::<WakeParams>(params)?;
        if request.reason.trim().is_empty() {
            return Err(RpcError::bad_request("wake reason cannot be empty"));
        }
        let mut requested_by = request.requested_by;
        requested_by.device_id = caller.device_id(&self.node_id);
        let wake = WakeRequest {
            id: new_id(),
            target: request.target,
            requested_by,
            reason: request.reason,
            work_id: request.work_id,
            channels: request.channels,
            requested_at_ms: now_ms(),
            expires_at_ms: request.expires_at_ms,
        };
        self.store
            .record_wake(wake.clone(), key.clone())
            .map_err(domain_error)?;
        let recipient = match &wake.target {
            WakeTarget::Device(id) | WakeTarget::Agent(id) | WakeTarget::Session(id) => id.clone(),
        };
        self.notifications.send(
            recipient,
            "wake".into(),
            wake.reason.clone(),
            wake.work_id.clone(),
        );
        let wake_json = to_value(wake.clone())?;
        self.registry.publish("wake.requested", &wake_json);
        if self.registry.has_method("wake.dispatch") {
            let result = self
                .dispatch_provider(
                    "wake.dispatch",
                    wake_json,
                    Some(format!("{key}:dispatch")),
                    timeout,
                )
                .await;
            self.store
                .complete_wake(
                    &wake.id,
                    result.is_ok(),
                    result.as_ref().err().map(ToString::to_string),
                    format!("{key}:complete"),
                )
                .map_err(domain_error)?;
        }
        self.store
            .wakes()
            .into_iter()
            .find(|entry| entry.request.id == wake.id)
            .ok_or_else(|| RpcError::internal("wake was not projected"))
            .and_then(to_value)
    }

    fn peer_add(&self, params: Value) -> Result<Value, RpcError> {
        let entry = parse::<PeerAddParams>(params)?.peer;
        self.peers.add(entry.clone()).map_err(domain_error)?;
        to_value(entry)
    }

    fn peer_remove(&self, params: Value) -> Result<Value, RpcError> {
        let target = parse::<PeerRemoveParams>(params)?.target;
        let removed = self.peers.remove(&target).map_err(domain_error)?;
        Ok(json!({"removed": removed, "target": target}))
    }
}

impl InboundRpc for Router {
    fn call_from_peer<'a>(
        &'a self,
        peer: EndpointId,
        method: String,
        params: Value,
        idempotency_key: Option<String>,
        timeout: Duration,
    ) -> InboundFuture<'a> {
        Box::pin(async move {
            Outcome::from(
                self.call(
                    Caller::Peer(peer),
                    Target::Local,
                    &method,
                    params,
                    idempotency_key,
                    Some(timeout.min(self.timeout)),
                )
                .await,
            )
        })
    }
}

fn is_mutation(method: &str) -> bool {
    method_requires_idempotency(method)
        || !matches!(
            method,
            methods::NODE_INFO
                | methods::MESH_PEERS
                | methods::DEVICE_LIST
                | methods::AGENT_LIST
                | methods::AGENT_GET
                | "agent.heartbeat"
                | methods::SESSION_LIST
                | methods::SESSION_GET
                | methods::SHELL_LIST
                | methods::SHELL_READ
                | methods::GUI_DISPLAYS
                | methods::GUI_WINDOWS
                | methods::GUI_SCREENSHOT
                | methods::WORK_GET
                | methods::WORK_LIST
                | methods::WORK_EVENTS
                | methods::WORK_CONTEXT
                | methods::INBOX_LIST
                | "history.list"
                | "history.read"
        )
}

fn required_key(key: Option<String>) -> Result<String, RpcError> {
    key.ok_or_else(|| RpcError::internal("router lost mutation idempotency key"))
}

fn scoped_effect_key(caller: &str, method: &str, key: &str) -> String {
    format!("effect:{caller}:{method}:{key}")
}

fn parse<T: DeserializeOwned>(params: Value) -> Result<T, RpcError> {
    serde_json::from_value(params).map_err(|error| RpcError::bad_request(error.to_string()))
}

fn to_value(value: impl serde::Serialize) -> Result<Value, RpcError> {
    serde_json::to_value(value).map_err(|error| RpcError::internal(error.to_string()))
}

fn domain_error(error: impl std::fmt::Display) -> RpcError {
    RpcError::new("operation_failed", error.to_string())
}

fn outcome_json(result: Result<Value, RpcError>) -> Value {
    serde_json::to_value(Outcome::from(result))
        .unwrap_or_else(|_| json!({"error": {"code": "internal", "message": "encoding failed"}}))
}

fn stamped_actor(caller: &Caller, node_id: &str, mut actor: ActorRef) -> ActorRef {
    actor.device_id = caller.device_id(node_id);
    actor
}

fn lease_ttl_ms(seconds: Option<u64>) -> Result<u64, RpcError> {
    let seconds = seconds.unwrap_or(DEFAULT_LEASE_SECS);
    if seconds == 0 || seconds > MAX_LEASE_SECS {
        return Err(RpcError::bad_request(format!(
            "lease_secs must be between 1 and {MAX_LEASE_SECS}"
        )));
    }
    Ok(seconds.saturating_mul(1000))
}

fn managed_session(device_id: &str, view: SessionView) -> Session {
    let started_at_ms = view.started_unix_ms.try_into().unwrap_or(u64::MAX);
    Session {
        id: view.id.to_string(),
        device_id: device_id.into(),
        agent_id: None,
        name: format!("{} {}", view.profile, view.id),
        kind: SessionKind::Agent,
        status: if view.running {
            SessionStatus::Active
        } else {
            SessionStatus::Stopped
        },
        locator: Some(format!("managed:{}", view.id)),
        workspace: Some(WorkspaceRef {
            device_id: device_id.into(),
            path: view.cwd.to_string_lossy().into_owned(),
            repository_url: None,
            revision: None,
            dirty_files: vec![],
        }),
        histories: vec![],
        started_at_ms,
        last_seen_ms: now_ms(),
    }
}

fn reject_secret_fields(value: &Value) -> Result<(), RpcError> {
    const FORBIDDEN: &[&str] = &[
        "password",
        "passwd",
        "token",
        "cookie",
        "secret",
        "credential",
        "session_cookie",
    ];
    match value {
        Value::Object(object) => {
            for (key, value) in object {
                let normalized = key.to_ascii_lowercase();
                if FORBIDDEN
                    .iter()
                    .any(|forbidden| normalized.contains(forbidden))
                {
                    return Err(RpcError::bad_request(
                        "credentials are forbidden in RPC; use a local human input channel or device login flow",
                    ));
                }
                reject_secret_fields(value)?;
            }
        }
        Value::Array(values) => {
            for value in values {
                reject_secret_fields(value)?;
            }
        }
        _ => {}
    }
    Ok(())
}

fn validate_persistent_content(method: &str, params: &Value) -> Result<(), RpcError> {
    if !matches!(
        method,
        methods::WORK_CREATE
            | methods::WORK_APPEND_EVENT
            | methods::INBOX_SEND
            | methods::WAKE_SEND
    ) {
        return Ok(());
    }
    let encoded =
        serde_json::to_vec(params).map_err(|error| RpcError::bad_request(error.to_string()))?;
    if encoded.len() > MAX_PERSISTED_RPC_BYTES {
        return Err(RpcError::bad_request(
            "persistent coordination payload exceeds the 1 MiB limit",
        ));
    }
    visit_persistent_strings(params)
}

fn visit_persistent_strings(value: &Value) -> Result<(), RpcError> {
    match value {
        Value::String(text) => {
            if text.len() > MAX_PERSISTED_STRING_BYTES {
                return Err(RpcError::bad_request(
                    "persistent text field exceeds the 256 KiB limit",
                ));
            }
            if looks_like_obvious_secret(text) {
                return Err(RpcError::bad_request(
                    "persistent coordination data appears to contain a credential; use a local secret channel",
                ));
            }
        }
        Value::Array(items) => {
            for item in items {
                visit_persistent_strings(item)?;
            }
        }
        Value::Object(fields) => {
            for value in fields.values() {
                visit_persistent_strings(value)?;
            }
        }
        _ => {}
    }
    Ok(())
}

fn looks_like_obvious_secret(text: &str) -> bool {
    let lowercase = text.to_ascii_lowercase();
    const MARKERS: &[&str] = &[
        "-----begin private key-----",
        "-----begin rsa private key-----",
        "-----begin openssh private key-----",
        "authorization: bearer ",
        "aws_secret_access_key=",
        "session_cookie=",
    ];
    if MARKERS.iter().any(|marker| lowercase.contains(marker)) {
        return true;
    }
    ["ghp_", "github_pat_", "sk-proj-"]
        .iter()
        .any(|prefix| contains_long_token(&lowercase, prefix))
}

fn contains_long_token(text: &str, prefix: &str) -> bool {
    let Some(start) = text.find(prefix) else {
        return false;
    };
    text[start + prefix.len()..]
        .chars()
        .take_while(|character| character.is_ascii_alphanumeric() || *character == '_')
        .take(20)
        .count()
        >= 20
}

fn audit_subject(params: &Value) -> Option<String> {
    let object = params.as_object()?;
    ["work_id", "session_id", "agent_id", "id", "target"]
        .iter()
        .find_map(|key| object.get(*key).and_then(Value::as_str).map(str::to_owned))
}

#[derive(Deserialize)]
struct IdParam {
    id: String,
}

#[derive(Deserialize)]
struct WorkIdParam {
    work_id: String,
}

#[derive(Deserialize)]
struct AgentRegisterParams {
    agent: Agent,
}

#[derive(Deserialize)]
struct AgentHeartbeatParams {
    agent_id: String,
}

#[derive(Deserialize)]
struct SessionStartParams {
    profile: String,
    #[serde(default)]
    cwd: Option<PathBuf>,
}

#[derive(Deserialize)]
struct SessionSendParams {
    id: String,
    text: String,
}

#[derive(Deserialize)]
struct SessionObserveParams {
    session: Session,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct HelpLoginParams {
    session_id: String,
}

#[derive(Deserialize)]
struct CreateWorkParams {
    title: String,
    objective: String,
    #[serde(default)]
    parent_id: Option<String>,
    #[serde(default)]
    dependencies: Vec<String>,
    #[serde(default)]
    completion_criteria: Vec<String>,
    #[serde(default)]
    priority: Option<Priority>,
    #[serde(default)]
    labels: std::collections::BTreeMap<String, String>,
    #[serde(default)]
    workspaces: Vec<WorkspaceRef>,
    #[serde(default)]
    actor: ActorRef,
}

#[derive(Default, Deserialize)]
struct WorkListParams {
    #[serde(default)]
    status: Option<WorkStatus>,
}

#[derive(Deserialize)]
struct WorkEventsParams {
    work_id: String,
    #[serde(default)]
    after_sequence: Option<u64>,
}

#[derive(Deserialize)]
struct AppendWorkParams {
    work_id: String,
    kind: WorkEventKind,
    #[serde(default)]
    supersedes: Option<String>,
    #[serde(default)]
    actor: ActorRef,
}

#[derive(Deserialize)]
struct ClaimParams {
    work_id: String,
    holder_agent_id: String,
    #[serde(default)]
    holder_session_id: Option<String>,
    #[serde(default)]
    lease_secs: Option<u64>,
    #[serde(default)]
    actor: ActorRef,
}

#[derive(Deserialize)]
struct RenewParams {
    work_id: String,
    lease_id: String,
    #[serde(default)]
    lease_secs: Option<u64>,
    #[serde(default)]
    actor: ActorRef,
}

#[derive(Deserialize)]
struct ReleaseParams {
    work_id: String,
    lease_id: String,
    #[serde(default)]
    reason: Option<String>,
    #[serde(default)]
    actor: ActorRef,
}

#[derive(Deserialize)]
struct ContextParams {
    work_id: String,
    #[serde(default)]
    agent_id: Option<String>,
    #[serde(default)]
    session_id: Option<String>,
}

#[derive(Deserialize)]
struct InboxSendParams {
    from: AgentAddress,
    to: AgentAddress,
    #[serde(default)]
    work_id: Option<String>,
    #[serde(default)]
    kind: InboxKind,
    body: String,
    #[serde(default)]
    artifact_ids: Vec<String>,
    #[serde(default)]
    expires_at_ms: Option<u64>,
    #[serde(default)]
    requires_ack: bool,
}

#[derive(Default, Deserialize)]
struct InboxListParams {
    #[serde(default)]
    device_id: Option<String>,
    #[serde(default)]
    agent_id: Option<String>,
    #[serde(default)]
    session_id: Option<String>,
    #[serde(default)]
    include_acknowledged: bool,
}

#[derive(Deserialize)]
struct InboxAckParams {
    message_id: String,
    to: AgentAddress,
}

#[derive(Deserialize)]
struct WakeParams {
    target: WakeTarget,
    requested_by: AgentAddress,
    reason: String,
    #[serde(default)]
    work_id: Option<String>,
    #[serde(default)]
    channels: Vec<WakeChannel>,
    #[serde(default)]
    expires_at_ms: Option<u64>,
}

#[derive(Deserialize)]
struct PeerAddParams {
    peer: PeerEntry,
}

#[derive(Deserialize)]
struct PeerRemoveParams {
    target: String,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_explicitly_classified_provider_reads_skip_effect_controls() {
        assert!(is_mutation("gui.click"));
        assert!(is_mutation("gui.status"));
        assert!(is_mutation(methods::SHELL_OPEN));
        assert!(!is_mutation(methods::SHELL_READ));
        assert!(!is_mutation(methods::GUI_SCREENSHOT));
        assert!(!is_mutation("history.read"));
        assert!(!is_mutation(methods::WORK_CONTEXT));
    }

    #[test]
    fn credential_shaped_login_parameters_are_rejected_recursively() {
        let error = reject_secret_fields(&json!({"login": {"password": "nope"}})).unwrap_err();
        assert_eq!(error.code, "bad_request");
    }

    #[test]
    fn lease_duration_is_bounded() {
        assert!(lease_ttl_ms(Some(0)).is_err());
        assert!(lease_ttl_ms(Some(MAX_LEASE_SECS + 1)).is_err());
        assert_eq!(lease_ttl_ms(Some(2)).unwrap(), 2000);
    }

    #[test]
    fn obvious_credentials_are_rejected_before_persistence() {
        let params = json!({"body": "authorization: bearer definitely-not-for-storage"});
        let error = validate_persistent_content(methods::INBOX_SEND, &params).unwrap_err();
        assert_eq!(error.code, "bad_request");
        assert!(
            validate_persistent_content(
                methods::WORK_CREATE,
                &json!({"objective": "document how bearer authentication works"})
            )
            .is_ok()
        );
    }
}
