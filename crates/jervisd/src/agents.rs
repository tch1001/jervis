//! Ephemeral liveness overlay for durably discovered native agents.
//!
//! Registration changes belong in the coordination journal; periodic heartbeats do not.
//! Keeping the frequently-changing timestamp here avoids unbounded journal growth while
//! durable records still let a user see that an offline installation exists.

use std::collections::HashMap;
use std::sync::{Arc, RwLock};
use std::time::Duration;

use jervis_proto::{Agent, now_ms};

#[derive(Debug, Clone)]
pub struct AgentRegistry {
    ttl: Duration,
    entries: Arc<RwLock<HashMap<String, Agent>>>,
}

impl AgentRegistry {
    pub fn new(ttl: Duration) -> Self {
        Self {
            ttl,
            entries: Arc::new(RwLock::new(HashMap::new())),
        }
    }

    pub fn announce(&self, mut agent: Agent) -> Agent {
        agent.last_seen_ms = now_ms();
        self.entries
            .write()
            .expect("agent registry poisoned")
            .insert(agent.id.clone(), agent.clone());
        agent
    }

    pub fn heartbeat(&self, agent_id: &str) -> Option<Agent> {
        let mut entries = self.entries.write().expect("agent registry poisoned");
        let agent = entries.get_mut(agent_id)?;
        agent.last_seen_ms = now_ms();
        Some(agent.clone())
    }

    pub fn remove(&self, agent_id: &str) -> bool {
        self.entries
            .write()
            .expect("agent registry poisoned")
            .remove(agent_id)
            .is_some()
    }

    pub fn list(&self) -> Vec<Agent> {
        self.prune();
        let mut agents: Vec<_> = self
            .entries
            .read()
            .expect("agent registry poisoned")
            .values()
            .cloned()
            .collect();
        agents.sort_by(|a, b| a.id.cmp(&b.id));
        agents
    }

    fn prune(&self) {
        let ttl_ms: u64 = self.ttl.as_millis().try_into().unwrap_or(u64::MAX);
        let threshold = now_ms().saturating_sub(ttl_ms);
        self.entries
            .write()
            .expect("agent registry poisoned")
            .retain(|_, agent| agent.last_seen_ms >= threshold);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use jervis_proto::{AgentRuntime, AgentStatus};

    fn agent() -> Agent {
        Agent {
            id: "codex-1".into(),
            device_id: "node-a".into(),
            name: "Codex".into(),
            runtime: AgentRuntime::Codex,
            version: None,
            status: AgentStatus::Ready,
            capabilities: vec!["history.read".into()],
            labels: Default::default(),
            discovered_at_ms: now_ms(),
            last_seen_ms: now_ms(),
        }
    }

    #[test]
    fn announce_and_heartbeat_make_an_agent_discoverable() {
        let registry = AgentRegistry::new(Duration::from_secs(30));
        registry.announce(agent());
        assert_eq!(registry.list().len(), 1);
        assert_eq!(registry.heartbeat("codex-1").unwrap().device_id, "node-a");
    }

    #[test]
    fn expired_agents_leave_the_live_overlay() {
        let registry = AgentRegistry::new(Duration::ZERO);
        let mut stale = agent();
        stale.last_seen_ms = stale.last_seen_ms.saturating_sub(1);
        registry
            .entries
            .write()
            .unwrap()
            .insert(stale.id.clone(), stale);
        assert!(registry.list().is_empty());
    }
}
