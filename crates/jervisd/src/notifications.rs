//! Durable-enough wake and notification delivery for attached agent surfaces.
//!
//! Notifications remain queued in memory until acknowledged and are also broadcast to
//! live bus subscribers. Work-relevant messages should additionally be appended to the
//! durable work event log by the router.

use std::collections::VecDeque;
use std::sync::{Arc, Mutex};
use std::time::{SystemTime, UNIX_EPOCH};

use serde::{Deserialize, Serialize};
use tokio::sync::broadcast;
use uuid::Uuid;

const MAX_PENDING: usize = 1024;

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct Notification {
    pub id: Uuid,
    pub recipient: String,
    pub kind: String,
    pub message: String,
    pub work_id: Option<String>,
    pub created_unix_ms: u128,
}

#[derive(Debug, Clone)]
pub struct NotificationHub {
    pending: Arc<Mutex<VecDeque<Notification>>>,
    events: broadcast::Sender<Notification>,
}

impl Default for NotificationHub {
    fn default() -> Self {
        Self::new()
    }
}

impl NotificationHub {
    pub fn new() -> Self {
        let (events, _) = broadcast::channel(256);
        Self {
            pending: Arc::new(Mutex::new(VecDeque::new())),
            events,
        }
    }

    pub fn send(
        &self,
        recipient: String,
        kind: String,
        message: String,
        work_id: Option<String>,
    ) -> Notification {
        let notification = Notification {
            id: Uuid::new_v4(),
            recipient,
            kind,
            message,
            work_id,
            created_unix_ms: now_ms(),
        };
        let mut pending = self.pending.lock().expect("notification queue poisoned");
        if pending.len() == MAX_PENDING {
            pending.pop_front();
        }
        pending.push_back(notification.clone());
        drop(pending);
        let _ = self.events.send(notification.clone());
        notification
    }

    pub fn list(&self, recipient: Option<&str>) -> Vec<Notification> {
        self.pending
            .lock()
            .expect("notification queue poisoned")
            .iter()
            .filter(|item| recipient.is_none_or(|value| item.recipient == value))
            .cloned()
            .collect()
    }

    pub fn acknowledge(&self, id: Uuid, recipient: &str) -> bool {
        let mut pending = self.pending.lock().expect("notification queue poisoned");
        let Some(index) = pending
            .iter()
            .position(|item| item.id == id && item.recipient == recipient)
        else {
            return false;
        };
        pending.remove(index);
        true
    }

    pub fn subscribe(&self) -> broadcast::Receiver<Notification> {
        self.events.subscribe()
    }
}

fn now_ms() -> u128 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_millis()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[tokio::test]
    async fn a_notification_is_queued_broadcast_and_acknowledged() {
        let hub = NotificationHub::new();
        let mut subscriber = hub.subscribe();
        let sent = hub.send("codex-1".into(), "wake".into(), "continue".into(), None);
        assert_eq!(subscriber.recv().await.unwrap(), sent);
        assert_eq!(hub.list(Some("codex-1")), std::slice::from_ref(&sent));
        assert!(hub.acknowledge(sent.id, "codex-1"));
        assert!(hub.list(None).is_empty());
    }
}
