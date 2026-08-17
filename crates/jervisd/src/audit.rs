//! Metadata-only audit trail for every action that can change a device or wake an agent.
//!
//! Parameters are intentionally absent: prompts and credentials may pass through action
//! methods, and an audit log must never become a second transcript or secret store.

use std::fs::{self, OpenOptions};
use std::io::Write;
use std::os::unix::fs::OpenOptionsExt;
use std::path::Path;
use std::sync::{Arc, Mutex};
use std::time::{SystemTime, UNIX_EPOCH};

use anyhow::{Context, Result};
use serde::Serialize;

#[derive(Debug, Clone, Serialize, PartialEq, Eq)]
pub struct AuditEvent {
    pub unix_ms: u128,
    pub caller: String,
    pub method: String,
    pub subject: Option<String>,
    pub idempotency_key: String,
    pub outcome: String,
}

#[derive(Debug, Clone)]
pub struct AuditLog {
    file: Arc<Mutex<std::fs::File>>,
}

impl AuditLog {
    pub fn open(path: &Path) -> Result<Self> {
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent)?;
        }
        let file = OpenOptions::new()
            .create(true)
            .append(true)
            .mode(0o600)
            .open(path)
            .with_context(|| format!("opening {}", path.display()))?;
        Ok(Self {
            file: Arc::new(Mutex::new(file)),
        })
    }

    pub fn record(
        &self,
        caller: impl Into<String>,
        method: impl Into<String>,
        subject: Option<String>,
        idempotency_key: impl Into<String>,
        outcome: impl Into<String>,
    ) -> Result<()> {
        let event = AuditEvent {
            unix_ms: SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .unwrap_or_default()
                .as_millis(),
            caller: caller.into(),
            method: method.into(),
            subject,
            idempotency_key: idempotency_key.into(),
            outcome: outcome.into(),
        };
        let mut line = serde_json::to_vec(&event)?;
        line.push(b'\n');
        let mut file = self.file.lock().expect("audit log poisoned");
        file.write_all(&line)?;
        file.flush()?;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn audit_events_include_metadata_but_no_parameters() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("audit.ndjson");
        let log = AuditLog::open(&path).unwrap();
        log.record(
            "local",
            "session.send",
            Some("agent-1".into()),
            "once",
            "ok",
        )
        .unwrap();
        let text = fs::read_to_string(path).unwrap();
        assert!(text.contains("session.send"));
        assert!(!text.contains("params"));
    }
}
