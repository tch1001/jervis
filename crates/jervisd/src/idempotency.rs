//! Crash-aware replay protection for side-effecting RPC methods.
//!
//! A key is persisted as `pending` before the effect begins and completed with its exact
//! outcome afterwards. If the daemon dies in between, the key remains indeterminate and
//! is never replayed automatically—the only safe default for an external process action.

use std::collections::BTreeMap;
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::os::unix::fs::OpenOptionsExt;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

use anyhow::{Context, Result};
use jervis_proto::{Outcome, RpcError};
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "state", rename_all = "snake_case")]
enum Entry {
    Pending,
    Complete { outcome: Outcome },
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
struct LedgerFile {
    entries: BTreeMap<String, Entry>,
}

#[derive(Debug)]
struct Inner {
    path: PathBuf,
    file: LedgerFile,
}

#[derive(Debug, Clone)]
pub struct IdempotencyLedger {
    inner: Arc<Mutex<Inner>>,
}

pub enum Begin {
    Execute(IdempotencyGuard),
    Replay(Outcome),
}

pub struct IdempotencyGuard {
    ledger: IdempotencyLedger,
    fingerprint: String,
    finished: bool,
}

impl IdempotencyLedger {
    pub fn open(path: &Path) -> Result<Self> {
        let file = if path.exists() {
            let bytes = fs::read(path).with_context(|| format!("reading {}", path.display()))?;
            serde_json::from_slice(&bytes).with_context(|| format!("parsing {}", path.display()))?
        } else {
            LedgerFile::default()
        };
        Ok(Self {
            inner: Arc::new(Mutex::new(Inner {
                path: path.to_path_buf(),
                file,
            })),
        })
    }

    pub fn begin(&self, caller: &str, method: &str, key: &str) -> Result<Begin, RpcError> {
        let fingerprint = format!("{caller}\u{1f}{method}\u{1f}{key}");
        let mut inner = self.inner.lock().expect("idempotency ledger poisoned");
        match inner.file.entries.get(&fingerprint) {
            Some(Entry::Complete { outcome }) => return Ok(Begin::Replay(outcome.clone())),
            Some(Entry::Pending) => {
                return Err(RpcError::new(
                    "indeterminate_replay",
                    "this mutation may already have run; inspect its target before using a new key",
                ));
            }
            None => {}
        }
        inner
            .file
            .entries
            .insert(fingerprint.clone(), Entry::Pending);
        persist(&inner).map_err(|error| RpcError::internal(error.to_string()))?;
        drop(inner);
        Ok(Begin::Execute(IdempotencyGuard {
            ledger: self.clone(),
            fingerprint,
            finished: false,
        }))
    }
}

impl IdempotencyGuard {
    pub fn finish(mut self, outcome: Outcome) -> Result<Outcome, RpcError> {
        let mut inner = self
            .ledger
            .inner
            .lock()
            .expect("idempotency ledger poisoned");
        inner.file.entries.insert(
            self.fingerprint.clone(),
            Entry::Complete {
                outcome: outcome.clone(),
            },
        );
        persist(&inner).map_err(|error| RpcError::internal(error.to_string()))?;
        self.finished = true;
        Ok(outcome)
    }
}

impl Drop for IdempotencyGuard {
    fn drop(&mut self) {
        // Keeping `pending` is intentional. The effect may have happened before an early
        // return or panic, so deleting the reservation would make a replay dangerous.
        if !self.finished {
            tracing::warn!("mutation ended without a recorded outcome; replay remains blocked");
        }
    }
}

fn persist(inner: &Inner) -> Result<()> {
    if let Some(parent) = inner.path.parent() {
        fs::create_dir_all(parent)?;
    }
    let temporary = inner.path.with_extension("json.tmp");
    let encoded = serde_json::to_vec_pretty(&inner.file)?;
    let mut file = OpenOptions::new()
        .write(true)
        .create(true)
        .truncate(true)
        .mode(0o600)
        .open(&temporary)?;
    file.write_all(&encoded)?;
    file.sync_all()?;
    fs::rename(temporary, &inner.path)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn completed_mutations_replay_their_original_outcome_after_restart() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("idempotency.json");
        let ledger = IdempotencyLedger::open(&path).unwrap();
        let Begin::Execute(guard) = ledger.begin("peer", "wake.send", "once").unwrap() else {
            panic!("new key was unexpectedly replayed");
        };
        guard.finish(Outcome::ok(json!({"sent": true}))).unwrap();
        let reloaded = IdempotencyLedger::open(&path).unwrap();
        let Begin::Replay(outcome) = reloaded.begin("peer", "wake.send", "once").unwrap() else {
            panic!("completed key was unexpectedly executable");
        };
        assert_eq!(outcome.into_result().unwrap()["sent"], true);
    }

    #[test]
    fn an_interrupted_mutation_is_not_repeated() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("idempotency.json");
        let ledger = IdempotencyLedger::open(&path).unwrap();
        let Begin::Execute(guard) = ledger.begin("peer", "session.start", "once").unwrap() else {
            panic!("new key was unexpectedly replayed");
        };
        drop(guard);
        let error = match ledger.begin("peer", "session.start", "once") {
            Err(error) => error,
            Ok(_) => panic!("interrupted key was unexpectedly executable"),
        };
        assert_eq!(error.code, "indeterminate_replay");
    }
}
