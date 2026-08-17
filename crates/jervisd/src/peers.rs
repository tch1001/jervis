//! Persistent peer trust policy and live reachability observations.
//!
//! A peer must appear here before the iroh handshake is accepted. Its method scopes are
//! checked again by the router, giving network admission and application authorization
//! separate deny-by-default gates.

use std::collections::HashMap;
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::os::unix::fs::{OpenOptionsExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::sync::{Arc, RwLock};
use std::time::{SystemTime, UNIX_EPOCH};

use anyhow::{Context, Result, bail};
use iroh::EndpointId;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct PeerEntry {
    pub id: String,
    pub name: String,
    #[serde(default)]
    pub scopes: Vec<String>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
struct PeerFile {
    #[serde(default, rename = "peers")]
    entries: Vec<PeerEntry>,
}

#[derive(Debug, Clone, Default, Serialize)]
pub struct PeerStatus {
    pub reachable: bool,
    pub path: Option<String>,
    pub last_seen_unix_ms: Option<u128>,
    pub failures: u32,
}

#[derive(Debug, Clone, Serialize)]
pub struct PeerView {
    #[serde(flatten)]
    pub entry: PeerEntry,
    #[serde(flatten)]
    pub status: PeerStatus,
}

#[derive(Debug, Default)]
struct Inner {
    entries: HashMap<EndpointId, PeerEntry>,
    status: HashMap<EndpointId, PeerStatus>,
}

#[derive(Debug, Clone)]
pub struct PeerBook {
    path: PathBuf,
    inner: Arc<RwLock<Inner>>,
}

impl PeerBook {
    pub fn load(path: &Path) -> Result<Self> {
        let mut entries = HashMap::new();
        if path.exists() {
            let contents =
                fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
            let file: PeerFile =
                toml::from_str(&contents).with_context(|| format!("parsing {}", path.display()))?;
            for entry in file.entries {
                let id = entry
                    .id
                    .parse::<EndpointId>()
                    .with_context(|| format!("peer `{}` has an invalid id", entry.name))?;
                entries.insert(id, entry);
            }
        }
        Ok(Self {
            path: path.to_path_buf(),
            inner: Arc::new(RwLock::new(Inner {
                entries,
                status: HashMap::new(),
            })),
        })
    }

    #[cfg(test)]
    pub fn in_memory(entries: Vec<PeerEntry>) -> Self {
        let map = entries
            .into_iter()
            .filter_map(|entry| entry.id.parse().ok().map(|id| (id, entry)))
            .collect();
        Self {
            path: PathBuf::from("/nonexistent/jervis-peers.toml"),
            inner: Arc::new(RwLock::new(Inner {
                entries: map,
                status: HashMap::new(),
            })),
        }
    }

    pub fn is_allowed(&self, id: &EndpointId) -> bool {
        self.read().entries.contains_key(id)
    }

    pub fn name_of(&self, id: &EndpointId) -> Option<String> {
        self.read().entries.get(id).map(|entry| entry.name.clone())
    }

    pub fn scopes(&self, id: &EndpointId) -> Vec<String> {
        self.read()
            .entries
            .get(id)
            .map(|entry| entry.scopes.clone())
            .unwrap_or_default()
    }

    pub fn resolve(&self, name_or_id: &str) -> Option<EndpointId> {
        let inner = self.read();
        if let Some(id) = inner
            .entries
            .iter()
            .find_map(|(id, entry)| (entry.name == name_or_id).then_some(*id))
        {
            return Some(id);
        }
        name_or_id
            .parse()
            .ok()
            .filter(|id| inner.entries.contains_key(id))
    }

    pub fn add(&self, entry: PeerEntry) -> Result<()> {
        if entry.name.trim().is_empty() {
            bail!("peer name cannot be empty");
        }
        let id = entry
            .id
            .parse::<EndpointId>()
            .context("peer id is not a valid iroh public key")?;
        if entry.scopes.iter().any(|scope| scope.trim().is_empty()) {
            bail!("peer scopes cannot contain an empty pattern");
        }
        {
            let mut inner = self.write();
            if inner
                .entries
                .iter()
                .any(|(other, current)| *other != id && current.name == entry.name)
            {
                bail!("peer name `{}` is already in use", entry.name);
            }
            inner.entries.insert(id, entry);
        }
        self.save()
    }

    pub fn remove(&self, name_or_id: &str) -> Result<bool> {
        let Some(id) = self.resolve(name_or_id) else {
            return Ok(false);
        };
        let removed = {
            let mut inner = self.write();
            inner.status.remove(&id);
            inner.entries.remove(&id).is_some()
        };
        if removed {
            self.save()?;
        }
        Ok(removed)
    }

    pub fn mark(&self, id: EndpointId, reachable: bool, path: Option<String>) {
        let mut inner = self.write();
        let status = inner.status.entry(id).or_default();
        status.reachable = reachable;
        if reachable {
            status.failures = 0;
            status.last_seen_unix_ms = Some(now_ms());
        } else {
            status.failures = status.failures.saturating_add(1);
        }
        if path.is_some() {
            status.path = path;
        }
    }

    pub fn list(&self) -> Vec<PeerView> {
        let inner = self.read();
        let mut peers: Vec<_> = inner
            .entries
            .iter()
            .map(|(id, entry)| PeerView {
                entry: entry.clone(),
                status: inner.status.get(id).cloned().unwrap_or_default(),
            })
            .collect();
        peers.sort_by(|a, b| a.entry.name.cmp(&b.entry.name));
        peers
    }

    pub fn ids(&self) -> Vec<EndpointId> {
        self.read().entries.keys().copied().collect()
    }

    fn save(&self) -> Result<()> {
        let inner = self.read();
        let mut entries: Vec<_> = inner.entries.values().cloned().collect();
        entries.sort_by(|a, b| a.name.cmp(&b.name));
        let encoded = toml::to_string_pretty(&PeerFile { entries })?;
        drop(inner);
        if let Some(parent) = self.path.parent() {
            fs::create_dir_all(parent)?;
        }
        let temporary = self.path.with_extension("toml.tmp");
        let mut file = OpenOptions::new()
            .write(true)
            .create(true)
            .truncate(true)
            .mode(0o600)
            .open(&temporary)?;
        file.set_permissions(fs::Permissions::from_mode(0o600))?;
        file.write_all(encoded.as_bytes())?;
        file.sync_all()?;
        fs::rename(&temporary, &self.path)?;
        Ok(())
    }

    fn read(&self) -> std::sync::RwLockReadGuard<'_, Inner> {
        self.inner.read().expect("peer book poisoned")
    }

    fn write(&self) -> std::sync::RwLockWriteGuard<'_, Inner> {
        self.inner.write().expect("peer book poisoned")
    }
}

pub fn scope_allows(scopes: &[String], method: &str) -> bool {
    scopes.iter().any(|scope| match scope.strip_suffix('*') {
        Some(prefix) => method.starts_with(prefix),
        None => scope == method,
    })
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

    #[test]
    fn scopes_are_exact_or_prefix_globs() {
        assert!(scope_allows(&["work.*".into()], "work.list"));
        assert!(scope_allows(&["node.info".into()], "node.info"));
        assert!(!scope_allows(&["session.list".into()], "session.start"));
    }

    #[test]
    fn peer_book_persists_without_losing_scopes() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("peers.toml");
        let key = iroh::SecretKey::generate().public();
        let book = PeerBook::load(&path).unwrap();
        book.add(PeerEntry {
            id: key.to_string(),
            name: "laptop".into(),
            scopes: vec!["node.*".into()],
        })
        .unwrap();
        let loaded = PeerBook::load(&path).unwrap();
        assert!(loaded.is_allowed(&key));
        assert_eq!(loaded.scopes(&key), ["node.*"]);
        assert_eq!(
            fs::metadata(path).unwrap().permissions().mode() & 0o777,
            0o600
        );
    }
}
