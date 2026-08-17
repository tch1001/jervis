//! Minimal headless session lifecycle for explicitly allowlisted agent commands.
//!
//! This is intentionally not a shell. A caller selects a named profile from config and
//! may choose a working directory; it cannot supply an executable, argv, or environment.
//! Rich terminal and GUI sessions are delegated to registered capability providers.

use std::collections::{BTreeMap, HashMap};
use std::path::{Path, PathBuf};
use std::process::Stdio;
use std::sync::Arc;
use std::time::{SystemTime, UNIX_EPOCH};

use anyhow::{Context, Result, bail};
use serde::Serialize;
use tokio::io::AsyncWriteExt;
use tokio::process::{Child, ChildStdin, Command};
use tokio::sync::Mutex;
use uuid::Uuid;

use crate::config::CommandProfile;

#[derive(Debug, Clone, Serialize)]
pub struct SessionView {
    pub id: Uuid,
    pub profile: String,
    pub cwd: PathBuf,
    pub pid: Option<u32>,
    pub running: bool,
    pub accepts_input: bool,
    pub started_unix_ms: u128,
}

#[derive(Debug)]
struct ManagedSession {
    view: SessionView,
    child: Child,
    stdin: Option<ChildStdin>,
}

#[derive(Debug, Clone)]
pub struct SessionManager {
    profiles: Arc<BTreeMap<String, CommandProfile>>,
    sessions: Arc<Mutex<HashMap<Uuid, ManagedSession>>>,
}

impl SessionManager {
    pub fn new(profiles: BTreeMap<String, CommandProfile>) -> Self {
        Self {
            profiles: Arc::new(profiles),
            sessions: Arc::new(Mutex::new(HashMap::new())),
        }
    }

    pub fn profiles(&self) -> Vec<serde_json::Value> {
        self.profiles
            .iter()
            .map(|(name, profile)| {
                serde_json::json!({
                    "name": name,
                    "allowed_remote": profile.allowed_remote,
                    "accepts_input": profile.accepts_input,
                })
            })
            .collect()
    }

    pub async fn start(
        &self,
        profile_name: &str,
        cwd: Option<&Path>,
        remote: bool,
    ) -> Result<SessionView> {
        let profile = self
            .profiles
            .get(profile_name)
            .with_context(|| format!("command profile `{profile_name}` is not allowlisted"))?;
        if remote && !profile.allowed_remote {
            bail!("command profile `{profile_name}` is local-only");
        }
        if !profile.program.is_absolute() {
            bail!("command profile `{profile_name}` must use an absolute executable path");
        }
        let caller_selected_cwd = cwd.is_some();
        let cwd = match cwd.or(profile.default_cwd.as_deref()) {
            Some(path) => tokio::fs::canonicalize(path)
                .await
                .with_context(|| format!("resolving working directory {}", path.display()))?,
            None => std::env::current_dir()?,
        };
        if !cwd.is_dir() {
            bail!("working directory {} is not a directory", cwd.display());
        }
        if caller_selected_cwd && profile.allowed_workspaces.is_empty() {
            bail!(
                "command profile `{profile_name}` does not permit caller-selected working directories"
            );
        }
        if !profile.allowed_workspaces.is_empty() {
            let mut allowed = false;
            for root in &profile.allowed_workspaces {
                let root = tokio::fs::canonicalize(root)
                    .await
                    .with_context(|| format!("resolving allowed workspace {}", root.display()))?;
                if cwd.starts_with(&root) {
                    allowed = true;
                    break;
                }
            }
            if !allowed {
                bail!(
                    "working directory {} is outside the profile's allowed workspaces",
                    cwd.display()
                );
            }
        }

        let id = Uuid::new_v4();
        let id_text = id.to_string();
        let cwd_text = cwd.to_string_lossy();
        let args = profile.args.iter().map(|argument| {
            argument
                .replace("{session_id}", &id_text)
                .replace("{cwd}", &cwd_text)
        });
        let mut command = Command::new(&profile.program);
        command
            .args(args)
            .current_dir(&cwd)
            .env_clear()
            .envs(profile.environment.clone())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .stdin(if profile.accepts_input {
                Stdio::piped()
            } else {
                Stdio::null()
            })
            .kill_on_drop(false);
        let mut child = command
            .spawn()
            .with_context(|| format!("starting command profile `{profile_name}`"))?;
        let stdin = child.stdin.take();
        let view = SessionView {
            id,
            profile: profile_name.to_owned(),
            cwd,
            pid: child.id(),
            running: true,
            accepts_input: profile.accepts_input,
            started_unix_ms: now_ms(),
        };
        self.sessions.lock().await.insert(
            id,
            ManagedSession {
                view: view.clone(),
                child,
                stdin,
            },
        );
        Ok(view)
    }

    pub async fn list(&self) -> Vec<SessionView> {
        let mut sessions = self.sessions.lock().await;
        let mut views = Vec::with_capacity(sessions.len());
        for session in sessions.values_mut() {
            if session.child.try_wait().ok().flatten().is_some() {
                session.view.running = false;
                session.stdin = None;
            }
            views.push(session.view.clone());
        }
        views.sort_by_key(|view| view.started_unix_ms);
        views
    }

    pub async fn send(&self, id: Uuid, text: &str) -> Result<()> {
        let mut sessions = self.sessions.lock().await;
        let session = sessions
            .get_mut(&id)
            .with_context(|| format!("unknown managed session `{id}`"))?;
        if session.child.try_wait()?.is_some() {
            session.view.running = false;
            session.stdin = None;
            bail!("managed session `{id}` is no longer running");
        }
        let stdin = session
            .stdin
            .as_mut()
            .context("this session profile does not accept input")?;
        let sanitized = sanitize_agent_input(text);
        stdin.write_all(sanitized.as_bytes()).await?;
        stdin.write_all(b"\n").await?;
        stdin.flush().await?;
        Ok(())
    }

    pub async fn stop(&self, id: Uuid) -> Result<bool> {
        let Some(mut session) = self.sessions.lock().await.remove(&id) else {
            return Ok(false);
        };
        if session.child.try_wait()?.is_none() {
            session.child.kill().await?;
        }
        Ok(true)
    }
}

/// Defuses terminal controls and agent-TUI command prefixes before sending a prompt.
pub fn sanitize_agent_input(text: &str) -> String {
    let mut cleaned: String = text
        .chars()
        .filter_map(|character| {
            if character == '\n' || character == '\r' {
                Some(' ')
            } else if character == '\t' || (!character.is_control() && character != '\u{7f}') {
                Some(character)
            } else {
                None
            }
        })
        .collect();
    let trimmed = cleaned.trim_start();
    if trimmed.starts_with(['!', '/']) {
        cleaned = format!(" {trimmed}");
    }
    cleaned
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

    fn harmless_program() -> PathBuf {
        ["/usr/bin/true", "/bin/true"]
            .into_iter()
            .map(PathBuf::from)
            .find(|candidate| candidate.is_file())
            .expect("the test host should provide a true executable")
    }

    #[test]
    fn terminal_controls_and_agent_commands_are_defused() {
        assert_eq!(sanitize_agent_input("!rm -rf nope"), " !rm -rf nope");
        assert_eq!(sanitize_agent_input(" /clear"), " /clear");
        assert_eq!(sanitize_agent_input("hi\u{1b}[2J"), "hi[2J");
        assert_eq!(sanitize_agent_input("hello\n!danger"), "hello !danger");
    }

    #[tokio::test]
    async fn commands_are_denied_until_a_profile_exists() {
        let manager = SessionManager::new(BTreeMap::new());
        assert!(manager.start("anything", None, false).await.is_err());
    }

    #[tokio::test]
    async fn remote_use_requires_profile_permission() {
        let mut profiles = BTreeMap::new();
        profiles.insert(
            "test".into(),
            CommandProfile {
                program: harmless_program(),
                args: vec![],
                environment: BTreeMap::new(),
                allowed_remote: false,
                accepts_input: false,
                default_cwd: None,
                allowed_workspaces: vec![],
            },
        );
        let manager = SessionManager::new(profiles);
        assert!(manager.start("test", None, true).await.is_err());
    }

    #[tokio::test]
    async fn an_exact_allowlisted_command_can_start_and_be_observed() {
        let mut profiles = BTreeMap::new();
        profiles.insert(
            "test".into(),
            CommandProfile {
                program: harmless_program(),
                args: vec![],
                environment: BTreeMap::new(),
                allowed_remote: true,
                accepts_input: false,
                default_cwd: None,
                allowed_workspaces: vec![],
            },
        );
        let manager = SessionManager::new(profiles);
        let started = manager.start("test", None, true).await.unwrap();
        assert_eq!(started.profile, "test");
        let listed = manager.list().await;
        assert_eq!(listed.len(), 1);
    }
}
