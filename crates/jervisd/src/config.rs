//! Daemon configuration and the private on-disk layout for one Jervis node.
//!
//! Human-edited policy lives in `config.toml`; mutable trust entries and runtime state
//! deliberately live elsewhere so normal daemon operation never rewrites user comments.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Duration;

use anyhow::{Context, Result};
use serde::{Deserialize, Serialize};

fn default_name() -> String {
    std::env::var("JERVIS_NODE_NAME")
        .ok()
        .filter(|value| !value.trim().is_empty())
        .or_else(hostname)
        .unwrap_or_else(|| "jervis-node".to_owned())
}

const fn default_timeout_secs() -> u64 {
    60
}

const fn default_agent_ttl_secs() -> u64 {
    120
}

const fn default_true() -> bool {
    true
}

/// An exact, administrator-approved command that `session.start` may launch.
///
/// The request selects a profile and supplies no executable or arguments. Placeholders
/// are substituted into individual argv entries, never evaluated by a shell.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct CommandProfile {
    pub program: PathBuf,
    #[serde(default)]
    pub args: Vec<String>,
    #[serde(default)]
    pub environment: BTreeMap<String, String>,
    #[serde(default)]
    pub allowed_remote: bool,
    /// If true, lines sent with `session.send` are written to the child's stdin.
    #[serde(default)]
    pub accepts_input: bool,
    /// Default directory when the caller does not choose one.
    #[serde(default)]
    pub default_cwd: Option<PathBuf>,
    /// Canonical roots beneath which caller-selected working directories may live.
    #[serde(default)]
    pub allowed_workspaces: Vec<PathBuf>,
}

/// Hand-edited node policy.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Config {
    #[serde(default = "default_name")]
    pub name: String,
    #[serde(default = "default_timeout_secs")]
    pub call_timeout_secs: u64,
    #[serde(default = "default_agent_ttl_secs")]
    pub agent_ttl_secs: u64,
    #[serde(default = "default_true")]
    pub mdns: bool,
    /// Disable this on extremely constrained nodes that should use only the local bus.
    #[serde(default = "default_true")]
    pub mesh: bool,
    /// Named command profiles are the complete process-execution allowlist.
    #[serde(default)]
    pub commands: BTreeMap<String, CommandProfile>,
}

impl Default for Config {
    fn default() -> Self {
        Self {
            name: default_name(),
            call_timeout_secs: default_timeout_secs(),
            agent_ttl_secs: default_agent_ttl_secs(),
            mdns: true,
            mesh: true,
            commands: BTreeMap::new(),
        }
    }
}

impl Config {
    pub fn load_or_create(path: &Path) -> Result<Self> {
        if !path.exists() {
            if let Some(parent) = path.parent() {
                fs::create_dir_all(parent)
                    .with_context(|| format!("creating {}", parent.display()))?;
            }
            fs::write(path, DEFAULT_CONFIG)
                .with_context(|| format!("writing {}", path.display()))?;
        }
        let text =
            fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
        toml::from_str(&text).with_context(|| format!("parsing {}", path.display()))
    }

    pub fn call_timeout(&self) -> Duration {
        Duration::from_secs(self.call_timeout_secs)
    }

    pub fn agent_ttl(&self) -> Duration {
        Duration::from_secs(self.agent_ttl_secs)
    }
}

/// All persistent and runtime paths for one daemon.
#[derive(Debug, Clone)]
pub struct Paths {
    home: PathBuf,
}

impl Paths {
    pub fn new() -> Self {
        Self::from_home(home_dir())
    }

    pub fn from_home(home: PathBuf) -> Self {
        Self { home }
    }

    pub fn home(&self) -> &Path {
        &self.home
    }

    pub fn config(&self) -> PathBuf {
        self.home.join("config.toml")
    }

    pub fn peers(&self) -> PathBuf {
        self.home.join("peers.toml")
    }

    pub fn identity(&self) -> PathBuf {
        self.home.join("identity.key")
    }

    pub fn database(&self) -> PathBuf {
        self.home.join("state.json")
    }

    pub fn store_dir(&self) -> PathBuf {
        self.home.join("state")
    }

    pub fn audit_log(&self) -> PathBuf {
        self.home.join("audit.ndjson")
    }

    pub fn idempotency_ledger(&self) -> PathBuf {
        self.home.join("idempotency.json")
    }

    pub fn socket(&self) -> PathBuf {
        socket_path(&self.home)
    }

    /// Creates every private parent directory before sockets or secrets are written.
    pub fn ensure(&self) -> Result<()> {
        use std::os::unix::fs::PermissionsExt;

        for dir in [&self.home, &self.home.join("run"), &self.home.join("logs")] {
            fs::create_dir_all(dir).with_context(|| format!("creating {}", dir.display()))?;
            fs::set_permissions(dir, fs::Permissions::from_mode(0o700))
                .with_context(|| format!("locking down {}", dir.display()))?;
        }
        Ok(())
    }
}

impl Default for Paths {
    fn default() -> Self {
        Self::new()
    }
}

pub fn home_dir() -> PathBuf {
    std::env::var_os("JERVIS_HOME")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            std::env::var_os("HOME")
                .map(PathBuf::from)
                .unwrap_or_else(|| PathBuf::from("."))
                .join(".jervis")
        })
}

pub fn socket_path(home: &Path) -> PathBuf {
    std::env::var_os("JERVIS_SOCKET")
        .map(PathBuf::from)
        .unwrap_or_else(|| home.join("run/jervisd.sock"))
}

fn hostname() -> Option<String> {
    fs::read_to_string("/proc/sys/kernel/hostname")
        .ok()
        .map(|value| value.trim().to_owned())
        .filter(|value| !value.is_empty())
}

const DEFAULT_CONFIG: &str = r#"# Jervis node configuration.
# Trust entries live in peers.toml and are managed locally.

call_timeout_secs = 60
agent_ttl_secs = 120
mdns = true
mesh = true

# Process execution is denied until an administrator adds a named profile. Requests
# select the profile by name; they can never supply a program or arbitrary argv.
#
#[commands.codex]
#program = "/usr/local/bin/codex"
#args = []
#allowed_remote = true
#accepts_input = true
#default_cwd = "/home/me/work"
#allowed_workspaces = ["/home/me/work"]
"#;

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::fs::PermissionsExt;

    #[test]
    fn a_fresh_configuration_denies_process_execution() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("config.toml");
        let config = Config::load_or_create(&path).unwrap();
        assert!(config.commands.is_empty());
        assert!(config.mesh);
    }

    #[test]
    fn runtime_directories_are_private() {
        let dir = tempfile::tempdir().unwrap();
        let paths = Paths::from_home(dir.path().join("jervis"));
        paths.ensure().unwrap();
        for path in [paths.home().to_path_buf(), paths.home().join("run")] {
            let mode = fs::metadata(path).unwrap().permissions().mode() & 0o777;
            assert_eq!(mode, 0o700);
        }
    }

    #[test]
    fn command_profiles_round_trip_without_shell_strings() {
        let config: Config = toml::from_str(
            r#"
                [commands.codex]
                program = "/usr/bin/codex"
                args = ["--quiet"]
                allowed_remote = true
                accepts_input = true
                allowed_workspaces = ["/work"]
            "#,
        )
        .unwrap();
        assert_eq!(config.commands["codex"].args, ["--quiet"]);
        assert_eq!(
            config.commands["codex"].allowed_workspaces,
            [PathBuf::from("/work")]
        );
    }
}
