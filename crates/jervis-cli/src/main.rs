//! `jervis` is the human and agent command-line surface for one Jervis fleet.

mod client;
mod mcp;

use std::path::PathBuf;

use anyhow::{Context, Result};
use clap::{Args, Parser, Subcommand};
use jervis_proto::{Target, methods, new_id, socket_path};
use serde_json::{Map, Value, json};

use crate::client::Client;

#[derive(Debug, Parser)]
#[command(
    name = "jervis",
    version,
    about = "Coordinate agents and devices without replacing them"
)]
struct Cli {
    /// Local jervisd Unix socket.
    #[arg(long, env = "JERVIS_SOCKET")]
    socket: Option<PathBuf>,
    /// Emit compact machine-readable JSON.
    #[arg(long, global = true)]
    json: bool,
    #[command(subcommand)]
    command: Command,
}

#[derive(Debug, Subcommand)]
enum Command {
    /// Show this node's identity, health, and daemon version.
    Status,
    /// List devices known to the fleet.
    Devices,
    /// List live discovered agents.
    Agents {
        /// Query one device; defaults to the local node. Use `all` for fleet fan-out.
        #[arg(long, default_value = "self")]
        device: String,
    },
    /// Create, inspect, claim, and update durable work.
    #[command(subcommand)]
    Work(WorkCommand),
    /// Read addressed durable messages.
    Inbox {
        #[command(subcommand)]
        command: Option<InboxCommand>,
    },
    /// Generate compact task context for an agent.
    Context {
        #[arg(long, default_value = "self")]
        device: String,
        #[arg(long)]
        work: Option<String>,
        #[arg(long)]
        agent: Option<String>,
    },
    /// Inspect and operate locally allowlisted sessions.
    #[command(subcommand)]
    Session(SessionCommand),
    /// Poke an opted-in agent, session, or device to process its inbox.
    Wake(WakeArgs),
    /// Call any advertised capability method.
    Call {
        /// Target device (`self`, `all`, a name, or an id).
        device: String,
        /// Namespaced RPC method, for example `gui.screenshot`.
        method: String,
        /// JSON object passed to the capability.
        #[arg(long, default_value = "{}")]
        params: String,
        /// Stable key for safely retrying an effectful request.
        #[arg(long)]
        idempotency_key: Option<String>,
        #[arg(long)]
        timeout_ms: Option<u64>,
    },
    /// Serve the safe Jervis MCP tool surface over stdio.
    Mcp,
}

#[derive(Debug, Subcommand)]
enum WorkCommand {
    /// List work items.
    List {
        #[arg(long, default_value = "self")]
        device: String,
        #[arg(long)]
        status: Option<String>,
    },
    /// Show one work item.
    Show {
        id: String,
        #[arg(long, default_value = "self")]
        device: String,
    },
    /// Read the append-only event history of one work item.
    Events {
        id: String,
        #[arg(long, default_value_t = 0)]
        after_sequence: u64,
        #[arg(long, default_value = "self")]
        device: String,
    },
    /// Create a work item on its home device.
    Create {
        #[arg(long)]
        title: String,
        #[arg(long)]
        objective: String,
        #[arg(long, default_value = "self")]
        device: String,
        #[arg(long = "criterion")]
        completion_criteria: Vec<String>,
        #[arg(long = "depends-on")]
        dependencies: Vec<String>,
        #[arg(long)]
        parent: Option<String>,
    },
    /// Claim work for an agent with an expiring lease.
    Claim {
        id: String,
        #[arg(long)]
        agent: String,
        #[arg(long)]
        session: Option<String>,
        /// Lease lifetime such as `20m`, `2h`, or seconds as an integer.
        #[arg(long, default_value = "20m", value_parser = parse_duration_seconds)]
        lease: u64,
        #[arg(long, default_value = "self")]
        device: String,
    },
    /// Extend an existing lease.
    Renew {
        id: String,
        #[arg(long)]
        lease_id: String,
        #[arg(long, default_value = "20m", value_parser = parse_duration_seconds)]
        lease: u64,
        #[arg(long, default_value = "self")]
        device: String,
    },
    /// Release an existing work lease.
    Release {
        id: String,
        #[arg(long)]
        lease_id: String,
        #[arg(long)]
        reason: Option<String>,
        #[arg(long, default_value = "self")]
        device: String,
    },
    /// Append progress, a note, a decision, or a status transition.
    Event {
        id: String,
        #[arg(long, value_parser = ["progress", "note", "decision", "status"])]
        kind: String,
        #[arg(long)]
        message: String,
        #[arg(long)]
        status: Option<String>,
        #[arg(long)]
        agent: Option<String>,
        #[arg(long, default_value = "self")]
        device: String,
    },
}

#[derive(Debug, Subcommand)]
enum SessionCommand {
    /// List managed sessions.
    List {
        #[arg(long, default_value = "self")]
        device: String,
    },
    /// Start an exact profile defined by the target's local administrator.
    Start {
        profile: String,
        #[arg(long, default_value = "self")]
        device: String,
        #[arg(long)]
        cwd: Option<String>,
    },
    /// Send one line to a managed session that explicitly accepts input.
    Send {
        id: String,
        #[arg(trailing_var_arg = true, required = true)]
        text: Vec<String>,
        #[arg(long, default_value = "self")]
        device: String,
    },
    /// Stop a managed session.
    Stop {
        id: String,
        #[arg(long, default_value = "self")]
        device: String,
    },
    /// Request a human-only login assistance channel; credentials never reach this CLI.
    HelpLogin {
        id: String,
        #[arg(long, default_value = "self")]
        device: String,
    },
}

#[derive(Debug, Args)]
struct WakeArgs {
    /// Address as `agent:<id>`, `session:<id>`, or `device:<id>`; bare ids mean agent.
    target: String,
    #[arg(long)]
    reason: String,
    #[arg(long)]
    work: Option<String>,
    /// Device that should execute this request, normally the target's device.
    #[arg(long, default_value = "self")]
    via: String,
}

#[derive(Debug, Subcommand)]
enum InboxCommand {
    /// List messages addressed to an exact device, agent, or session.
    List {
        #[arg(long, default_value = "self")]
        device: String,
        #[arg(long)]
        agent: Option<String>,
        #[arg(long)]
        session: Option<String>,
        #[arg(long)]
        include_acknowledged: bool,
        /// Limit rows after the daemon has applied address filters.
        #[arg(long, default_value_t = 100)]
        limit: usize,
    },
    /// Send an addressed durable message.
    Send {
        #[arg(long)]
        to_device: String,
        #[arg(long)]
        to_agent: Option<String>,
        #[arg(long)]
        to_session: Option<String>,
        #[arg(long)]
        from_agent: Option<String>,
        #[arg(long)]
        from_session: Option<String>,
        #[arg(long, value_parser = ["message", "delegation", "handoff", "question", "result", "alert"], default_value = "message")]
        kind: String,
        #[arg(long)]
        work: Option<String>,
        #[arg(long = "artifact")]
        artifacts: Vec<String>,
        #[arg(long)]
        requires_ack: bool,
        #[arg(trailing_var_arg = true, required = true)]
        body: Vec<String>,
        /// Device hosting the destination inbox.
        #[arg(long)]
        via: Option<String>,
    },
    /// Acknowledge a message only after consuming it.
    Ack {
        id: String,
        #[arg(long, default_value = "self")]
        recipient_device: String,
        #[arg(long)]
        recipient_agent: Option<String>,
        #[arg(long)]
        recipient_session: Option<String>,
        #[arg(long, default_value = "self")]
        via: String,
    },
}

#[tokio::main]
async fn main() -> Result<()> {
    let cli = Cli::parse();
    let path = cli.socket.unwrap_or_else(socket_path);
    let mut client = Client::connect(&path, "jervis-cli").await?;
    if matches!(cli.command, Command::Mcp) {
        return mcp::serve(client).await;
    }
    let value = dispatch(&mut client, cli.command).await?;
    print_value(&value, cli.json)?;
    Ok(())
}

async fn dispatch(client: &mut Client, command: Command) -> Result<Value> {
    match command {
        Command::Status => {
            let mut value = client
                .call(Target::Local, methods::NODE_INFO, json!({}), None, None)
                .await?;
            if let Some(object) = value.as_object_mut() {
                object.insert(
                    "connected_daemon_version".to_owned(),
                    Value::String(client.daemon_version.clone()),
                );
            }
            Ok(value)
        }
        Command::Devices => {
            client
                .call(Target::Local, methods::DEVICE_LIST, json!({}), None, None)
                .await
        }
        Command::Agents { device } => {
            client
                .call(
                    Target::parse(&device),
                    methods::AGENT_LIST,
                    json!({}),
                    None,
                    None,
                )
                .await
        }
        Command::Inbox { command } => dispatch_inbox(client, command).await,
        Command::Context {
            device,
            work,
            agent,
        } => match work {
            Some(work_id) => {
                client
                    .call(
                        Target::parse(&device),
                        methods::WORK_CONTEXT,
                        object([("work_id", work_id.into()), ("agent_id", agent.into())]),
                        None,
                        None,
                    )
                    .await
            }
            None => context_overview(client, Target::parse(&device), agent).await,
        },
        Command::Wake(args) => {
            let (kind, id) = address(&args.target);
            client
                .call(
                    Target::parse(&args.via),
                    methods::WAKE_SEND,
                    object([
                        ("target", json!({"kind":kind,"value":id})),
                        (
                            "requested_by",
                            json!({"device_id":client.node_id,"agent_id":null,"session_id":null}),
                        ),
                        ("reason", args.reason.into()),
                        ("work_id", args.work.into()),
                    ]),
                    Some(new_id()),
                    None,
                )
                .await
        }
        Command::Call {
            device,
            method,
            params,
            idempotency_key,
            timeout_ms,
        } => {
            let params: Value =
                serde_json::from_str(&params).context("--params is not valid JSON")?;
            anyhow::ensure!(params.is_object(), "--params must be a JSON object");
            client
                .call(
                    Target::parse(&device),
                    &method,
                    params,
                    Some(idempotency_key.unwrap_or_else(new_id)),
                    timeout_ms,
                )
                .await
        }
        Command::Work(command) => dispatch_work(client, command).await,
        Command::Session(command) => dispatch_session(client, command).await,
        Command::Mcp => unreachable!("MCP is handled before ordinary dispatch"),
    }
}

async fn dispatch_work(client: &mut Client, command: WorkCommand) -> Result<Value> {
    let (target, method, params, mutation) = match command {
        WorkCommand::List { device, status } => (
            Target::parse(&device),
            methods::WORK_LIST,
            object([("status", status.into())]),
            false,
        ),
        WorkCommand::Show { id, device } => (
            Target::parse(&device),
            methods::WORK_GET,
            json!({"work_id":id}),
            false,
        ),
        WorkCommand::Events {
            id,
            after_sequence,
            device,
        } => (
            Target::parse(&device),
            methods::WORK_EVENTS,
            json!({"work_id":id,"after_sequence":after_sequence}),
            false,
        ),
        WorkCommand::Create {
            title,
            objective,
            device,
            completion_criteria,
            dependencies,
            parent,
        } => (
            Target::parse(&device),
            methods::WORK_CREATE,
            object([
                ("title", title.into()),
                ("objective", objective.into()),
                ("completion_criteria", completion_criteria.into()),
                ("dependencies", dependencies.into()),
                ("parent_id", parent.into()),
            ]),
            true,
        ),
        WorkCommand::Claim {
            id,
            agent,
            session,
            lease,
            device,
        } => (
            Target::parse(&device),
            methods::WORK_CLAIM,
            object([
                ("work_id", id.into()),
                ("holder_agent_id", agent.into()),
                ("holder_session_id", session.into()),
                ("lease_secs", lease.into()),
            ]),
            true,
        ),
        WorkCommand::Renew {
            id,
            lease_id,
            lease,
            device,
        } => (
            Target::parse(&device),
            methods::WORK_RENEW,
            json!({"work_id":id,"lease_id":lease_id,"lease_secs":lease}),
            true,
        ),
        WorkCommand::Release {
            id,
            lease_id,
            reason,
            device,
        } => (
            Target::parse(&device),
            methods::WORK_RELEASE,
            object([
                ("work_id", id.into()),
                ("lease_id", lease_id.into()),
                ("reason", reason.into()),
            ]),
            true,
        ),
        WorkCommand::Event {
            id,
            kind,
            message,
            status,
            agent,
            device,
        } => {
            let actor = jervis_proto::ActorRef {
                device_id: client.node_id.clone(),
                agent_id: agent.clone(),
                session_id: None,
                display_name: None,
            };
            let event_kind = match kind.as_str() {
                "progress" => jervis_proto::WorkEventKind::ProgressReported {
                    message,
                    percent: None,
                },
                "note" => jervis_proto::WorkEventKind::Note { body: message },
                "decision" => jervis_proto::WorkEventKind::DecisionRecorded {
                    decision: jervis_proto::Decision {
                        id: new_id(),
                        summary: message,
                        rationale: None,
                        alternatives: Vec::new(),
                        made_by: agent,
                        made_at_ms: jervis_proto::now_ms(),
                    },
                },
                "status" => jervis_proto::WorkEventKind::StatusChanged {
                    status: parse_work_status(
                        status
                            .as_deref()
                            .context("--status is required when --kind=status")?,
                    )?,
                    reason: Some(message),
                },
                _ => unreachable!("clap validates event kinds"),
            };
            (
                Target::parse(&device),
                methods::WORK_APPEND_EVENT,
                json!({"work_id":id,"actor":actor,"kind":event_kind}),
                true,
            )
        }
    };
    client
        .call(target, method, params, mutation.then(new_id), None)
        .await
}

async fn dispatch_session(client: &mut Client, command: SessionCommand) -> Result<Value> {
    let (target, method, params, mutation) = match command {
        SessionCommand::List { device } => (
            Target::parse(&device),
            methods::SESSION_LIST,
            json!({}),
            false,
        ),
        SessionCommand::Start {
            profile,
            device,
            cwd,
        } => (
            Target::parse(&device),
            methods::SESSION_START,
            object([("profile", profile.into()), ("cwd", cwd.into())]),
            true,
        ),
        SessionCommand::Send { id, text, device } => (
            Target::parse(&device),
            methods::SESSION_SEND,
            json!({"id":id,"text":text.join(" ")}),
            true,
        ),
        SessionCommand::Stop { id, device } => (
            Target::parse(&device),
            methods::SESSION_STOP,
            json!({"id":id}),
            true,
        ),
        SessionCommand::HelpLogin { id, device } => (
            Target::parse(&device),
            methods::SESSION_HELP_LOGIN,
            json!({"session_id":id}),
            true,
        ),
    };
    client
        .call(target, method, params, mutation.then(new_id), None)
        .await
}

async fn dispatch_inbox(client: &mut Client, command: Option<InboxCommand>) -> Result<Value> {
    match command.unwrap_or(InboxCommand::List {
        device: "self".to_owned(),
        agent: None,
        session: None,
        include_acknowledged: false,
        limit: 100,
    }) {
        InboxCommand::List {
            device,
            agent,
            session,
            include_acknowledged,
            limit,
        } => {
            let mut result = client
                .call(
                    Target::parse(&device),
                    methods::INBOX_LIST,
                    object([
                        ("agent_id", agent.into()),
                        ("session_id", session.into()),
                        ("include_acknowledged", include_acknowledged.into()),
                    ]),
                    None,
                    None,
                )
                .await?;
            if let Some(items) = result.get_mut("entries").and_then(Value::as_array_mut)
                && items.len() > limit
            {
                items.truncate(limit);
            }
            Ok(result)
        }
        InboxCommand::Send {
            to_device,
            to_agent,
            to_session,
            from_agent,
            from_session,
            kind,
            work,
            artifacts,
            requires_ack,
            body,
            via,
        } => {
            let route = via.unwrap_or_else(|| to_device.clone());
            let destination_id = resolve_device_id(client, &to_device).await?;
            client
                .call(
                    Target::parse(&route),
                    methods::INBOX_SEND,
                    json!({
                        "from": {"device_id":client.node_id,"agent_id":from_agent,"session_id":from_session},
                        "to": {"device_id":destination_id,"agent_id":to_agent,"session_id":to_session},
                        "work_id":work,
                        "kind":kind,
                        "body":body.join(" "),
                        "artifact_ids":artifacts,
                        "requires_ack":requires_ack
                    }),
                    Some(new_id()),
                    None,
                )
                .await
        }
        InboxCommand::Ack {
            id,
            recipient_device,
            recipient_agent,
            recipient_session,
            via,
        } => {
            let recipient_device = if matches!(recipient_device.as_str(), "" | "self" | "local") {
                resolve_device_id(client, &via).await?
            } else {
                resolve_device_id(client, &recipient_device).await?
            };
            client
                .call(
                    Target::parse(&via),
                    methods::INBOX_ACK,
                    json!({
                        "message_id":id,
                        "to": {
                            "device_id":recipient_device,
                            "agent_id":recipient_agent,
                            "session_id":recipient_session
                        }
                    }),
                    Some(new_id()),
                    None,
                )
                .await
        }
    }
}

async fn resolve_device_id(client: &mut Client, value: &str) -> Result<String> {
    if matches!(value, "" | "self" | "local") {
        return Ok(client.node_id.clone());
    }
    let needle = value.strip_prefix("device:").unwrap_or(value);
    let devices = client
        .call(Target::Local, methods::DEVICE_LIST, json!({}), None, None)
        .await?;
    devices
        .as_array()
        .into_iter()
        .flatten()
        .find(|device| {
            device.get("id").and_then(Value::as_str) == Some(needle)
                || device.get("name").and_then(Value::as_str) == Some(needle)
        })
        .and_then(|device| device.get("id"))
        .and_then(Value::as_str)
        .map(str::to_owned)
        .with_context(|| format!("unknown destination device `{value}`"))
}

fn parse_work_status(value: &str) -> Result<jervis_proto::WorkStatus> {
    match value {
        "pending" => Ok(jervis_proto::WorkStatus::Pending),
        "active" => Ok(jervis_proto::WorkStatus::Active),
        "waiting" => Ok(jervis_proto::WorkStatus::Waiting),
        "blocked" => Ok(jervis_proto::WorkStatus::Blocked),
        "completed" => Ok(jervis_proto::WorkStatus::Completed),
        "cancelled" => Ok(jervis_proto::WorkStatus::Cancelled),
        _ => anyhow::bail!(
            "invalid work status `{value}` (expected pending, active, waiting, blocked, completed, or cancelled)"
        ),
    }
}

fn object<const N: usize>(fields: [(&str, Value); N]) -> Value {
    let values = fields
        .into_iter()
        .filter(|(_, value)| !value.is_null())
        .map(|(key, value)| (key.to_owned(), value));
    Value::Object(Map::from_iter(values))
}

fn address(value: &str) -> (&str, &str) {
    for (prefix, kind) in [
        ("agent:", "agent"),
        ("session:", "session"),
        ("device:", "device"),
    ] {
        if let Some(id) = value.strip_prefix(prefix) {
            return (kind, id);
        }
    }
    ("agent", value)
}

fn parse_duration_seconds(value: &str) -> Result<u64, String> {
    let (number, multiplier) = match value.chars().last() {
        Some('s') => (&value[..value.len() - 1], 1),
        Some('m') => (&value[..value.len() - 1], 60),
        Some('h') => (&value[..value.len() - 1], 60 * 60),
        Some('d') => (&value[..value.len() - 1], 24 * 60 * 60),
        Some(_) => (value, 1),
        None => return Err("duration cannot be empty".to_owned()),
    };
    let amount: u64 = number
        .parse()
        .map_err(|_| format!("invalid duration `{value}`"))?;
    amount
        .checked_mul(multiplier)
        .ok_or_else(|| "duration is too large".to_owned())
}

fn print_value(value: &Value, compact: bool) -> Result<()> {
    if compact {
        println!("{}", serde_json::to_string(value)?);
    } else {
        println!("{}", serde_json::to_string_pretty(value)?);
    }
    Ok(())
}

pub(crate) async fn context_overview(
    client: &mut Client,
    target: Target,
    agent_id: Option<String>,
) -> Result<Value> {
    let node = client
        .call(target.clone(), methods::NODE_INFO, json!({}), None, None)
        .await?;
    let agents = client
        .call(target.clone(), methods::AGENT_LIST, json!({}), None, None)
        .await?;
    let work = client
        .call(target.clone(), methods::WORK_LIST, json!({}), None, None)
        .await?;
    let inbox = client
        .call(
            target,
            methods::INBOX_LIST,
            object([("agent_id", agent_id.into())]),
            None,
            None,
        )
        .await?;
    Ok(json!({
        "schema":"jervis.context.overview/v1",
        "node":node,
        "agents":agents,
        "work":work,
        "inbox":inbox,
        "instructions_markdown":include_str!("../../../JERVIS.md")
    }))
}

#[cfg(test)]
mod tests {
    use super::*;
    use clap::CommandFactory;

    #[test]
    fn command_tree_is_valid() {
        Cli::command().debug_assert();
    }

    #[test]
    fn duration_parser_is_explicit_and_checked() {
        assert_eq!(parse_duration_seconds("20m"), Ok(1200));
        assert_eq!(parse_duration_seconds("2h"), Ok(7200));
        assert!(parse_duration_seconds("").is_err());
    }

    #[test]
    fn optional_fields_are_omitted_instead_of_serialized_as_null() {
        assert_eq!(
            object([
                ("work_id", Some("w".to_owned()).into()),
                ("agent_id", None::<String>.into())
            ]),
            json!({"work_id":"w"})
        );
    }

    #[test]
    fn wake_addresses_are_unambiguous() {
        assert_eq!(address("session:abc"), ("session", "abc"));
        assert_eq!(address("abc"), ("agent", "abc"));
    }
}
