//! Durable, vendor-neutral descriptions of devices, agents, sessions, and work.

use std::collections::BTreeMap;
use std::time::{SystemTime, UNIX_EPOCH};

use serde::{Deserialize, Serialize};
use serde_json::Value;
use uuid::Uuid;

use crate::rpc::Outcome;

pub type DeviceId = String;
pub type AgentId = String;
pub type SessionId = String;
pub type WorkId = String;
pub type EventId = String;
pub type MessageId = String;
pub type ArtifactId = String;

/// Creates a language-neutral opaque identifier.
pub fn new_id() -> String {
    Uuid::new_v4().to_string()
}

/// Milliseconds since Unix epoch, used on the wire to avoid timestamp-library coupling.
pub fn now_ms() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_millis()
        .try_into()
        .unwrap_or(u64::MAX)
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Default)]
#[serde(rename_all = "snake_case")]
pub enum DeviceKind {
    Desktop,
    Laptop,
    Server,
    Embedded,
    Mobile,
    #[default]
    Unknown,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Default)]
#[serde(rename_all = "snake_case")]
pub enum Reachability {
    Online,
    Asleep,
    Offline,
    #[default]
    Unknown,
}

/// A named operation surface advertised by a daemon or adapter.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Default)]
pub struct Capability {
    pub name: String,
    #[serde(default)]
    pub methods: Vec<String>,
    #[serde(default)]
    pub attributes: BTreeMap<String, String>,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct Device {
    pub id: DeviceId,
    pub name: String,
    #[serde(default)]
    pub kind: DeviceKind,
    #[serde(default)]
    pub platform: String,
    #[serde(default)]
    pub architecture: String,
    #[serde(default)]
    pub daemon_version: String,
    #[serde(default)]
    pub reachability: Reachability,
    #[serde(default)]
    pub capabilities: Vec<Capability>,
    #[serde(default)]
    pub labels: BTreeMap<String, String>,
    #[serde(default)]
    pub last_seen_ms: u64,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Default)]
#[serde(rename_all = "snake_case")]
pub enum AgentRuntime {
    ClaudeCode,
    Codex,
    OpenClaw,
    Shell,
    Custom,
    #[default]
    Unknown,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Default)]
#[serde(rename_all = "snake_case")]
pub enum AgentStatus {
    Detected,
    Ready,
    Busy,
    Waiting,
    LoggedOut,
    Stopped,
    #[default]
    Unknown,
}

/// A discovered agent installation or live agent process.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct Agent {
    pub id: AgentId,
    pub device_id: DeviceId,
    pub name: String,
    #[serde(default)]
    pub runtime: AgentRuntime,
    #[serde(default)]
    pub version: Option<String>,
    #[serde(default)]
    pub status: AgentStatus,
    #[serde(default)]
    pub capabilities: Vec<String>,
    #[serde(default)]
    pub labels: BTreeMap<String, String>,
    #[serde(default)]
    pub discovered_at_ms: u64,
    #[serde(default)]
    pub last_seen_ms: u64,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Default)]
#[serde(rename_all = "snake_case")]
pub enum SessionKind {
    Agent,
    Shell,
    Desktop,
    Login,
    #[default]
    Unknown,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Default)]
#[serde(rename_all = "snake_case")]
pub enum SessionStatus {
    Starting,
    Active,
    WaitingForInput,
    LoggedOut,
    Stopped,
    Failed,
    #[default]
    Unknown,
}

/// An opaque native history location.  Adapters interpret `locator`; it is evidence,
/// not canonical work state, and must never contain credentials.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct HistoryRef {
    pub runtime: AgentRuntime,
    pub locator: String,
    #[serde(default)]
    pub updated_at_ms: u64,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct Session {
    pub id: SessionId,
    pub device_id: DeviceId,
    #[serde(default)]
    pub agent_id: Option<AgentId>,
    pub name: String,
    #[serde(default)]
    pub kind: SessionKind,
    #[serde(default)]
    pub status: SessionStatus,
    /// Adapter-owned locator, for example a tmux target or desktop session id.
    #[serde(default)]
    pub locator: Option<String>,
    #[serde(default)]
    pub workspace: Option<WorkspaceRef>,
    #[serde(default)]
    pub histories: Vec<HistoryRef>,
    #[serde(default)]
    pub started_at_ms: u64,
    #[serde(default)]
    pub last_seen_ms: u64,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct WorkspaceRef {
    pub device_id: DeviceId,
    pub path: String,
    #[serde(default)]
    pub repository_url: Option<String>,
    #[serde(default)]
    pub revision: Option<String>,
    #[serde(default)]
    pub dirty_files: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Default)]
#[serde(rename_all = "snake_case")]
pub enum WorkStatus {
    #[default]
    Pending,
    Active,
    Waiting,
    Blocked,
    Completed,
    Cancelled,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Default)]
#[serde(rename_all = "snake_case")]
pub enum Priority {
    Low,
    #[default]
    Normal,
    High,
    Urgent,
}

/// Advisory ownership that expires automatically if an agent disappears.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct Lease {
    pub id: String,
    pub holder_agent_id: AgentId,
    #[serde(default)]
    pub holder_session_id: Option<SessionId>,
    pub acquired_at_ms: u64,
    pub expires_at_ms: u64,
    #[serde(default)]
    pub generation: u64,
}

impl Lease {
    pub fn is_active_at(&self, timestamp_ms: u64) -> bool {
        self.expires_at_ms > timestamp_ms
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Default)]
#[serde(rename_all = "snake_case")]
pub enum ArtifactKind {
    File,
    Directory,
    Patch,
    BuildLog,
    TestReport,
    Transcript,
    Url,
    #[default]
    Other,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct Artifact {
    pub id: ArtifactId,
    pub name: String,
    #[serde(default)]
    pub kind: ArtifactKind,
    /// A location understood by the owning device; contents are transferred separately.
    pub uri: String,
    #[serde(default)]
    pub device_id: Option<DeviceId>,
    #[serde(default)]
    pub media_type: Option<String>,
    #[serde(default)]
    pub digest: Option<String>,
    #[serde(default)]
    pub size_bytes: Option<u64>,
    #[serde(default)]
    pub created_by: Option<AgentId>,
    #[serde(default)]
    pub created_at_ms: u64,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct Decision {
    pub id: String,
    pub summary: String,
    #[serde(default)]
    pub rationale: Option<String>,
    #[serde(default)]
    pub alternatives: Vec<String>,
    #[serde(default)]
    pub made_by: Option<AgentId>,
    #[serde(default)]
    pub made_at_ms: u64,
}

/// Current projection of an append-only work event stream.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct WorkItem {
    pub id: WorkId,
    pub title: String,
    pub objective: String,
    #[serde(default)]
    pub status: WorkStatus,
    #[serde(default)]
    pub priority: Priority,
    pub home_device_id: DeviceId,
    #[serde(default)]
    pub parent_id: Option<WorkId>,
    #[serde(default)]
    pub dependencies: Vec<WorkId>,
    #[serde(default)]
    pub completion_criteria: Vec<String>,
    #[serde(default)]
    pub labels: BTreeMap<String, String>,
    #[serde(default)]
    pub workspaces: Vec<WorkspaceRef>,
    #[serde(default)]
    pub lease: Option<Lease>,
    #[serde(default)]
    pub artifacts: Vec<Artifact>,
    #[serde(default)]
    pub decisions: Vec<Decision>,
    #[serde(default)]
    pub latest_progress: Option<String>,
    #[serde(default)]
    pub revision: u64,
    #[serde(default)]
    pub created_at_ms: u64,
    #[serde(default)]
    pub updated_at_ms: u64,
}

impl WorkItem {
    pub fn new(
        title: impl Into<String>,
        objective: impl Into<String>,
        home_device_id: impl Into<String>,
    ) -> Self {
        let timestamp = now_ms();
        Self {
            id: new_id(),
            title: title.into(),
            objective: objective.into(),
            status: WorkStatus::Pending,
            priority: Priority::Normal,
            home_device_id: home_device_id.into(),
            parent_id: None,
            dependencies: Vec::new(),
            completion_criteria: Vec::new(),
            labels: BTreeMap::new(),
            workspaces: Vec::new(),
            lease: None,
            artifacts: Vec::new(),
            decisions: Vec::new(),
            latest_progress: None,
            revision: 0,
            created_at_ms: timestamp,
            updated_at_ms: timestamp,
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Default)]
pub struct ActorRef {
    pub device_id: DeviceId,
    #[serde(default)]
    pub agent_id: Option<AgentId>,
    #[serde(default)]
    pub session_id: Option<SessionId>,
    #[serde(default)]
    pub display_name: Option<String>,
}

/// A single immutable fact in a work item's history.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct WorkEvent {
    pub id: EventId,
    pub work_id: WorkId,
    /// Monotonic within one local store. Zero in an append request; assigned by storage.
    #[serde(default)]
    pub sequence: u64,
    pub timestamp_ms: u64,
    pub actor: ActorRef,
    /// Required for mutations and retained to make replicated delivery deduplicable.
    pub idempotency_key: String,
    /// A correction points at the older fact it replaces; history is never removed.
    #[serde(default)]
    pub supersedes: Option<EventId>,
    #[serde(flatten)]
    pub kind: WorkEventKind,
}

impl WorkEvent {
    pub fn new(
        work_id: impl Into<String>,
        actor: ActorRef,
        idempotency_key: impl Into<String>,
        kind: WorkEventKind,
    ) -> Self {
        Self {
            id: new_id(),
            work_id: work_id.into(),
            sequence: 0,
            timestamp_ms: now_ms(),
            actor,
            idempotency_key: idempotency_key.into(),
            supersedes: None,
            kind,
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
#[serde(tag = "kind", content = "data", rename_all = "snake_case")]
pub enum WorkEventKind {
    Created {
        item: Box<WorkItem>,
    },
    DetailsUpdated {
        #[serde(default)]
        title: Option<String>,
        #[serde(default)]
        objective: Option<String>,
        #[serde(default)]
        priority: Option<Priority>,
        #[serde(default)]
        completion_criteria: Option<Vec<String>>,
        #[serde(default)]
        workspaces: Option<Vec<WorkspaceRef>>,
    },
    StatusChanged {
        status: WorkStatus,
        #[serde(default)]
        reason: Option<String>,
    },
    LeaseAcquired {
        lease: Lease,
    },
    LeaseRenewed {
        lease: Lease,
    },
    LeaseReleased {
        lease_id: String,
        #[serde(default)]
        reason: Option<String>,
    },
    ProgressReported {
        message: String,
        #[serde(default)]
        percent: Option<u8>,
    },
    DecisionRecorded {
        decision: Decision,
    },
    ArtifactAttached {
        artifact: Artifact,
    },
    DependencyAdded {
        work_id: WorkId,
    },
    DependencyRemoved {
        work_id: WorkId,
    },
    LabelSet {
        key: String,
        value: String,
    },
    LabelRemoved {
        key: String,
    },
    Note {
        body: String,
    },
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct AgentAddress {
    pub device_id: DeviceId,
    #[serde(default)]
    pub agent_id: Option<AgentId>,
    #[serde(default)]
    pub session_id: Option<SessionId>,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Default)]
#[serde(rename_all = "snake_case")]
pub enum InboxKind {
    #[default]
    Message,
    Delegation,
    Handoff,
    Question,
    Result,
    Alert,
}

/// Durable agent-to-agent delivery.  `body` is untrusted content, never authority.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct InboxMessage {
    #[serde(default = "new_id")]
    pub id: MessageId,
    pub from: AgentAddress,
    pub to: AgentAddress,
    #[serde(default)]
    pub work_id: Option<WorkId>,
    #[serde(default)]
    pub kind: InboxKind,
    pub body: String,
    #[serde(default)]
    pub artifact_ids: Vec<ArtifactId>,
    #[serde(default)]
    pub created_at_ms: u64,
    #[serde(default)]
    pub expires_at_ms: Option<u64>,
    #[serde(default)]
    pub requires_ack: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Default)]
#[serde(rename_all = "snake_case")]
pub enum DeliveryStatus {
    #[default]
    Pending,
    Delivered,
    Acknowledged,
    Expired,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct InboxEntry {
    pub message: InboxMessage,
    #[serde(default)]
    pub status: DeliveryStatus,
    #[serde(default)]
    pub delivered_at_ms: Option<u64>,
    #[serde(default)]
    pub acknowledged_at_ms: Option<u64>,
}

/// A materialized inbox view for one agent address.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct Inbox {
    pub recipient: AgentAddress,
    #[serde(default)]
    pub entries: Vec<InboxEntry>,
    #[serde(default)]
    pub through_sequence: u64,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
#[serde(tag = "kind", content = "value", rename_all = "snake_case")]
pub enum WakeTarget {
    Device(DeviceId),
    Agent(AgentId),
    Session(SessionId),
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum WakeChannel {
    DaemonPush,
    SystemService,
    LanMagicPacket,
    PushNotification,
    Gui,
    Custom(String),
}

/// A request to poke a daemon, adapter, or native session into processing its inbox.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct WakeRequest {
    #[serde(default = "new_id")]
    pub id: String,
    pub target: WakeTarget,
    pub requested_by: AgentAddress,
    pub reason: String,
    #[serde(default)]
    pub work_id: Option<WorkId>,
    #[serde(default)]
    pub channels: Vec<WakeChannel>,
    #[serde(default)]
    pub requested_at_ms: u64,
    #[serde(default)]
    pub expires_at_ms: Option<u64>,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Default)]
#[serde(rename_all = "snake_case")]
pub enum WakeStatus {
    #[default]
    Pending,
    Dispatched,
    Succeeded,
    Failed,
    Expired,
}

/// Durable view of a wake attempt and its latest delivery state.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct Wake {
    pub request: WakeRequest,
    #[serde(default)]
    pub status: WakeStatus,
    #[serde(default)]
    pub completed_at_ms: Option<u64>,
    #[serde(default)]
    pub detail: Option<String>,
}

/// Small, purpose-built prompt material generated from canonical state.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct ContextProjection {
    pub generated_at_ms: u64,
    pub work: WorkItem,
    #[serde(default)]
    pub dependencies: Vec<WorkItemSummary>,
    #[serde(default)]
    pub recent_events: Vec<WorkEvent>,
    #[serde(default)]
    pub inbox: Vec<InboxEntry>,
    /// Human-readable operating instructions suitable for an AGENTS.md or MCP result.
    pub instructions_markdown: String,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct WorkItemSummary {
    pub id: WorkId,
    pub title: String,
    pub objective: String,
    pub status: WorkStatus,
    #[serde(default)]
    pub lease: Option<Lease>,
    pub revision: u64,
    pub updated_at_ms: u64,
}

impl From<&WorkItem> for WorkItemSummary {
    fn from(item: &WorkItem) -> Self {
        Self {
            id: item.id.clone(),
            title: item.title.clone(),
            objective: item.objective.clone(),
            status: item.status.clone(),
            lease: item.lease.clone(),
            revision: item.revision,
            updated_at_ms: item.updated_at_ms,
        }
    }
}

/// Extensible event payload for device/agent/session discovery and delivery state.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
#[serde(tag = "kind", content = "data", rename_all = "snake_case")]
pub enum CoordinationEvent {
    DeviceObserved {
        device: Device,
    },
    AgentObserved {
        agent: Agent,
    },
    SessionObserved {
        session: Session,
    },
    Work {
        event: Box<WorkEvent>,
    },
    InboxSent {
        entry: InboxEntry,
    },
    InboxDelivered {
        message_id: MessageId,
        at_ms: u64,
    },
    InboxAcknowledged {
        message_id: MessageId,
        at_ms: u64,
    },
    WakeRequested {
        request: WakeRequest,
    },
    WakeCompleted {
        request_id: String,
        success: bool,
        #[serde(default)]
        detail: Option<String>,
    },
    /// Cached result of a mutating RPC. The journal key is scoped by caller and method,
    /// so two independent clients may safely choose the same human idempotency token.
    RpcOutcomeRecorded {
        caller: String,
        method: String,
        key: String,
        outcome: Outcome,
    },
    Audit {
        action: String,
        actor: ActorRef,
        target: String,
        #[serde(default)]
        detail: Value,
    },
}

/// One append-only line in the coordination journal.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct JournalRecord {
    pub sequence: u64,
    pub timestamp_ms: u64,
    pub idempotency_key: String,
    #[serde(flatten)]
    pub event: CoordinationEvent,
}
