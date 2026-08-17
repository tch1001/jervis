//! Versioned newline-delimited JSON RPC frames and authorization helpers.

use std::fmt;
use std::path::PathBuf;
use std::str::FromStr;

use serde::de::DeserializeOwned;
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use serde_json::Value;

use crate::{Device, new_id};

/// Bumped only for a breaking wire change.
pub const PROTOCOL_VERSION: u16 = 1;
pub const RPC_ALPN: &[u8] = b"jervis/rpc/1";
pub const MAX_FRAME_BYTES: usize = 8 * 1024 * 1024;
pub const MAX_CALL_TIMEOUT_MS: u64 = 15 * 60 * 1000;

pub fn validate_protocol_version(version: u16) -> Result<(), RpcError> {
    if version == PROTOCOL_VERSION {
        Ok(())
    } else {
        Err(RpcError::new(
            "unsupported_version",
            format!("protocol version {version} is unsupported; expected {PROTOCOL_VERSION}"),
        ))
    }
}

/// Generic version envelope for the language-friendly local client/provider frames.
///
/// `WireFrame` is convenient when both directions share one enum.  `Versioned` plus
/// `ClientFrame`/`ServerFrame` keeps the familiar directional API used by adapters.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct Versioned<T> {
    #[serde(rename = "v")]
    pub version: u16,
    #[serde(flatten)]
    pub frame: T,
}

impl<T> Versioned<T> {
    pub fn new(frame: T) -> Self {
        Self {
            version: PROTOCOL_VERSION,
            frame,
        }
    }

    pub fn validate_version(&self) -> Result<(), RpcError> {
        validate_protocol_version(self.version)
    }
}

/// Frames sent by a local CLI, agent adapter, or capability provider.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
#[serde(tag = "t", rename_all = "snake_case")]
pub enum ClientFrame {
    Hello {
        name: String,
    },
    Register {
        capability: String,
        methods: Vec<String>,
        #[serde(default)]
        exclusive: bool,
    },
    Subscribe {
        topics: Vec<String>,
    },
    Call {
        id: u64,
        #[serde(default)]
        target: String,
        method: String,
        #[serde(default)]
        params: Value,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        idempotency_key: Option<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        timeout_ms: Option<u64>,
    },
    Result {
        id: u64,
        #[serde(flatten)]
        outcome: Outcome,
    },
    Event {
        topic: String,
        payload: Value,
    },
}

/// Frames sent by the local daemon to a CLI, adapter, or provider.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
#[serde(tag = "t", rename_all = "snake_case")]
pub enum ServerFrame {
    Welcome {
        node_id: String,
        node_name: String,
        version: String,
    },
    Registered {
        capability: String,
        methods: Vec<String>,
    },
    Rejected {
        capability: String,
        reason: String,
    },
    Call {
        id: u64,
        method: String,
        #[serde(default)]
        params: Value,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        idempotency_key: Option<String>,
    },
    Result {
        id: u64,
        #[serde(flatten)]
        outcome: Outcome,
    },
    Event {
        topic: String,
        payload: Value,
    },
}

/// Well-known method names shared by clients, adapters, and the daemon.
pub mod methods {
    pub const NODE_INFO: &str = "node.info";
    pub const MESH_PEERS: &str = "mesh.peers";
    pub const DEVICE_LIST: &str = "device.list";
    pub const AGENT_LIST: &str = "agent.list";
    pub const AGENT_GET: &str = "agent.get";
    pub const AGENT_REGISTER: &str = "agent.register";
    pub const SESSION_LIST: &str = "session.list";
    pub const SESSION_GET: &str = "session.get";
    pub const SESSION_START: &str = "session.start";
    pub const SESSION_SEND: &str = "session.send";
    pub const SESSION_HELP_LOGIN: &str = "session.help_login";
    pub const SESSION_STOP: &str = "session.stop";
    pub const SHELL_LIST: &str = "shell.list";
    pub const SHELL_OPEN: &str = "shell.open";
    pub const SHELL_READ: &str = "shell.read";
    pub const SHELL_WRITE: &str = "shell.write";
    pub const SHELL_RESIZE: &str = "shell.resize";
    pub const SHELL_CLOSE: &str = "shell.close";
    pub const GUI_DISPLAYS: &str = "gui.displays";
    pub const GUI_WINDOWS: &str = "gui.windows";
    pub const GUI_SCREENSHOT: &str = "gui.screenshot";
    pub const GUI_INPUT_BEGIN: &str = "gui.input.begin";
    pub const GUI_INPUT_END: &str = "gui.input.end";
    pub const GUI_CLICK: &str = "gui.click";
    pub const GUI_TYPE: &str = "gui.type";
    pub const GUI_KEY: &str = "gui.key";
    pub const WORK_CREATE: &str = "work.create";
    pub const WORK_GET: &str = "work.get";
    pub const WORK_LIST: &str = "work.list";
    pub const WORK_EVENTS: &str = "work.events";
    pub const WORK_APPEND_EVENT: &str = "work.append_event";
    pub const WORK_CLAIM: &str = "work.claim";
    pub const WORK_RENEW: &str = "work.renew";
    pub const WORK_RELEASE: &str = "work.release";
    pub const WORK_CONTEXT: &str = "work.context";
    pub const INBOX_SEND: &str = "inbox.send";
    pub const INBOX_LIST: &str = "inbox.list";
    pub const INBOX_ACK: &str = "inbox.ack";
    pub const WAKE_SEND: &str = "wake.send";
}

/// Where a call runs.  Serialized as `local`, `all`, or `device:<id>` for easy clients.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub enum Target {
    #[default]
    Local,
    Device(String),
    All,
}

impl Target {
    pub fn parse(value: &str) -> Self {
        match value {
            "" | "self" | "local" => Self::Local,
            "*" | "all" => Self::All,
            value => Self::Device(value.strip_prefix("device:").unwrap_or(value).to_owned()),
        }
    }
}

impl fmt::Display for Target {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Local => f.write_str("local"),
            Self::Device(id) => write!(f, "device:{id}"),
            Self::All => f.write_str("all"),
        }
    }
}

impl FromStr for Target {
    type Err = std::convert::Infallible;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Ok(Self::parse(s))
    }
}

impl Serialize for Target {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        serializer.serialize_str(&self.to_string())
    }
}

impl<'de> Deserialize<'de> for Target {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        Ok(Self::parse(&String::deserialize(deserializer)?))
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct RpcRequest {
    pub id: String,
    #[serde(default)]
    pub target: Target,
    pub method: String,
    #[serde(default)]
    pub params: Value,
    /// Required by every mutating built-in method.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub idempotency_key: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub timeout_ms: Option<u64>,
}

impl RpcRequest {
    pub fn new(method: impl Into<String>, params: Value) -> Self {
        Self {
            id: new_id(),
            target: Target::Local,
            method: method.into(),
            params,
            idempotency_key: None,
            timeout_ms: None,
        }
    }

    pub fn mutation(
        method: impl Into<String>,
        params: Value,
        idempotency_key: impl Into<String>,
    ) -> Self {
        Self {
            id: new_id(),
            target: Target::Local,
            method: method.into(),
            params,
            idempotency_key: Some(idempotency_key.into()),
            timeout_ms: None,
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct RpcError {
    pub code: String,
    pub message: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub data: Option<Value>,
    #[serde(default)]
    pub retryable: bool,
}

impl RpcError {
    pub fn new(code: impl Into<String>, message: impl Into<String>) -> Self {
        Self {
            code: code.into(),
            message: message.into(),
            data: None,
            retryable: false,
        }
    }

    pub fn bad_request(message: impl Into<String>) -> Self {
        Self::new("bad_request", message)
    }

    pub fn no_such_method(method: &str) -> Self {
        Self::new("no_such_method", format!("no provider offers `{method}`"))
    }

    pub fn forbidden(method: &str) -> Self {
        Self::new("forbidden", format!("caller is not scoped for `{method}`"))
    }

    pub fn conflict(message: impl Into<String>) -> Self {
        Self::new("conflict", message)
    }

    pub fn not_found(kind: &str, id: &str) -> Self {
        Self::new("not_found", format!("{kind} `{id}` does not exist"))
    }

    pub fn unreachable(device: &str) -> Self {
        let mut error = Self::new("unreachable", format!("no route to device `{device}`"));
        error.retryable = true;
        error
    }

    pub fn internal(message: impl Into<String>) -> Self {
        Self::new("internal", message)
    }
}

impl fmt::Display for RpcError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for RpcError {}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Default)]
pub struct Outcome {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ok: Option<Value>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub error: Option<RpcError>,
}

impl Outcome {
    pub fn ok(value: Value) -> Self {
        Self {
            ok: Some(value),
            error: None,
        }
    }

    pub fn err(error: RpcError) -> Self {
        Self {
            ok: None,
            error: Some(error),
        }
    }

    pub fn into_result(self) -> Result<Value, RpcError> {
        match (self.ok, self.error) {
            (_, Some(error)) => Err(error),
            (Some(value), None) => Ok(value),
            (None, None) => Err(RpcError::internal("response contains no outcome")),
        }
    }
}

impl From<Result<Value, RpcError>> for Outcome {
    fn from(result: Result<Value, RpcError>) -> Self {
        match result {
            Ok(value) => Self::ok(value),
            Err(error) => Self::err(error),
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum ClientRole {
    Cli,
    Adapter,
    Agent,
    Daemon,
    Other,
}

/// Every bus line is one `WireFrame`, with a mandatory protocol version.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct WireFrame {
    #[serde(rename = "v")]
    pub version: u16,
    #[serde(flatten)]
    pub body: FrameBody,
}

impl WireFrame {
    pub fn new(body: FrameBody) -> Self {
        Self {
            version: PROTOCOL_VERSION,
            body,
        }
    }

    pub fn request(request: RpcRequest) -> Self {
        Self::new(FrameBody::Request { request })
    }

    pub fn response(id: impl Into<String>, outcome: Outcome) -> Self {
        Self::new(FrameBody::Response {
            response: RpcResponse {
                id: id.into(),
                outcome,
            },
        })
    }

    pub fn validate_version(&self) -> Result<(), RpcError> {
        validate_protocol_version(self.version)
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
#[serde(tag = "type", rename_all = "snake_case")]
pub enum FrameBody {
    Hello {
        client_id: String,
        name: String,
        role: ClientRole,
    },
    Welcome {
        device: Device,
        daemon_version: String,
    },
    Register {
        capability: String,
        methods: Vec<String>,
        #[serde(default)]
        exclusive: bool,
    },
    Registered {
        capability: String,
        methods: Vec<String>,
    },
    Subscribe {
        topics: Vec<String>,
    },
    Request {
        #[serde(flatten)]
        request: RpcRequest,
    },
    Response {
        #[serde(flatten)]
        response: RpcResponse,
    },
    Event {
        topic: String,
        event_id: String,
        #[serde(default)]
        payload: Value,
    },
    Ping {
        nonce: String,
    },
    Pong {
        nonce: String,
    },
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct RpcResponse {
    pub id: String,
    #[serde(flatten)]
    pub outcome: Outcome,
}

/// Encodes one frame including the newline delimiter expected by the local bus.
pub fn encode_frame(frame: &WireFrame) -> Result<Vec<u8>, RpcError> {
    encode_ndjson(frame)
}

/// Encodes any directional or shared frame as exactly one bounded NDJSON line.
pub fn encode_ndjson<T: Serialize>(frame: &T) -> Result<Vec<u8>, RpcError> {
    let mut encoded =
        serde_json::to_vec(frame).map_err(|error| RpcError::internal(error.to_string()))?;
    if encoded.len() > MAX_FRAME_BYTES {
        return Err(RpcError::bad_request("frame exceeds MAX_FRAME_BYTES"));
    }
    encoded.push(b'\n');
    Ok(encoded)
}

/// Decodes one NDJSON line, rejecting oversized or incompatible frames.
pub fn decode_frame<T: DeserializeOwned>(line: &[u8]) -> Result<T, RpcError> {
    decode_ndjson(line)
}

/// Decodes one bounded NDJSON line. Version envelopes must additionally be validated.
pub fn decode_ndjson<T: DeserializeOwned>(line: &[u8]) -> Result<T, RpcError> {
    if line.len() > MAX_FRAME_BYTES {
        return Err(RpcError::bad_request("frame exceeds MAX_FRAME_BYTES"));
    }
    serde_json::from_slice(line).map_err(|error| RpcError::bad_request(error.to_string()))
}

/// Returns whether one explicit scope permits a method.  Empty scopes deny all calls.
pub fn scope_allows(scopes: &[String], method: &str) -> bool {
    scopes.iter().any(|scope| {
        scope == "*"
            || scope == method
            || scope
                .strip_suffix('*')
                .is_some_and(|prefix| method.starts_with(prefix))
    })
}

/// Built-in operations whose replay could otherwise repeat a side effect.
pub fn method_requires_idempotency(method: &str) -> bool {
    matches!(
        method,
        methods::AGENT_REGISTER
            | methods::SESSION_START
            | methods::SESSION_SEND
            | methods::SESSION_HELP_LOGIN
            | methods::SESSION_STOP
            | methods::SHELL_OPEN
            | methods::SHELL_WRITE
            | methods::SHELL_RESIZE
            | methods::SHELL_CLOSE
            | methods::GUI_INPUT_BEGIN
            | methods::GUI_INPUT_END
            | methods::GUI_CLICK
            | methods::GUI_TYPE
            | methods::GUI_KEY
            | methods::WORK_CREATE
            | methods::WORK_APPEND_EVENT
            | methods::WORK_CLAIM
            | methods::WORK_RENEW
            | methods::WORK_RELEASE
            | methods::INBOX_SEND
            | methods::INBOX_ACK
            | methods::WAKE_SEND
    )
}

pub fn validate_request(request: &RpcRequest) -> Result<(), RpcError> {
    if request.id.trim().is_empty() {
        return Err(RpcError::bad_request("request id is empty"));
    }
    if request.method.trim().is_empty() || !request.method.contains('.') {
        return Err(RpcError::bad_request(
            "method must use a namespace.verb name",
        ));
    }
    if request
        .timeout_ms
        .is_some_and(|value| value > MAX_CALL_TIMEOUT_MS)
    {
        return Err(RpcError::bad_request("timeout exceeds maximum"));
    }
    if method_requires_idempotency(&request.method)
        && request
            .idempotency_key
            .as_deref()
            .is_none_or(|key| key.trim().is_empty())
    {
        return Err(RpcError::bad_request(
            "mutating method requires idempotency_key",
        ));
    }
    Ok(())
}

pub fn home_dir() -> PathBuf {
    std::env::var_os("JERVIS_HOME")
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("HOME").map(|home| PathBuf::from(home).join(".jervis")))
        .unwrap_or_else(|| PathBuf::from(".jervis"))
}

pub fn socket_path() -> PathBuf {
    std::env::var_os("JERVIS_SOCKET")
        .map(PathBuf::from)
        .unwrap_or_else(|| home_dir().join("run").join("jervisd.sock"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn request_frame_is_flat_versioned_ndjson() {
        let request = RpcRequest::mutation("work.create", json!({"title": "port"}), "once-1");
        let encoded = encode_frame(&WireFrame::request(request)).unwrap();
        assert_eq!(encoded.last(), Some(&b'\n'));
        let value: Value = serde_json::from_slice(&encoded).unwrap();
        assert_eq!(value["v"], 1);
        assert_eq!(value["type"], "request");
        assert_eq!(value["method"], "work.create");
        assert_eq!(value["idempotency_key"], "once-1");
        let decoded: WireFrame = decode_frame(&encoded).unwrap();
        decoded.validate_version().unwrap();
        assert!(matches!(decoded.body, FrameBody::Request { .. }));
    }

    #[test]
    fn mutating_builtin_requires_idempotency() {
        let request = RpcRequest::new(methods::SESSION_START, json!({}));
        let error = validate_request(&request).unwrap_err();
        assert_eq!(error.code, "bad_request");
        let request = RpcRequest::mutation(methods::SESSION_START, json!({}), "key");
        validate_request(&request).unwrap();
    }

    #[test]
    fn remote_control_mutations_require_idempotency_but_observation_does_not() {
        assert!(method_requires_idempotency(methods::SHELL_WRITE));
        assert!(method_requires_idempotency(methods::GUI_CLICK));
        assert!(!method_requires_idempotency(methods::SHELL_READ));
        assert!(!method_requires_idempotency(methods::GUI_SCREENSHOT));
    }

    #[test]
    fn target_and_scope_shapes_are_language_friendly() {
        assert_eq!(
            serde_json::to_string(&Target::Device("desk".into())).unwrap(),
            "\"device:desk\""
        );
        assert_eq!(Target::parse("desk"), Target::Device("desk".into()));
        assert!(scope_allows(&["work.*".into()], "work.context"));
        assert!(!scope_allows(&["work.*".into()], "wake.send"));
        assert!(!scope_allows(&[], "work.get"));
    }

    #[test]
    fn incompatible_versions_are_explicitly_rejected() {
        let mut frame = WireFrame::new(FrameBody::Ping { nonce: "n".into() });
        frame.version = PROTOCOL_VERSION + 1;
        assert_eq!(
            frame.validate_version().unwrap_err().code,
            "unsupported_version"
        );
    }
}
