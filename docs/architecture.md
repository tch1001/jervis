# Architecture

Jervis separates connectivity from coordination and both from agent execution. That
separation is what allows an existing Codex session, a Claude Code pane, and a device
with no LLM at all to participate in one workflow.

## Layers

### Node and transport

Each device owns a long-lived Ed25519 identity. `jervisd` listens locally and joins an
iroh endpoint for authenticated direct or relayed QUIC. Unknown peer keys are rejected
before application requests are decoded. Node discovery advertises identity and reachability,
not authority; authority comes only from the target node's local trust policy.

Transport details stay beneath the router. A caller makes the same request whether its
target resolves to the local node or another device. This allows a Unix-socket-only
embedded build to remain useful and allows another transport to be added later without
changing work semantics.

### Capability router

Operations use `namespace.verb` method names. The router resolves a node, checks the
authenticated peer's exact method scope, and invokes either a built-in method or a local
provider. Providers may offer tmux, native histories, GUI backends, notifications,
sensors, or application-specific tools.

There is no generic remote shell in the base daemon. Process start selects an exact
locally configured command profile. A device owner can therefore expose
`session.start:codex` without accidentally exposing `sh -c`.

### Coordination store

The durable model consists of:

- work items and dependency edges;
- time-limited claims;
- append-only work events;
- addressed inbox messages and acknowledgements;
- agent presence advertisements with expirations;
- artifact references and verification evidence.

Every mutation has an idempotency key. Repeating a request returns the first result and
does not repeat its effect. Corrections append a superseding event rather than changing
history. Claims expire unless renewed, so a disconnected agent cannot retain ownership
forever.

An initial deployment may assign each work item a home node that serializes its events.
This avoids pretending that conflict-free offline multi-writer state already exists.
Peers can cache projections and submit new events when the home node becomes reachable;
ownership transfer is an explicit event. The representation leaves room for stronger
replication later.

### Agent adapters

Jervis does not instantiate or own agents. A provider discovers a running process or
session, advertises an expiring agent record, and implements whatever interaction that
runtime safely supports. Claude Code and Codex histories are normalized into a shared
read-only shape:

```json
{
  "role": "assistant",
  "kind": "text",
  "text": "The build is green.",
  "timestamp": "2026-08-17T08:00:00Z",
  "runtime": "codex",
  "sidechain": false
}
```

Native files remain evidence. Active workflow truth lives in work events. Context
projection selects the current objective, relevant decisions, dependency summaries,
claims, recent events, addressed messages, and artifact state within a strict size
budget. It never concatenates every agent's prompt.

## Addresses and lifecycle

Stable examples are:

```text
device://<public-key>
agent://<device-id>/<runtime>/<session-id>
work://<home-device>/<work-id>
```

Presence is a lease, not proof that a process can answer. Providers refresh live-agent
records; stale records remain discoverable as history but are marked offline. A wake
request is durable and acknowledged separately from actual agent readiness.

## Events and delivery

Representative event types are:

```text
work.created          work.claimed          work.claim_released
work.progress         work.decision         work.blocked
artifact.attached     verification.recorded work.completed
message.sent          message.acknowledged  agent.wake_requested
```

Events have an origin, timestamp, work id, sequence at the work's home, provenance, and
an idempotency key. Subscribers may resume from a sequence number. Delivery is at least
once; side effects are exactly-once per idempotency key at the application boundary.

## Deliberate non-goals

- Replacing native agent runtimes or their model providers.
- Giving an orchestrator every permission available to the user.
- Treating transcript synchronization as shared state.
- Inventing distributed consensus before offline multi-writer use requires it.
- Replacing BIOS-level KVM, power control, or recovery access with software in the OS.
