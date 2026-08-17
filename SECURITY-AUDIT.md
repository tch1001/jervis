# Jervis integration and security audit

Audit date: 2026-08-17
Scope: the initial Rust daemon/protocol/CLI foundation, native-history adapters, installer,
and the documented remote-access design. This is a source and deterministic integration
review, not a penetration test of iroh, an operating system login backend, or a production
relay.

## Bottom line

Jervis is a credible coordination prototype, but it is **not yet an unattended remote
recovery system**. The durable work/inbox model, expiring leases, exact session profiles,
peer public-key allowlist, per-method remote scopes, private state files, bounded local
frames, and replay protection are useful foundations. They do not yet prove the user's
stronger goal of never needing physical access.

Do not retire SSH, serial, IPMI/BMC, a managed PDU, or KVM-over-IP yet. In particular,
there is currently no implemented credential-safe human login channel, GUI capture/input
provider, wake-on-LAN/BMC provider, deterministic offline replication, or demonstrated
recovery after reboot and user logout.

## Highest-priority findings

### JRV-SEC-001 — `local-only` is not `human-only` (high)

The local Unix socket treats every connected process as `Caller::Local`. The router's
`peer.add` and `peer.remove` checks therefore prevent *remote* use but do not distinguish
an administrator UI from Claude, Codex, an adapter, or compromised code running under the
same Unix account. A shell-capable agent can use the generic RPC call surface directly;
hiding peer methods from MCP is not an authorization boundary.

Impact: an agent with local socket access can potentially change the fleet trust root and
grant a new peer remote session/GUI scopes. That violates the stated invariant that
agent-derived activity cannot upgrade its own authority.

Required mitigation: introduce authenticated local-client identities and roles. Trust
changes, credential entry, and recovery-policy changes need a human-authorized admin
channel with a separate credential or OS-mediated confirmation. Enforce the distinction
inside the daemon, not only in CLI/MCP command discovery. Add a negative end-to-end test
showing an ordinary agent client receives `forbidden` for every admin method.

### JRV-SEC-002 — Provider effect classification (resolved during review)

An earlier implementation inferred read-only behavior from suffixes such as `.status`.
This was changed during the review: the router now has an explicit finite allowlist of
read methods, and every unknown provider method defaults to effectful. A regression test
confirms that a provider method such as `gui.status` still receives idempotency and audit
controls. Future dynamic capability metadata must preserve this fail-closed default.

### JRV-READY-001 — Credential-assisted login is design-only (release blocker)

`session.help_login` delegates to an optional provider, but the reviewed tree has no
human client, ephemeral end-to-end secret channel, display binding, focus-loss handling,
expiry enforcement, or login provider. The generic session/input and RPC paths are not a
safe substitute: their parameters may be serialized, audited indirectly, retained by
clients, or exposed to agents.

Required evidence before claiming remote login support:

- a separate human-facing client that agents and MCP cannot invoke as themselves;
- ephemeral keys and memory-only credential bytes, with no reconnect or replay;
- target display/session binding and close-on-submit/timeout/focus change;
- redaction tests covering daemon logs, audit, work journal, idempotency state, crashes,
  and both Claude/Codex histories;
- supported backends tested on each claimed OS, including honest failure on secure
  desktops, hardware keys, biometrics, and CAPTCHAs.

### JRV-READY-002 — Wake is recorded, not guaranteed to wake anything (release blocker)

Wake requests are durably represented in coordination state, but the built-in
notification queue is memory-only and bounded. Delivery depends on an optional
`wake.dispatch` provider; no supervised agent adapter, desktop notification backend,
Wake-on-LAN provider, BMC/PDU provider, retry worker, or restart recovery is implemented.
After a daemon restart, a previously queued notification is not automatically delivered.

Required mitigation: persist delivery attempts and acknowledgements, recover unexpired
requests on startup, make delivery channels explicit, and distinguish `queued`,
`delivered`, and `agent_ready` using observed evidence. Add daemon-restart and duplicate
delivery tests.

### JRV-READY-003 — The software cannot provide a literal no-physical-access guarantee

A daemon inside the host OS cannot repair loss of power, firmware settings, boot-media or
kernel failure, pre-network full-disk unlock, broken network equipment, or a wedged daemon.
The installed systemd **user** unit may also be unavailable before user login or after
logout unless the platform's user-manager/linger policy is configured appropriately.

Required mitigation: define supported recovery tiers. For the strongest tier, require
and test redundant networking plus locally configured BMC/IPMI, serial, PDU, or KVM
capabilities. Provide an install-time readiness check that reboots the device, logs the
user out, and verifies recovery from a different node. Never advertise the strong
guarantee from a software-only node.

## Additional findings

### JRV-SEC-003 — Secret exclusion remains necessarily incomplete (medium)

During review, persistent coordination methods gained a 1 MiB request limit, a 256 KiB
per-string limit, and rejection of several high-confidence credential shapes (private-key
headers, bearer authorization, common GitHub/OpenAI token prefixes, AWS secrets, and
session cookies). Login assistance also recursively rejects credential-named fields.

Those are useful guardrails, not a proof that arbitrary work objectives/events and inbox
bodies contain no secrets. A mistaken or prompt-injected agent can still persist an
unrecognized password, token, cookie, recovery code, or private datum in the work journal,
snapshot, idempotency outcomes, or native vendor history.

Required mitigation: add an explicit local-only secret type that ordinary APIs cannot
serialize, UI warnings, configurable secret scanning, retention/redaction tools, and
canary tests across every persistent file and log. False positives must fail safely
without encouraging users to weaken the credential boundary.

### JRV-SEC-004 — Local clients share one broad authority domain (medium)

Possession of the per-user socket currently permits built-in process starts, session
input, wake requests, provider registration, and generic capability calls. Unix directory
mode `0700` protects against other UIDs but does not isolate differently trusted agents
under the same account.

Required mitigation: assign scopes to local client credentials just as to remote peers;
give MCP/readers a read-oriented profile and require a distinct controller identity for
session and GUI effects. Consider separate OS users or brokered portals for hostile
content-processing agents.

### JRV-SEC-005 — Caller-selected working directories broaden powerful profiles (medium)

`session.start` selects an exact executable/argv profile, which correctly avoids an
ambient shell, but the caller may supply any existing directory accessible to the daemon
user. For a profile such as Codex or Claude, the working directory materially determines
what data and repositories the process can inspect or change.

Required mitigation: add per-profile allowed workspace roots (with canonical-path and
symlink checks), or make `cwd` a locally defined named parameter. Audit the resolved
workspace without recording sensitive path contents when policy marks them private.

### JRV-SEC-006 — Durable idempotency stores complete provider outcomes (medium)

Replay safety persists the exact outcome. This is correct for idempotency, but a provider
can return screen content, terminal output, or another sensitive value which then becomes
durable state. Metadata-only auditing does not prevent this second persistence path.

Required mitigation: provider metadata must declare a replay strategy (`persist_result`,
`persist_digest`, or `indeterminate_after_effect`) and result sensitivity. Login/GUI/input
providers must never persist raw sensitive results.

### JRV-OPS-001 — Pairing, rotation, and revocation are not operationally complete (medium)

Peer allowlisting and exact scopes exist, and inbound scope checks are performed per call.
There is not yet a safe user-facing pairing ceremony, key verification, recovery-key
rotation flow, live policy reload story, fleet-wide revocation workflow, or certificate/
identity backup guidance. A hand-edited peer file is insufficient for "clone and it just
works" without inviting unsafe automatic trust.

Required mitigation: implement an explicit two-sided pairing ceremony with out-of-band
verification, conservative scope templates, human-only approval, rotation, revocation,
and lost-device handling. Convenience discovery must never imply trust.

### JRV-OPS-002 — Multi-node operation lacks an offline deterministic test mode (medium)

Iroh transport exists, but endpoint discovery is tied to configured discovery services;
the `mdns` option currently logs that it is using iroh discovery rather than providing a
standalone LAN mDNS implementation. There is no deterministic address injection or
in-process two-node harness suitable for offline CI. The opt-in live integration test did
successfully prove authenticated routing, omitted-scope denial, remote idempotency, live
revocation, and pre-RPC unknown-peer rejection using the available iroh services, but a
third-party discovery/relay outage would make that test unsuitable as the required CI
gate.

Required mitigation: add a test-only or administrator-configured direct-address path and
an in-process ephemeral endpoint harness. CI should run two nodes, prove an unknown key is
rejected before application dispatch, pair both directions, exercise one permitted and
one omitted scope, replay a mutation, revoke the peer, and verify the existing connection
immediately loses authority.

### JRV-OPS-003 — Embedded suitability is not yet budgeted (low)

The daemon has no Python, GUI, database-server, or LLM runtime dependency, which is a good
baseline. On the review host, the stripped x86-64 glibc release daemon measured
18,776,328 bytes and approximately 7,920 KiB idle RSS with mesh disabled. This is
encouraging for Linux single-board computers, but it is only one sample. No startup-time,
file-write, CPU, network-traffic, or architecture-specific budget is enforced, and
"embedded" spans devices with very different constraints.

Required mitigation: name a minimum reference device and add release-size plus idle-RSS
budgets in CI. Provide feature flags or a smaller transport profile if the measured binary
or memory use exceeds that target. Exercise read-only flash and abrupt-power-loss cases.

## Positive controls observed

- Node identities use generated iroh keys and reject overly permissive key-file modes.
- The node home, runtime, store, journal, snapshot, audit, and idempotency paths use
  private directory/file modes in the reviewed implementation.
- Unknown network peers are rejected by an iroh post-handshake allowlist hook before an
  application RPC stream is accepted.
- Remote calls are checked against target-owned exact/prefix method scopes on each call;
  a peer cannot relay or broadcast through another node.
- Named process profiles use an executable plus argv without shell evaluation, clear the
  inherited environment, and separately opt into remote start and stdin.
- Work state is append-only, validates transitions before writing, syncs the journal,
  repairs only incomplete crash tails, and retains superseding history.
- Claims have bounded expiries, and replay protection is persisted before effects.
- Unknown provider methods default to effectful; only an explicit read allowlist skips
  idempotency and effect auditing.
- Persistent coordination payloads are bounded and reject several obvious credential
  formats before journaling.
- The ordinary MCP surface does not advertise login or peer-management methods.
- Audit records intentionally exclude request bodies and input/screen data.

## Verification performed

The following checks passed on the review host:

- `./scripts/check.sh`: formatting, clippy with warnings denied, 48 Rust unit tests,
  eight native-history adapter tests, binary build, and three deterministic black-box
  tests. The black-box suite covers CLI work/lease/events, inbox send/list/limit/ack,
  bounded context, session start/send/stop, wake recording, state across daemon restart,
  versioned/fragmented/oversized frames, and idempotent replay across restart.
- `./scripts/mesh-smoke.sh`: a real two-node iroh test passed. It covered authenticated
  remote calls, an omitted-scope denial, remote work replay exactly once, live peer
  revocation, and fresh-connection rejection before application RPC decoding.
- `./scripts/install-smoke.sh`: the documented no-service release installation produced
  working `jervisd` and `jervis` binaries and booted a fresh isolated node.
- State directory, socket, identity, journal, audit, config, and idempotency file modes
  were checked at the running-process boundary; audit entries contained method metadata
  but not inbox/session bodies.

GitHub workflows run the deterministic checks and clean-install smoke test. A separately
triggered workflow runs the external-service-dependent mesh test.

## Required release gates

Before any release described as safe remote administration, all of the following need
passing evidence:

1. Unknown-peer, omitted-scope, local-role, replay, and live-revocation negative tests.
2. Two-node direct and relayed work/inbox/context/session/wake tests across daemon restart.
3. Credential canary searches across every persistent file, log, frame capture, history,
   and crash path.
4. Human-login channel review plus OS-specific end-to-end tests.
5. GUI observation/input scope separation and local confirmation tests.
6. Cold reboot, user logout, daemon crash-loop, network partition, relay outage, and
   power-controller recovery drills from another physical device.
7. Identity backup/rotation/revocation and lost-device exercises.
8. A documented embedded target with release size, idle RSS, CPU, traffic, and storage
   budgets enforced in CI.

Until those gates pass, documentation should continue to call Jervis an early working
foundation and retain the current warning to keep independent recovery access.
