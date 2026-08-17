# Security and threat model

Jervis connects machines that may expose terminals, agents, displays, and recovery
controls. Compromise therefore has the potential impact of remote administration even
though the protocol is not SSH. Security is an architectural property, not a later UI
setting.

## Trust boundaries

- **Node identity:** a private key represents one installation. Its public key is an
  address, not automatic trust.
- **Peer policy:** each target stores its own allowlist and exact method scopes. Pairing
  and trust edits are local-only.
- **Router:** an unknown key is denied before RPC decode; a known key is checked for the
  requested method before provider invocation.
- **Provider:** a provider applies local resource policy in addition to router scopes.
- **Agent:** agent text and artifacts are untrusted data even when the node is trusted.
- **Human-secret channel:** credentials are typed by a human into a dedicated encrypted
  input path and are never exposed to an agent-facing API.

## Required invariants

1. There is no default shell or caller-supplied executable. `session.start` selects a
   locally defined argv profile and never evaluates a shell string.
2. Every mutation requires an idempotency key. Duplicate frames cannot repeat effects.
3. Every effectful remote operation records caller, target, method, time, idempotency
   key, and result status. The audit event excludes request bodies and screen/input data.
4. Work events are append-only, preserve provenance, and cannot grant permissions.
5. Claims expire. Presence expires. Neither implies authority.
6. Passwords, API tokens, cookies, private keys, and recovery codes never enter prompts,
   transcripts, work events, logs, crash reports, or ordinary mesh frames.
7. Login input, peer changes, and trust-root changes have no agent-callable or MCP path.
8. GUI capture and GUI input are separate scopes. Observing a display never implies the
   ability to click or type, and input calls require a short-lived provider token.
9. The optional PTY provider is disabled by default. Its executable, argv, and workspace
   roots are local supervisor policy and can never be supplied through RPC.

## Capability examples

Grant the minimum complete method set, not a broad namespace wildcard:

```text
Read-only observer:
  node.info, device.list, agent.list, work.get, inbox.list,
  session.list, gui.windows, gui.screenshot

Coding collaborator:
  observer methods plus work.append_event, work.claim, inbox.send, wake.send,
  session.send

Recovery controller:
  explicitly selected session.start profiles, shell.open/write/close,
  gui.input.begin plus gui.click/type/key, device.wake
```

Recovery-controller access should use a separate peer identity and local confirmation
where practical. Never give effectful GUI/session methods to a general orchestrator that
also reads web pages, repositories, or arbitrary transcripts.

Shell and GUI parameters travel over the encrypted mesh but are intentionally absent
from audit records and durable coordination state. This is not a credential channel:
never type passwords, API keys, recovery codes, or session cookies through either
provider.

## Credential-assisted login

An agent may diagnose a logged-out session, ask the human to take over, and continue
after login. It may not see or type the credential. The human client establishes an
ephemeral end-to-end input channel bound to one target display/session and a short
expiry. Daemons route opaque input; no replay or reconnect is possible, and the audit
contains only begin/end metadata.

Biometric prompts, hardware security keys, CAPTCHAs, and some secure desktops may still
require a human or hardware present at the target. Jervis must report that limitation,
not weaken the OS boundary to work around it.

## Recovery limitations

Software running inside an OS cannot recover that same machine from power loss, firmware
setup, a failed kernel, broken networking, full-disk-unlock before networking, or a
wedged daemon. Wake-on-LAN helps only when firmware and the network support it. For a
true “never travel to the machine” guarantee, pair Jervis with redundant networking and
out-of-band hardware: IPMI/BMC, managed PDU, serial console, or a KVM device.

## Before exposing a node

- Test denial for an unknown key and for every omitted scope.
- Confirm identity/config/audit permissions are owner-only.
- Restrict command profiles and remote eligibility locally.
- Exercise request replay and verify the effect occurs once.
- Test direct and relayed connectivity without opening a public daemon port.
- Revoke a test peer and verify existing connections lose authority.
- Keep an out-of-band recovery path until remote login and restart have been tested after
  a real reboot.
