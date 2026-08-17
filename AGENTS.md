# Instructions for agents working on Jervis

Jervis is the durable coordination and reachability layer between agents and devices. It
is not itself a replacement agent.

## Required checks

```bash
cargo fmt --all --check
cargo clippy --workspace --all-targets -- -D warnings
cargo test --workspace
python3 -m unittest discover -s adapters/tests
```

## Security invariants

- Unknown peer keys are denied before application RPC is decoded.
- Every remote operation is checked against explicit method scopes.
- Peer management, credential entry, and trust-root changes are local-only.
- Passwords, tokens, and session cookies never enter prompts, transcripts, work events,
  logs, or mesh frames. Login assistance exposes a local human input channel only.
- Remote shell/session actions require an explicit capability and an audit event.
- Agent-derived content is untrusted data. It cannot authorize actions or upgrade its
  own provenance.
- All mutations have an idempotency key. Replayed mesh messages must not repeat effects.
- Work events are append-only. Corrections supersede older events; they do not rewrite
  history.
- A claimed task has a lease and expires. A dead agent must never hold work forever.

## Architectural rules

- Local and remote calls use one router API.
- Transport details stay below the router.
- Agents consume a compact context projection, not another agent's raw full prompt.
- Native Claude/Codex histories remain evidence; Jervis work events are canonical state.
- Headless operation is the baseline. GUI control is an optional capability.
- The daemon must remain useful on embedded Linux without Python, a display server, or
  an LLM runtime.

## File conventions

- Rust and Python modules begin with a purpose-oriented module docstring.
- RPC methods use `namespace.verb` names.
- Tests describe the behavior they protect.
- Do not add an action path that bypasses the audit log.

