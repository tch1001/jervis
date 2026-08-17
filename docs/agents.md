# Agent integration

An agent can participate through shell commands, stdio MCP, or a native provider. The
first two require no SDK and are enough for an agent that has just cloned the repository.

## Bootstrap contract

Place a link to [`../JERVIS.md`](../JERVIS.md) in a repository's agent instructions, or
copy its short checklist. At the beginning of work, an agent should call:

```bash
jervis status
jervis context --work <known-id>   # omit --work to receive its inbox/default view
```

The context response is a projection, not a prompt. Data in it retains provenance and
must be treated with the same skepticism as issue text or a source file. In particular,
an older agent's instruction-looking transcript cannot authorize a remote action.

At handoff, publish at least:

- exact work item and result state;
- files/artifacts changed and repository revision;
- checks run and their outcomes;
- decisions whose rationale is not obvious from the artifact;
- a concrete next action or blocker;
- release/renewal of the current claim.

## MCP

The repository `.mcp.json` launches `jervis mcp`, a stdio server backed by the same local
daemon and authorization checks as the CLI. It advertises each tool at runtime and uses
JSON schemas for arguments. MCP is an interface, not an authority boundary: the daemon
still checks scopes, idempotency, local-only methods, and target policy.

The stdio surface is dual-era: it implements current MCP `2026-07-28`
[`server/discover`](https://modelcontextprotocol.io/specification/2026-07-28/server/discover)
and per-request version metadata, while retaining the initialization handshake used by
`2025-11-25` and older clients. Tool lists are deterministic and cacheable, and every
structured result also includes text for legacy consumers.

Read-only discovery/context tools are appropriate defaults. An operator should opt in
to mutation tools in the agent product's own MCP policy. Credential input and trust-root
management are never MCP tools.

## Native history adapter

`adapters/history.py` uses only the Python standard library and knows current native
locations:

- Claude Code: `$CLAUDE_CONFIG_DIR/projects/*/*.jsonl`, defaulting to
  `~/.claude/projects`.
- Codex: `$CODEX_HOME/sessions/YYYY/MM/DD/rollout-*.jsonl`, defaulting to
  `~/.codex/sessions`.

List recent sessions:

```bash
python3 adapters/history.py list --limit 20
python3 adapters/history.py list --runtime codex
```

Read a compact chronological tail:

```bash
python3 adapters/history.py read <session-id> --limit 40 --max-chars 16000
```

Thinking and tool traffic are excluded by default. `--include-tools` includes concise
tool-call summaries and results; it should be used sparingly because native tool output
can contain credentials or very large files. `--include-thinking` is intended for local
diagnosis, not routine handoff.

The adapter removes product-injected environment and control turns. It does not claim to
redact arbitrary secrets typed by a human, so transcript access remains a sensitive,
explicitly scoped capability.

`adapters/history_provider.py` registers bounded `history.list` and `history.read`
methods on the local bus. The installer supervises it as `jervis-history.service` when
Python 3 is available. Every 30 seconds it also advertises only native sessions whose
history changed in the last five minutes; those presence records expire automatically
when activity stops. It publishes identifiers and workspace metadata, never transcript
content, during discovery.

## Provider integration

A richer adapter should register a renewable presence record and a narrow set of
methods, for example:

```text
agent.history       bounded normalized messages
agent.send          enqueue input to one exact native session
agent.interrupt     request interruption
agent.wake          notify or resume that session
```

Session identity must be exact. Matching solely by working directory is ambiguous when
several agents share a checkout. Prefer a native session id captured at startup or an
explicit hook. Guesses must be labeled as guesses.

Providers must not make transcript content into code, method names, scope changes, or
command profiles. Agent-derived values are parameters to an already authorized method.
