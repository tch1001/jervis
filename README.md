# Jervis

Jervis is a small, durable coordination and reachability layer for the agents and
devices you already use. It does **not** replace Claude Code, Codex, a shell, or a GUI.
It lets any authorized agent answer questions such as:

```text
What work is active on my other machines?
Continue the compiler proof that Codex left on desktop.
Wake the Claude session on laptop and give it this task.
Start the approved recovery session on the headless machine.
```

Every device runs `jervisd`. Nodes authenticate one another by public key and use iroh
for direct or relayed connectivity. The daemon exposes explicit capabilities rather than
an ambient remote shell. Work, decisions, messages, claims, and artifact references are
durable; each agent receives a compact context projection instead of another product's
full prompt.

> **Project status:** this repository is an early working foundation, not yet a safe
> replacement for emergency out-of-band access. The local daemon, durable work model,
> CLI surface, native history readers, and opt-in PTY/desktop providers are implemented.
> Login-assistance channels, suspend/Wake-on-LAN, and production relay deployment remain
> capability work. Keep SSH, serial, IPMI, or a hardware KVM until the recovery path has
> been tested on each device.

## Start on one machine

The only build prerequisite is Rust 1.91 or newer. Python is optional and is used only
by the Claude/Codex history adapter.

```bash
git clone https://github.com/degen2/jervis.git
cd jervis
./install.sh
```

The installer builds release binaries, copies them to `~/.local/bin`, and, when systemd
user services are available, starts `jervisd`. If Python 3 is present it also starts the
optional native-history provider. Shell and GUI providers are copied but remain disabled
until explicitly configured. It never uses `sudo`. To build without installing a
service:

```bash
./install.sh --no-service
```

Check the node and learn the surface:

```bash
jervis status
jervis devices
jervis agents
jervis --help
```

Run from the checkout without installing:

```bash
cargo run -p jervisd
cargo run -p jervis-cli -- status
```

## Give an agent context immediately

The shortest bootstrap instruction is:

> Read `JERVIS.md`, then run `jervis context` before acting. Use `jervis inbox` for
> addressed messages and `jervis work list` for unclaimed work.

[`JERVIS.md`](JERVIS.md) is deliberately short enough to add to an agent's project
instructions. `jervis mcp` also exposes the same discovery and work operations over
stdio MCP, so an MCP-capable agent can use structured tools instead of shell commands.
An example workspace configuration is in [`.mcp.json`](.mcp.json).

Jervis does not inject one vendor's transcript into another as instructions. The
optional history adapter returns normalized, bounded evidence:

```bash
python3 adapters/history.py list
python3 adapters/history.py read <session-id>
```

This makes a Claude-to-Codex pivot legible while filtering synthetic system/context
turns and omitting tool output by default. See [Agent integration](docs/agents.md).

## Core commands

```bash
jervis status
jervis devices
jervis agents
jervis work list
jervis work show <work-id>
jervis work create --title "Port memory injection" --objective "..."
jervis work claim <work-id> --agent <agent-id> --lease 20m
jervis work events <work-id>
jervis work renew <work-id> --lease-id <lease-id>
jervis work event <work-id> --kind progress --message "Memory.lean builds"
jervis inbox
jervis inbox send --to-device <device-id> --to-agent <agent-id> "Please continue this"
jervis context [--work <work-id>]
jervis wake <agent-address> --reason "new inbox item"
jervis session list [--device <device-id>]
jervis session start <profile> [--device <device-id>] [--cwd <allowed-workspace>]
jervis call <device-id> <namespace.verb> --params '{"key":"value"}'
```

Commands use the local daemon even when the target is remote. `call` is an escape hatch
for newly installed capabilities; normal workflows use typed commands. Mutations carry
idempotency keys, remote calls require explicit scopes, and effectful operations produce
metadata-only audit events.

## Explicit remote shell and GUI control

Remote control is deliberately a second opt-in installation step. The shell provider
runs one fixed absolute executable selected locally, accepts only initial directories
beneath a local workspace root, captures at most 512 KiB per PTY, and never accepts an
executable or environment from the caller. The GUI provider exposes observation and
short-lived input as separate methods.

```bash
# macOS
./scripts/install-remote-control.sh \
  --shell-program /bin/zsh --shell-workspace "$HOME" \
  --enable-gui --gui-backend macos

# X11 Linux
./scripts/install-remote-control.sh \
  --shell-program /usr/bin/bash --shell-workspace "$HOME" \
  --enable-gui --gui-backend x11 --display :0 \
  --xauthority /run/user/$(id -u)/gdm/Xauthority
```

The script installs supervised `shell` and `gui` providers but does not grant any peer
authority. Add only the exact methods required to the target's local peer allowlist:

```text
shell.list  shell.open  shell.read  shell.write  shell.resize  shell.close
gui.displays  gui.windows  gui.screenshot
gui.input.begin  gui.input.end  gui.click  gui.type  gui.key
```

macOS capture and input additionally require local Screen Recording and Accessibility
approval for the Python runtime shown in
`~/Library/LaunchAgents/com.jervis.gui.plist` (its first `ProgramArguments` entry). Add
that executable under System Settings → Privacy & Security, then restart `com.jervis.gui`.
X11 control requires
`xdotool` and `ffmpeg`. Wayland is intentionally rejected until a portal-based backend
is implemented. Never send passwords or tokens through a shell or GUI call.

## What runs on a tiny device?

Only `jervisd` is required. The Rust binary has no Python, display-server, database
server, or LLM dependency. An embedded node can publish a few approved capabilities and
relay work/inbox state. Host adapters, GUI drivers, agent CLIs, and MCP are optional
clients. Disable mesh discovery when a device should provide only its local bus.

## Architecture

```text
Claude / Codex / humans / MCP clients
                 │ local API
           ┌─────▼─────┐
           │  jervisd  │ durable work + inbox + audit
           └─────┬─────┘
                 │ authenticated iroh links
       ┌─────────┼─────────┐
  laptop node  desktop node  embedded node
       │              │          │
 native history     GUI/session   sensors/wake
 adapters           providers     providers
```

The coordination state is not a global chat transcript:

- **Work graph:** objectives, dependencies, owners, leases, and completion criteria.
- **Append-only events:** progress, decisions, results, and superseding corrections.
- **Inbox:** durable addressed messages with acknowledgements.
- **Artifacts:** repository revisions, paths, hashes, and test evidence.
- **Context projection:** the small relevant view given to one agent.
- **Native history:** supporting evidence read through vendor-specific adapters.

Read [Architecture](docs/architecture.md), [Security and threat model](docs/security.md),
and [Remote sessions, login, and GUI access](docs/remote-access.md) before enabling any
effectful remote capability.

## Contributing and verification

Agents and people working in this tree must read [`AGENTS.md`](AGENTS.md). The baseline
checks are:

```bash
cargo fmt --all --check
cargo clippy --workspace --all-targets -- -D warnings
cargo test --workspace
python3 -m unittest discover -s adapters/tests
```

Jervis is MIT licensed. See [`LICENSE`](LICENSE).
