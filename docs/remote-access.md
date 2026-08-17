# Remote sessions, login assistance, GUI control, and wake

Jervis aims to eliminate routine physical visits, but four different mechanisms are
needed. Treating them all as “remote shell” creates unnecessary privilege and still does
not solve firmware or power failures.

## 1. Starting and driving sessions

`session.start` accepts a profile name, not a command. Profiles are configured locally:

```toml
[commands.codex]
program = "/home/me/.local/bin/codex"
args = []
allowed_remote = true
accepts_input = true
default_cwd = "/home/me/work"
allowed_workspaces = ["/home/me/work"]

[commands.codex.environment]
HOME = "/home/me"
PATH = "/home/me/.local/bin:/usr/local/bin:/usr/bin:/bin"

[commands.diagnostics]
program = "/usr/bin/systemctl"
args = ["--user", "status"]
allowed_remote = true
accepts_input = false
```

The daemon launches without a shell, records an audit event, assigns a stable session
id, and captures bounded output. Profiles receive only their explicit `environment`
table; they do not inherit daemon secrets or its ambient environment. An adapter can
place interactive agents in tmux or a
PTY, but that is a provider detail. `session.send` addresses one exact session and never
falls back to “the newest process in this directory.”

`default_cwd` is used when the caller does not choose a directory. A caller-selected
`--cwd` is accepted only when its canonical path is inside one of the profile's absolute
`allowed_workspaces` roots; symlink traversal cannot escape an allowed root. Omitting
`allowed_workspaces` disables caller-selected working directories for that profile.

Remote start requires both the peer's `session.start` scope and
`allowed_remote = true` on that exact profile. Local editing of the configuration is the
only way to add or broaden a profile.

### Optional interactive PTY provider

`adapters/shell_provider.py` is the explicit escape hatch for an operator who accepts
full shell authority. It remains a separate process and is never started by the normal
installer. The local supervisor fixes the absolute program and workspace roots:

```text
shell.list
shell.open      {cwd?, rows?, columns?}
shell.read      {session_id, offset?, max_bytes?}
shell.write     {session_id, text}
shell.resize    {session_id, rows, columns}
shell.close     {session_id}
```

The caller cannot change executable, argv, environment, or roots. `cwd` is canonicalized
before the child starts, output offsets reveal ring-buffer truncation, and abandoned
sessions stop after a local idle timeout. A configured interactive shell can of course
access everything that local account can access; the initial workspace check is routing
policy, not a filesystem sandbox.

## 2. Waking agents and devices

A wake request is a durable notification with a reason, expiry, sender, and idempotency
key. Presence providers choose safe local delivery mechanisms:

- write a wake marker and notify a supervised adapter;
- send a harmless signal understood by that adapter;
- inject a notification into an exact tmux/PTY session;
- post a desktop/mobile notification for a human;
- restart an opted-in supervised agent profile.

The response distinguishes `queued`, `delivered`, and `agent_ready`. Delivery is not
reported as readiness. Repeated requests with one idempotency key produce one wake.

Waking a suspended or powered-off device is a separate `device.wake` capability. A
provider may send Wake-on-LAN on the target LAN or invoke a locally configured BMC/PDU
profile. It never accepts arbitrary MAC addresses, URLs, or credentials from the caller.

## 3. Login assistance without revealing credentials

The safe workflow is:

1. An agent uses `login.inspect` or a redacted screenshot to identify a logged-out state.
2. It calls `login.request_human`, producing a notification and short-lived request id.
3. An authorized **human client**, not an agent/MCP tool, confirms the target and opens
   an ephemeral encrypted input channel.
4. The human views the target and sends keystrokes directly. Credential bytes are
   memory-only, never serialized into work state or audit details, and cannot be replayed.
5. The channel closes on submit, timeout, display change, or focus loss. The agent sees
   only a nonsecret outcome such as `authenticated` or `needs_hardware_key`.

This supports helping a logged-out GUI session from another device without physically
visiting it. It deliberately does not allow an agent to request “the password” or read
what the human typed.

Some platforms provide a secure-attention or secure-desktop boundary that synthetic
input cannot cross. A provider must use supported OS APIs and report unsupported cases;
running the whole daemon as root is not an acceptable workaround.

## 4. GUI observation and control

GUI is an optional provider with backend-specific implementations:

```text
gui.displays
gui.windows          {display}
gui.screenshot       {display|window}
gui.input.begin      {display, purpose, ttl_seconds?}
gui.input.end        {input_session}
gui.click/type/key   {input_session, ...}
```

Capture and input require different scopes. Autonomous work should prefer an isolated
virtual display (Xvfb, a nested Wayland compositor, Windows virtual desktop) so an agent
cannot interfere with the user's live desktop. Human takeover should use a purpose-built
stream with short-lived authorization, not publish VNC unauthenticated on a network.

Backend realities:

- X11 supports capture/injection but has weak isolation between clients.
- Wayland intentionally restricts capture and input; use compositor/portal APIs.
- macOS requires Screen Recording and Accessibility grants made locally.
- Windows requires desktop/session-aware APIs; the secure desktop is separate.
- Headless `:0` may need a dummy display driver or virtual display device.

The current optional provider implements macOS and X11. Screenshots are resized and
bounded before entering an 8 MiB frame. Input authorization state lives only in provider
memory and expires after at most two minutes. macOS uses `screencapture` and Accessibility-mediated
System Events; X11 uses `ffmpeg` x11grab and `xdotool`. Window capture is available on
X11; macOS currently provides display capture and window discovery. Wayland returns
unsupported instead of bypassing compositor policy.

## What still requires out-of-band hardware

No daemon can operate before the OS and network are available or after they fail.
Firmware configuration, full-disk-unlock before networking, kernel panic, power removal,
and broken boot media need hardware such as a BMC/IPMI, serial console, managed PDU, or
KVM-over-IP. Jervis can wrap locally configured interfaces to that hardware, but cannot
manufacture the capability in software.
