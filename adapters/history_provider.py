#!/usr/bin/env python3
"""Publish bounded Claude/Codex history reads on the local Jervis capability bus.

The daemon performs peer authentication and method-scope checks.  This provider accepts
only session identifiers discovered beneath native history roots; it never accepts an
arbitrary path and never exposes credentials or trust-management operations.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import select
import socket
import sys
import time
from pathlib import Path
from typing import BinaryIO

try:
    from .jervis_history import discover_sessions, read_session
except ImportError:  # Direct execution keeps the provider dependency-free.
    from jervis_history import discover_sessions, read_session

VERSION = 1
MAX_LINE = 8 * 1024 * 1024
METHODS = ("history.list", "history.read")
DISCOVERY_INTERVAL_SECONDS = 30
RECENT_SESSION_SECONDS = 5 * 60


class ProtocolError(RuntimeError):
    """The local daemon sent an invalid or incompatible bus frame."""


def socket_path() -> Path:
    """Return the local bus path using the same overrides as the Rust clients."""

    configured = os.environ.get("JERVIS_SOCKET")
    if configured:
        return Path(configured)
    home = Path(os.environ.get("JERVIS_HOME", Path.home() / ".jervis"))
    return home / "run" / "jervisd.sock"


def dispatch(method: str, params: object) -> object:
    """Handle one bounded provider call without touching coordination state."""

    if not isinstance(params, dict):
        raise ValueError("params must be an object")
    if method == "history.list":
        runtime = _optional_string(params, "runtime")
        limit = _bounded_integer(params, "limit", default=100, maximum=500)
        return {
            "schema": "jervis.history.sessions/v1",
            "sessions": [
                session.as_dict()
                for session in discover_sessions(runtime=runtime, limit=limit)
            ],
        }
    if method == "history.read":
        identifier = _required_string(params, "session_id")
        runtime = _optional_string(params, "runtime")
        limit = _bounded_integer(params, "limit", default=80, maximum=500)
        max_chars = _bounded_integer(params, "max_chars", default=32_000, maximum=256_000)
        include_tools = bool(params.get("include_tools", False))
        # Thinking is deliberately not exposed remotely. It is available only through
        # the local history.py diagnostic command.
        session, messages = read_session(
            identifier,
            runtime=runtime,
            limit=limit,
            max_chars=max_chars,
            include_tools=include_tools,
            include_thinking=False,
        )
        return {
            "schema": "jervis.history.messages/v1",
            "session": session.as_dict(),
            "messages": [message.as_dict() for message in messages],
        }
    raise ValueError(f"unsupported method: {method}")


def serve(path: Path, *, reconnect: bool = True) -> int:
    """Register with jervisd, reconnecting after daemon upgrades by default."""

    delay = 0.25
    while True:
        try:
            _serve_connection(path)
            if not reconnect:
                return 0
        except (ConnectionError, OSError, ProtocolError) as error:
            if not reconnect:
                print(f"jervis-history-provider: {error}", file=sys.stderr)
                return 1
        time.sleep(delay)
        delay = min(delay * 2, 10.0)


def _serve_connection(path: Path) -> None:
    connection = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    try:
        connection.connect(str(path))
        # Keep reads unbuffered because readiness is multiplexed with periodic presence
        # announcements. A buffered file could hold a second frame while select() sees
        # no bytes left in the kernel socket.
        reader = connection.makefile("rb", buffering=0)
        writer = connection.makefile("wb", buffering=0)
        welcome = _read(reader)
        if welcome.get("t") != "welcome":
            raise ProtocolError("expected welcome from jervisd")
        _write(writer, {"v": VERSION, "t": "hello", "name": "jervis-history"})
        _write(
            writer,
            {
                "v": VERSION,
                "t": "register",
                "capability": "history",
                "methods": list(METHODS),
                "exclusive": True,
            },
        )
        registered = _read(reader)
        if registered.get("t") == "rejected":
            raise ProtocolError(f"registration rejected: {registered.get('reason', 'unknown')}")
        if registered.get("t") != "registered":
            raise ProtocolError("expected registration acknowledgement")

        next_call_id = 1
        next_discovery = 0.0
        registered_agents: dict[str, str] = {}
        while True:
            now = time.monotonic()
            if now >= next_discovery:
                next_call_id = _announce_recent(writer, next_call_id, registered_agents)
                next_discovery = now + DISCOVERY_INTERVAL_SECONDS
            readable, _, _ = select.select(
                [connection], [], [], max(0.0, next_discovery - time.monotonic())
            )
            if not readable:
                continue
            frame = _read(reader)
            if frame.get("t") != "call":
                continue
            call_id = frame.get("id")
            if not isinstance(call_id, int):
                raise ProtocolError("call id is not an integer")
            try:
                value = dispatch(str(frame.get("method", "")), frame.get("params", {}))
                response = {"v": VERSION, "t": "result", "id": call_id, "ok": value}
            except (OSError, ValueError) as error:
                response = {
                    "v": VERSION,
                    "t": "result",
                    "id": call_id,
                    "error": {
                        "code": "bad_request",
                        "message": str(error),
                        "retryable": False,
                    },
                }
            _write(writer, response)
    finally:
        connection.close()


def _announce_recent(
    writer: BinaryIO, next_call_id: int, registered_agents: dict[str, str]
) -> int:
    """Refresh presence for sessions whose native history is still changing."""

    cutoff = time.time() - RECENT_SESSION_SECONDS
    for session in discover_sessions(limit=100):
        try:
            modified = Path(session.path).stat().st_mtime
        except OSError:
            continue
        if modified < cutoff:
            continue
        runtime = "claude_code" if session.runtime == "claude" else session.runtime
        agent = {
            "id": f"{session.runtime}:{session.id}",
            "device_id": "",
            "name": f"{session.runtime}/{session.id[-12:]}",
            "runtime": runtime,
            "status": "detected",
            "capabilities": list(METHODS),
            "labels": {
                "history_session_id": session.id,
                "workspace": session.cwd or "",
            },
            # The daemon stamps first discovery. Transcript mtime is liveness, not
            # material agent metadata; including it here would re-journal every scan.
            "discovered_at_ms": 0,
            "last_seen_ms": 0,
        }
        fingerprint = hashlib.sha256(
            json.dumps(agent, sort_keys=True, separators=(",", ":")).encode()
        ).hexdigest()
        if registered_agents.get(agent["id"]) != fingerprint:
            _write(
                writer,
                {
                    "v": VERSION,
                    "t": "call",
                    "id": next_call_id,
                    "target": "local",
                    "method": "agent.register",
                    "params": {"agent": agent},
                    "idempotency_key": f"history-discovery-v1:{agent['id']}:{fingerprint}",
                },
            )
            registered_agents[agent["id"]] = fingerprint
            next_call_id += 1
        _write(
            writer,
            {
                "v": VERSION,
                "t": "call",
                "id": next_call_id,
                "target": "local",
                "method": "agent.heartbeat",
                "params": {"agent_id": agent["id"]},
            },
        )
        next_call_id += 1
    return next_call_id


def _read(reader: BinaryIO) -> dict[str, object]:
    line = reader.readline(MAX_LINE + 1)
    if not line:
        raise ConnectionError("jervisd closed the provider connection")
    if len(line) > MAX_LINE or not line.endswith(b"\n"):
        raise ProtocolError("bus frame exceeds the line limit")
    try:
        frame = json.loads(line)
    except ValueError as error:
        raise ProtocolError(f"invalid JSON frame: {error}") from error
    if not isinstance(frame, dict):
        raise ProtocolError("bus frame is not an object")
    if frame.get("v") != VERSION:
        raise ProtocolError(f"unsupported protocol version: {frame.get('v')}")
    return frame


def _write(writer: BinaryIO, frame: object) -> None:
    line = json.dumps(frame, separators=(",", ":"), ensure_ascii=False).encode() + b"\n"
    if len(line) > MAX_LINE:
        raise ProtocolError("provider result exceeds the line limit")
    writer.write(line)
    writer.flush()


def _required_string(params: dict, key: str) -> str:
    value = params.get(key)
    if not isinstance(value, str) or not value.strip():
        raise ValueError(f"{key} must be a non-empty string")
    return value


def _optional_string(params: dict, key: str) -> str | None:
    value = params.get(key)
    if value is None:
        return None
    if not isinstance(value, str) or not value.strip():
        raise ValueError(f"{key} must be a non-empty string")
    return value


def _bounded_integer(params: dict, key: str, *, default: int, maximum: int) -> int:
    value = params.get(key, default)
    if isinstance(value, bool) or not isinstance(value, int) or not 0 <= value <= maximum:
        raise ValueError(f"{key} must be an integer from 0 through {maximum}")
    return value


def parser() -> argparse.ArgumentParser:
    """Build provider process arguments."""

    result = argparse.ArgumentParser(description=__doc__)
    result.add_argument("--socket", type=Path, default=socket_path())
    result.add_argument("--once", action="store_true", help="exit instead of reconnecting")
    return result


def main(argv: list[str] | None = None) -> int:
    """Run the provider until interrupted."""

    args = parser().parse_args(argv)
    # A nonsecret instance id makes duplicate-provider logs distinguishable while the
    # daemon's exclusive registration ensures only one serves a method at a time.
    try:
        return serve(args.socket, reconnect=not args.once)
    except KeyboardInterrupt:
        return 130


if __name__ == "__main__":
    raise SystemExit(main())
