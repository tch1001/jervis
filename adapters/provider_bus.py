#!/usr/bin/env python3
"""Serve one optional local capability without weakening the Jervis daemon boundary.

Providers connect only to the owner-only Unix socket.  The daemon remains responsible
for peer authentication, exact method scopes, idempotency, audit metadata, timeouts,
and abandoning a provider that stops answering.
"""

from __future__ import annotations

import json
import os
import select
import socket
import sys
import time
from collections.abc import Callable, Iterable
from pathlib import Path
from typing import BinaryIO

VERSION = 1
MAX_LINE = 8 * 1024 * 1024


class ProtocolError(RuntimeError):
    """The local daemon sent an invalid or incompatible bus frame."""


class CallError(RuntimeError):
    """A provider rejected a call with a stable RPC error code."""

    def __init__(self, code: str, message: str, *, retryable: bool = False) -> None:
        super().__init__(message)
        self.code = code
        self.retryable = retryable


def socket_path() -> Path:
    """Return the local bus path using the same overrides as the Rust clients."""

    configured = os.environ.get("JERVIS_SOCKET")
    if configured:
        return Path(configured)
    home = Path(os.environ.get("JERVIS_HOME", Path.home() / ".jervis"))
    return home / "run" / "jervisd.sock"


class ProviderServer:
    """Reconnect and dispatch bounded calls for one exclusive capability."""

    def __init__(
        self,
        *,
        name: str,
        capability: str,
        methods: Iterable[str],
        dispatch: Callable[[str, object, str | None], object],
        extra_readers: Callable[[], Iterable[int]] | None = None,
        readable: Callable[[int], None] | None = None,
        idle: Callable[[], None] | None = None,
    ) -> None:
        self.name = name
        self.capability = capability
        self.methods = tuple(methods)
        self.dispatch = dispatch
        self.extra_readers = extra_readers or (lambda: ())
        self.readable = readable or (lambda _fd: None)
        self.idle = idle or (lambda: None)

    def serve(self, path: Path, *, reconnect: bool = True) -> int:
        """Register with jervisd, reconnecting after daemon upgrades by default."""

        delay = 0.25
        while True:
            try:
                self._serve_connection(path)
                if not reconnect:
                    return 0
            except (ConnectionError, OSError, ProtocolError) as error:
                if not reconnect:
                    print(f"{self.name}: {error}", file=sys.stderr)
                    return 1
            time.sleep(delay)
            delay = min(delay * 2, 10.0)

    def _serve_connection(self, path: Path) -> None:
        connection = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        try:
            connection.connect(str(path))
            reader = connection.makefile("rb", buffering=0)
            writer = connection.makefile("wb", buffering=0)
            welcome = read_frame(reader)
            if welcome.get("t") != "welcome":
                raise ProtocolError("expected welcome from jervisd")
            write_frame(writer, {"v": VERSION, "t": "hello", "name": self.name})
            write_frame(
                writer,
                {
                    "v": VERSION,
                    "t": "register",
                    "capability": self.capability,
                    "methods": list(self.methods),
                    "exclusive": True,
                },
            )
            registered = read_frame(reader)
            if registered.get("t") == "rejected":
                raise ProtocolError(
                    f"registration rejected: {registered.get('reason', 'unknown')}"
                )
            if registered.get("t") != "registered":
                raise ProtocolError("expected registration acknowledgement")

            while True:
                extras = tuple(self.extra_readers())
                ready, _, _ = select.select([connection, *extras], [], [], 1.0)
                for descriptor in extras:
                    if descriptor in ready:
                        self.readable(descriptor)
                self.idle()
                if connection not in ready:
                    continue
                frame = read_frame(reader)
                if frame.get("t") != "call":
                    continue
                self._answer(writer, frame)
        finally:
            connection.close()

    def _answer(self, writer: BinaryIO, frame: dict[str, object]) -> None:
        call_id = frame.get("id")
        if not isinstance(call_id, int):
            raise ProtocolError("call id is not an integer")
        try:
            value = self.dispatch(
                str(frame.get("method", "")),
                frame.get("params", {}),
                frame.get("idempotency_key")
                if isinstance(frame.get("idempotency_key"), str)
                else None,
            )
            response = {"v": VERSION, "t": "result", "id": call_id, "ok": value}
        except CallError as error:
            response = {
                "v": VERSION,
                "t": "result",
                "id": call_id,
                "error": {
                    "code": error.code,
                    "message": str(error),
                    "retryable": error.retryable,
                },
            }
        except (OSError, ValueError) as error:
            response = {
                "v": VERSION,
                "t": "result",
                "id": call_id,
                "error": {
                    "code": "bad_request" if isinstance(error, ValueError) else "operation_failed",
                    "message": str(error),
                    "retryable": False,
                },
            }
        except Exception as error:  # Keep a bad backend call from taking the provider down.
            print(f"{self.name}: unexpected provider error: {error}", file=sys.stderr)
            response = {
                "v": VERSION,
                "t": "result",
                "id": call_id,
                "error": {
                    "code": "operation_failed",
                    "message": "capability backend failed",
                    "retryable": False,
                },
            }
        write_frame(writer, response)


def read_frame(reader: BinaryIO) -> dict[str, object]:
    """Read one versioned and size-bounded NDJSON frame."""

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


def write_frame(writer: BinaryIO, frame: object) -> None:
    """Write one versioned NDJSON frame without permitting an oversized result."""

    line = json.dumps(frame, separators=(",", ":"), ensure_ascii=False).encode() + b"\n"
    if len(line) > MAX_LINE:
        raise ProtocolError("provider result exceeds the line limit")
    writer.write(line)
    writer.flush()
