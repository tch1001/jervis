#!/usr/bin/env python3
"""Publish an opt-in, fixed-program PTY shell as a narrowly scoped capability.

The remote caller can choose only a canonical working directory beneath locally
configured roots.  It cannot choose the executable, argv, environment, or workspace
roots.  Output is memory-only and bounded; Jervis audit records contain metadata only.
"""

from __future__ import annotations

import argparse
import fcntl
import os
import pty
import pwd
import select
import signal
import struct
import subprocess
import termios
import time
import uuid
from dataclasses import dataclass, field
from pathlib import Path

try:
    from .provider_bus import CallError, ProviderServer, socket_path
except ImportError:  # Direct execution keeps the provider dependency-free.
    from provider_bus import CallError, ProviderServer, socket_path

METHODS = (
    "shell.list",
    "shell.open",
    "shell.read",
    "shell.write",
    "shell.resize",
    "shell.close",
)
MUTATIONS = frozenset({"shell.open", "shell.write", "shell.resize", "shell.close"})
MAX_SESSIONS = 8
MAX_BUFFER_BYTES = 512 * 1024
MAX_READ_BYTES = 64 * 1024
MAX_WRITE_BYTES = 32 * 1024


@dataclass
class ShellSession:
    """One exact local PTY and its bounded, offset-addressed output."""

    identifier: str
    process: subprocess.Popen[bytes]
    descriptor: int
    cwd: Path
    started_at_ms: int
    last_activity: float
    buffer: bytearray = field(default_factory=bytearray)
    base_offset: int = 0

    @property
    def next_offset(self) -> int:
        return self.base_offset + len(self.buffer)


class ShellProvider:
    """Own fixed-program PTYs and expose bounded session operations."""

    def __init__(
        self,
        program: Path,
        arguments: list[str],
        workspaces: list[Path],
        *,
        idle_timeout_seconds: int = 3600,
    ) -> None:
        self.program = program.resolve(strict=True)
        if not self.program.is_file() or not os.access(self.program, os.X_OK):
            raise ValueError(f"shell program is not executable: {self.program}")
        self.arguments = tuple(arguments)
        if not workspaces:
            raise ValueError("at least one --workspace is required")
        self.workspaces = tuple(workspace.resolve(strict=True) for workspace in workspaces)
        if any(not workspace.is_dir() for workspace in self.workspaces):
            raise ValueError("every shell workspace must be a directory")
        if not 60 <= idle_timeout_seconds <= 24 * 60 * 60:
            raise ValueError("idle timeout must be between 60 and 86400 seconds")
        self.idle_timeout_seconds = idle_timeout_seconds
        self.sessions: dict[str, ShellSession] = {}

    def dispatch(self, method: str, params: object, idempotency_key: str | None) -> object:
        """Validate and execute one shell capability operation."""

        if not isinstance(params, dict):
            raise ValueError("params must be an object")
        if method in MUTATIONS and not idempotency_key:
            raise ValueError("mutating shell calls require an idempotency key")
        if method == "shell.list":
            return {"sessions": [self._view(session) for session in self.sessions.values()]}
        if method == "shell.open":
            return self._open(params)
        if method == "shell.read":
            return self._read(params)
        if method == "shell.write":
            return self._write(params)
        if method == "shell.resize":
            return self._resize(params)
        if method == "shell.close":
            return self._close(params)
        raise ValueError(f"unsupported method: {method}")

    def descriptors(self) -> tuple[int, ...]:
        """Return active PTYs so the bus loop drains output before children block."""

        return tuple(
            session.descriptor
            for session in self.sessions.values()
            if session.process.poll() is None
        )

    def drain_descriptor(self, descriptor: int) -> None:
        """Drain one ready PTY into its bounded memory buffer."""

        session = next(
            (item for item in self.sessions.values() if item.descriptor == descriptor), None
        )
        if session is None:
            return
        self._drain(session)

    def housekeeping(self) -> None:
        """Reap output and stop sessions abandoned past their configured idle limit."""

        now = time.monotonic()
        for session in self.sessions.values():
            self._drain(session)
            if (
                session.process.poll() is None
                and now - session.last_activity > self.idle_timeout_seconds
            ):
                self._terminate(session)

    def close_all(self) -> None:
        """Terminate every child when the supervised provider itself is stopped."""

        for session in self.sessions.values():
            self._terminate(session)
            try:
                os.close(session.descriptor)
            except OSError:
                pass

    def _open(self, params: dict) -> dict[str, object]:
        running = sum(session.process.poll() is None for session in self.sessions.values())
        if running >= MAX_SESSIONS:
            raise CallError("busy", f"at most {MAX_SESSIONS} shell sessions may run")
        raw_cwd = params.get("cwd")
        if raw_cwd is not None and (not isinstance(raw_cwd, str) or not raw_cwd.strip()):
            raise ValueError("cwd must be a non-empty string")
        cwd = self._allowed_cwd(Path(raw_cwd) if raw_cwd else self.workspaces[0])
        rows = _bounded_integer(params, "rows", default=30, minimum=2, maximum=300)
        columns = _bounded_integer(params, "columns", default=120, minimum=2, maximum=500)
        master, slave = pty.openpty()
        _set_size(master, rows, columns)
        os.set_blocking(master, False)

        def attach_controlling_terminal() -> None:
            os.setsid()
            fcntl.ioctl(slave, termios.TIOCSCTTY, 0)

        try:
            process = subprocess.Popen(
                [str(self.program), *self.arguments],
                cwd=cwd,
                env=self._environment(),
                stdin=slave,
                stdout=slave,
                stderr=slave,
                close_fds=True,
                preexec_fn=attach_controlling_terminal,
            )
        finally:
            os.close(slave)
        identifier = str(uuid.uuid4())
        session = ShellSession(
            identifier=identifier,
            process=process,
            descriptor=master,
            cwd=cwd,
            started_at_ms=int(time.time() * 1000),
            last_activity=time.monotonic(),
        )
        self.sessions[identifier] = session
        return self._view(session)

    def _read(self, params: dict) -> dict[str, object]:
        session = self._session(params)
        self._drain(session)
        maximum = _bounded_integer(
            params, "max_bytes", default=MAX_READ_BYTES, minimum=1, maximum=MAX_READ_BYTES
        )
        raw_offset = params.get("offset")
        if raw_offset is None:
            requested = max(session.base_offset, session.next_offset - maximum)
        elif isinstance(raw_offset, bool) or not isinstance(raw_offset, int) or raw_offset < 0:
            raise ValueError("offset must be a non-negative integer")
        else:
            requested = raw_offset
        if requested > session.next_offset:
            raise ValueError("offset is beyond the available output")
        start = max(requested, session.base_offset)
        relative = start - session.base_offset
        chunk = bytes(session.buffer[relative : relative + maximum])
        session.last_activity = time.monotonic()
        return {
            "session_id": session.identifier,
            "text": chunk.decode("utf-8", errors="replace"),
            "offset": start,
            "next_offset": start + len(chunk),
            "available_offset": session.base_offset,
            "end_offset": session.next_offset,
            "truncated": requested < session.base_offset,
            "running": session.process.poll() is None,
        }

    def _write(self, params: dict) -> dict[str, object]:
        session = self._session(params)
        if session.process.poll() is not None:
            raise CallError("gone", "shell session is no longer running")
        text = params.get("text")
        if not isinstance(text, str) or not text:
            raise ValueError("text must be a non-empty string")
        encoded = text.encode()
        if len(encoded) > MAX_WRITE_BYTES:
            raise ValueError(f"text exceeds {MAX_WRITE_BYTES} encoded bytes")
        view = memoryview(encoded)
        deadline = time.monotonic() + 5
        while view:
            if time.monotonic() >= deadline:
                raise CallError("timeout", "shell input did not drain within five seconds")
            _, writable, _ = select.select([], [session.descriptor], [], 0.25)
            if not writable:
                self._drain(session)
                continue
            try:
                written = os.write(session.descriptor, view)
            except BlockingIOError:
                continue
            view = view[written:]
        session.last_activity = time.monotonic()
        return {"written": len(encoded), "session_id": session.identifier}

    def _resize(self, params: dict) -> dict[str, object]:
        session = self._session(params)
        rows = _bounded_integer(params, "rows", default=30, minimum=2, maximum=300)
        columns = _bounded_integer(params, "columns", default=120, minimum=2, maximum=500)
        _set_size(session.descriptor, rows, columns)
        session.last_activity = time.monotonic()
        return {"resized": True, "session_id": session.identifier, "rows": rows, "columns": columns}

    def _close(self, params: dict) -> dict[str, object]:
        session = self._session(params)
        stopped = session.process.poll() is None
        self._terminate(session)
        self._drain(session)
        return {"closed": True, "stopped": stopped, "session_id": session.identifier}

    def _session(self, params: dict) -> ShellSession:
        identifier = params.get("session_id")
        if not isinstance(identifier, str) or not identifier:
            raise ValueError("session_id must be a non-empty string")
        try:
            return self.sessions[identifier]
        except KeyError as error:
            raise CallError("not_found", f"unknown shell session `{identifier}`") from error

    def _allowed_cwd(self, cwd: Path) -> Path:
        resolved = cwd.expanduser().resolve(strict=True)
        if not resolved.is_dir():
            raise ValueError(f"working directory is not a directory: {resolved}")
        if not any(resolved == root or resolved.is_relative_to(root) for root in self.workspaces):
            raise ValueError(f"working directory is outside configured shell workspaces: {resolved}")
        return resolved

    def _environment(self) -> dict[str, str]:
        account = pwd.getpwuid(os.getuid())
        home = str(Path.home())
        return {
            "HOME": home,
            "USER": account.pw_name,
            "LOGNAME": account.pw_name,
            "PATH": os.environ.get("PATH", "/usr/local/bin:/usr/bin:/bin"),
            "SHELL": str(self.program),
            "TERM": "xterm-256color",
            "LANG": os.environ.get("LANG", "C.UTF-8"),
        }

    def _view(self, session: ShellSession) -> dict[str, object]:
        self._drain(session)
        return {
            "session_id": session.identifier,
            "cwd": str(session.cwd),
            "pid": session.process.pid,
            "running": session.process.poll() is None,
            "started_at_ms": session.started_at_ms,
            "available_offset": session.base_offset,
            "end_offset": session.next_offset,
        }

    @staticmethod
    def _drain(session: ShellSession) -> None:
        while True:
            try:
                chunk = os.read(session.descriptor, 65536)
            except BlockingIOError:
                break
            except OSError:
                break
            if not chunk:
                break
            session.buffer.extend(chunk)
            overflow = len(session.buffer) - MAX_BUFFER_BYTES
            if overflow > 0:
                del session.buffer[:overflow]
                session.base_offset += overflow

    @staticmethod
    def _terminate(session: ShellSession) -> None:
        if session.process.poll() is not None:
            return
        try:
            os.killpg(session.process.pid, signal.SIGTERM)
            session.process.wait(timeout=1)
        except (ProcessLookupError, subprocess.TimeoutExpired):
            if session.process.poll() is None:
                try:
                    os.killpg(session.process.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                try:
                    session.process.wait(timeout=1)
                except subprocess.TimeoutExpired:
                    pass
        if session.process.poll() is None:
            try:
                session.process.kill()
            except ProcessLookupError:
                pass
        try:
            session.process.wait(timeout=1)
        except subprocess.TimeoutExpired:
            pass


def _set_size(descriptor: int, rows: int, columns: int) -> None:
    fcntl.ioctl(descriptor, termios.TIOCSWINSZ, struct.pack("HHHH", rows, columns, 0, 0))


def _bounded_integer(
    params: dict, key: str, *, default: int, minimum: int, maximum: int
) -> int:
    value = params.get(key, default)
    if isinstance(value, bool) or not isinstance(value, int) or not minimum <= value <= maximum:
        raise ValueError(f"{key} must be an integer from {minimum} through {maximum}")
    return value


def parser() -> argparse.ArgumentParser:
    """Build the explicit local shell policy arguments."""

    result = argparse.ArgumentParser(description=__doc__)
    result.add_argument("--socket", type=Path, default=socket_path())
    result.add_argument("--program", type=Path, required=True)
    result.add_argument("--arg", action="append", default=[], dest="arguments")
    result.add_argument("--workspace", action="append", required=True, type=Path)
    result.add_argument("--idle-timeout", type=int, default=3600)
    result.add_argument("--once", action="store_true", help="exit instead of reconnecting")
    return result


def main(argv: list[str] | None = None) -> int:
    """Run the shell provider until interrupted by its local supervisor."""

    args = parser().parse_args(argv)
    provider = ShellProvider(
        args.program,
        args.arguments,
        args.workspace,
        idle_timeout_seconds=args.idle_timeout,
    )
    server = ProviderServer(
        name="jervis-shell",
        capability="shell",
        methods=METHODS,
        dispatch=provider.dispatch,
        extra_readers=provider.descriptors,
        readable=provider.drain_descriptor,
        idle=provider.housekeeping,
    )
    try:
        return server.serve(args.socket, reconnect=not args.once)
    except KeyboardInterrupt:
        return 130
    finally:
        provider.close_all()


if __name__ == "__main__":
    raise SystemExit(main())
