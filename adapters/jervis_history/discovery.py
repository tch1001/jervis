"""Discover histories and produce bounded context projections across runtimes."""

from __future__ import annotations

from collections import deque
from datetime import datetime, timezone
from pathlib import Path

from . import claude, codex
from .common import bounded
from .model import Message, Session

_RUNTIMES = {claude.RUNTIME: claude, codex.RUNTIME: codex}


def _session(path: Path, runtime: str) -> Session | None:
    try:
        stat = path.stat()
    except OSError:
        return None
    module = _RUNTIMES[runtime]
    return Session(
        id=path.stem.removeprefix("rollout-"),
        runtime=runtime,
        cwd=module.cwd(path),
        path=str(path),
        updated_at=datetime.fromtimestamp(stat.st_mtime, timezone.utc).isoformat(),
        size_bytes=stat.st_size,
    )


def discover_sessions(runtime: str | None = None, limit: int = 100) -> list[Session]:
    """Return recent native sessions, newest first, across one or all runtimes."""

    if limit < 0:
        raise ValueError("limit must be non-negative")
    modules = [_RUNTIMES[runtime]] if runtime in _RUNTIMES else list(_RUNTIMES.values())
    if runtime is not None and runtime not in _RUNTIMES:
        raise ValueError(f"unsupported runtime: {runtime}")
    found: list[Session] = []
    for module in modules:
        for path in module.candidates():
            session = _session(path, module.RUNTIME)
            if session is not None:
                found.append(session)
    found.sort(key=lambda session: session.updated_at, reverse=True)
    return found[:limit]


def find_session(identifier: str, runtime: str | None = None) -> Session:
    """Resolve an exact id/path, rejecting ambiguous abbreviated identifiers."""

    direct = Path(identifier).expanduser()
    if direct.is_file():
        candidates = discover_sessions(runtime=runtime, limit=100_000)
        for session in candidates:
            if Path(session.path).resolve() == direct.resolve():
                return session
        raise ValueError("path is not beneath a known Claude or Codex history root")

    matches = [
        session
        for session in discover_sessions(runtime=runtime, limit=100_000)
        if session.id == identifier or session.id.startswith(identifier)
    ]
    if not matches:
        raise ValueError(f"session not found: {identifier}")
    if len(matches) > 1:
        raise ValueError(f"ambiguous session id: {identifier}")
    return matches[0]


def read_session(
    identifier: str,
    *,
    runtime: str | None = None,
    limit: int = 80,
    max_chars: int = 32_000,
    include_tools: bool = False,
    include_thinking: bool = False,
) -> tuple[Session, list[Message]]:
    """Read a bounded tail suitable for another agent's compact context.

    Results retain chronological order.  Limits apply after filtering, and the final
    character budget is spent from newest to oldest so callers receive current context.
    """

    if limit < 0 or max_chars < 0:
        raise ValueError("limits must be non-negative")
    session = find_session(identifier, runtime)
    module = _RUNTIMES[session.runtime]
    messages: deque[Message] = deque(maxlen=limit or 1)
    try:
        with Path(session.path).open("r", encoding="utf-8", errors="replace") as handle:
            for raw in handle:
                for message in module.parse_line(raw):
                    if message.kind == "thinking" and not include_thinking:
                        continue
                    if message.kind in ("tool_use", "tool_result") and not include_tools:
                        continue
                    if limit:
                        messages.append(message)
    except OSError as error:
        raise ValueError(f"cannot read session: {error}") from error

    selected: list[Message] = []
    remaining = max_chars
    for message in reversed(messages):
        if remaining <= 0:
            break
        text = bounded(message.text, remaining)
        selected.append(
            Message(
                message.role,
                message.kind,
                text,
                message.tool,
                message.timestamp,
                message.runtime,
                message.sidechain,
            )
        )
        remaining -= len(text)
    selected.reverse()
    return session, selected
