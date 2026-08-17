"""Discover and normalize OpenAI Codex JSONL rollout histories."""

from __future__ import annotations

import json
import os
from pathlib import Path

from .common import clean, describe_tool_input, flatten_text, is_injected
from .model import Message

RUNTIME = "codex"


def root() -> Path:
    """Return Codex's configured rollout directory."""

    return Path(os.environ.get("CODEX_HOME", Path.home() / ".codex")) / "sessions"


def candidates() -> list[Path]:
    """Return every local Codex rollout path."""

    base = root()
    if not base.is_dir():
        return []
    return [path for path in base.glob("*/*/*/rollout-*.jsonl") if path.is_file()]


def parse_line(raw: str) -> list[Message]:
    """Turn one Codex JSONL record into zero or more normalized messages."""

    try:
        record = json.loads(raw)
    except (TypeError, ValueError):
        return []
    if not isinstance(record, dict):
        return []
    timestamp = record.get("timestamp") if isinstance(record.get("timestamp"), str) else None
    payload = record.get("payload")
    if not isinstance(payload, dict):
        return []

    if record.get("type") == "response_item" and payload.get("type") == "message":
        role = payload.get("role")
        if role not in ("user", "assistant"):
            return []
        text = flatten_text(payload.get("content"))
        if role == "user":
            if is_injected(text):
                return []
            text = clean(text)
        if not text.strip():
            return []
        return [Message(role, "text", text, timestamp=timestamp, runtime=RUNTIME)]

    # Codex function calls are separate response items rather than blocks in a message.
    if record.get("type") == "response_item" and payload.get("type") in (
        "function_call",
        "custom_tool_call",
    ):
        name = payload.get("name") if isinstance(payload.get("name"), str) else None
        arguments = payload.get("arguments") or payload.get("input")
        if isinstance(arguments, str):
            try:
                arguments = json.loads(arguments)
            except ValueError:
                arguments = {}
        return [
            Message(
                "assistant",
                "tool_use",
                describe_tool_input(arguments),
                tool=name,
                timestamp=timestamp,
                runtime=RUNTIME,
            )
        ]
    return []


def cwd(path: Path) -> str | None:
    """Read the workspace directory from an early rollout record."""

    try:
        with path.open("r", encoding="utf-8", errors="replace") as handle:
            for _ in range(80):
                raw = handle.readline()
                if not raw:
                    break
                try:
                    record = json.loads(raw)
                except ValueError:
                    continue
                payload = record.get("payload") if isinstance(record, dict) else None
                if not isinstance(payload, dict):
                    continue
                value = payload.get("cwd")
                if isinstance(value, str) and value:
                    return value
                roots = payload.get("workspace_roots")
                if isinstance(roots, list) and roots and isinstance(roots[0], str):
                    return roots[0]
    except OSError:
        return None
    return None
