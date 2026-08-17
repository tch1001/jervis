"""Discover and normalize Claude Code JSONL session histories."""

from __future__ import annotations

import json
import os
from pathlib import Path

from .common import clean, describe_tool_input, flatten_text, is_injected
from .model import Message

RUNTIME = "claude"


def root() -> Path:
    """Return Claude Code's configured project-history directory."""

    config = Path(os.environ.get("CLAUDE_CONFIG_DIR", Path.home() / ".claude"))
    return config / "projects"


def candidates() -> list[Path]:
    """Return every local Claude JSONL session path."""

    base = root()
    if not base.is_dir():
        return []
    return [path for path in base.glob("*/*.jsonl") if path.is_file()]


def parse_line(raw: str) -> list[Message]:
    """Turn one Claude JSONL record into zero or more normalized messages."""

    try:
        record = json.loads(raw)
    except (TypeError, ValueError):
        return []
    if not isinstance(record, dict) or record.get("type") not in ("user", "assistant"):
        return []
    payload = record.get("message")
    if not isinstance(payload, dict):
        return []
    timestamp = record.get("timestamp") if isinstance(record.get("timestamp"), str) else None
    role = "assistant" if record["type"] == "assistant" else "user"
    sidechain = bool(record.get("isSidechain"))
    content = payload.get("content")

    def message(kind: str, text: str = "", tool: str | None = None) -> Message:
        return Message(role, kind, text, tool, timestamp, RUNTIME, sidechain)

    if isinstance(content, str):
        if role == "user" and is_injected(content):
            return []
        text = clean(content) if role == "user" else content
        return [message("text", text)] if text.strip() else []
    if not isinstance(content, list):
        return []

    messages: list[Message] = []
    for block in content:
        if not isinstance(block, dict):
            continue
        kind = block.get("type")
        if kind == "text":
            text = block.get("text")
            if isinstance(text, str) and text.strip() and not (role == "user" and is_injected(text)):
                messages.append(message("text", clean(text) if role == "user" else text))
        elif kind == "thinking":
            text = block.get("thinking") or block.get("text")
            if isinstance(text, str) and text.strip():
                messages.append(message("thinking", text))
        elif kind == "tool_use":
            tool = block.get("name") if isinstance(block.get("name"), str) else None
            messages.append(message("tool_use", describe_tool_input(block.get("input")), tool))
        elif kind == "tool_result":
            messages.append(message("tool_result", flatten_text(block.get("content"))))
    return messages


def cwd(path: Path) -> str | None:
    """Read the exact working directory embedded in an early transcript record."""

    try:
        with path.open("r", encoding="utf-8", errors="replace") as handle:
            for _ in range(50):
                raw = handle.readline()
                if not raw:
                    break
                try:
                    record = json.loads(raw)
                except ValueError:
                    continue
                value = record.get("cwd") if isinstance(record, dict) else None
                if isinstance(value, str) and value:
                    return value
    except OSError:
        return None
    return None
