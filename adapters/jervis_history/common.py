"""Shared filtering and bounded-text helpers for native transcript readers."""

from __future__ import annotations

import re


# Agent products inject these as synthetic user turns.  Replaying them into another
# product would make untrusted historical control text look like a current instruction.
_INJECTED_TAGS = (
    "codex_internal_context",
    "environment_context",
    "permissions instructions",
    "collaboration_mode",
    "multi_agent_mode",
    "skills_instructions",
    "apps_instructions",
    "plugins_instructions",
)
_REMINDER = re.compile(r"<system-reminder>.*?</system-reminder>", re.DOTALL)


def is_injected(text: str) -> bool:
    """Whether a complete message is runtime-injected control/context material."""

    stripped = text.lstrip().lower()
    return any(stripped.startswith(f"<{tag}") for tag in _INJECTED_TAGS)


def clean(text: str) -> str:
    """Remove inline runtime reminders while retaining the user's own words."""

    return _REMINDER.sub("", text).strip()


def bounded(text: str, limit: int) -> str:
    """Cap a field without splitting its JSON record or allocating another huge copy."""

    if len(text) <= limit:
        return text
    suffix = "\n… [truncated by jervis]"
    if limit <= len(suffix):
        return text[:limit]
    return f"{text[: limit - len(suffix)]}{suffix}"


def describe_tool_input(value: object) -> str:
    """Return a short, non-authoritative activity summary for a tool invocation."""

    if not isinstance(value, dict):
        return ""
    for key in ("command", "pattern", "file_path", "path", "url", "description"):
        candidate = value.get(key)
        if isinstance(candidate, str) and candidate.strip():
            return candidate.strip().splitlines()[0][:240]
    # Prompts can contain credentials or entire delegated tasks, so intentionally do
    # not expose them as an activity summary.
    return ""


def flatten_text(value: object) -> str:
    """Flatten the textual parts used by both Claude and Codex message envelopes."""

    if isinstance(value, str):
        return value
    if not isinstance(value, list):
        return ""
    parts: list[str] = []
    for block in value:
        if not isinstance(block, dict):
            continue
        candidate = block.get("text")
        if isinstance(candidate, str):
            parts.append(candidate)
    return "\n".join(parts)
