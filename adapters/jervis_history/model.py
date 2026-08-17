"""Runtime-neutral records returned by the history adapters."""

from __future__ import annotations

from dataclasses import asdict, dataclass


@dataclass(frozen=True)
class Message:
    """One useful piece of a native transcript.

    ``kind`` is one of ``text``, ``thinking``, ``tool_use``, or ``tool_result``.
    Tool results are parsed but omitted by default when reading a session because they
    are often enormous and more likely than conversational text to contain credentials.
    """

    role: str
    kind: str
    text: str = ""
    tool: str | None = None
    timestamp: str | None = None
    runtime: str = ""
    sidechain: bool = False

    def as_dict(self) -> dict[str, object]:
        """Return the stable JSON representation used by CLI and MCP clients."""

        return asdict(self)


@dataclass(frozen=True)
class Session:
    """A discovered native agent transcript."""

    id: str
    runtime: str
    cwd: str | None
    path: str
    updated_at: str
    size_bytes: int

    def as_dict(self) -> dict[str, object]:
        """Return the stable JSON representation used by CLI and MCP clients."""

        return asdict(self)
