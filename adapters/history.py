#!/usr/bin/env python3
"""CLI for discovering and reading normalized Claude Code and Codex histories."""

from __future__ import annotations

import argparse
import json
import sys

try:
    from .jervis_history import discover_sessions, read_session
except ImportError:  # Direct execution keeps the script dependency-free.
    from jervis_history import discover_sessions, read_session


def parser() -> argparse.ArgumentParser:
    """Build the dependency-free adapter command parser."""

    root = argparse.ArgumentParser(description=__doc__)
    commands = root.add_subparsers(dest="command", required=True)
    listing = commands.add_parser("list", help="list recent native sessions")
    listing.add_argument("--runtime", choices=("claude", "codex"))
    listing.add_argument("--limit", type=int, default=100)
    reading = commands.add_parser("read", help="read a bounded normalized session tail")
    reading.add_argument("session")
    reading.add_argument("--runtime", choices=("claude", "codex"))
    reading.add_argument("--limit", type=int, default=80)
    reading.add_argument("--max-chars", type=int, default=32_000)
    reading.add_argument("--include-tools", action="store_true")
    reading.add_argument("--include-thinking", action="store_true")
    return root


def main(argv: list[str] | None = None) -> int:
    """Print one machine-readable JSON document and a useful process status."""

    args = parser().parse_args(argv)
    try:
        if args.command == "list":
            result: object = {
                "schema": "jervis.history.sessions/v1",
                "sessions": [
                    session.as_dict()
                    for session in discover_sessions(runtime=args.runtime, limit=args.limit)
                ],
            }
        else:
            session, messages = read_session(
                args.session,
                runtime=args.runtime,
                limit=args.limit,
                max_chars=args.max_chars,
                include_tools=args.include_tools,
                include_thinking=args.include_thinking,
            )
            result = {
                "schema": "jervis.history.messages/v1",
                "session": session.as_dict(),
                "messages": [message.as_dict() for message in messages],
            }
        json.dump(result, sys.stdout, ensure_ascii=False)
        sys.stdout.write("\n")
        return 0
    except (OSError, ValueError) as error:
        print(f"jervis-history: {error}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
