"""History adapters retain user-visible turns and reject injected control records."""

from __future__ import annotations

import json
import os
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from adapters.jervis_history import claude, codex
from adapters.jervis_history.discovery import discover_sessions, read_session
from adapters.history_provider import ProtocolError, _announce_recent, _read, dispatch


class ParserTests(unittest.TestCase):
    def test_claude_splits_blocks_and_marks_sidechains(self) -> None:
        record = {
            "type": "assistant",
            "timestamp": "2026-01-02T03:04:05Z",
            "isSidechain": True,
            "message": {
                "content": [
                    {"type": "text", "text": "done"},
                    {"type": "tool_use", "name": "Bash", "input": {"command": "cargo test"}},
                ]
            },
        }
        messages = claude.parse_line(json.dumps(record))
        self.assertEqual([message.kind for message in messages], ["text", "tool_use"])
        self.assertEqual(messages[1].text, "cargo test")
        self.assertTrue(all(message.sidechain for message in messages))

    def test_injected_context_is_not_replayed(self) -> None:
        claude_record = {
            "type": "user",
            "message": {"content": "<environment_context>secret instructions</environment_context>"},
        }
        codex_record = {
            "type": "response_item",
            "payload": {
                "type": "message",
                "role": "user",
                "content": [{"type": "input_text", "text": "<codex_internal_context>x"}],
            },
        }
        self.assertEqual(claude.parse_line(json.dumps(claude_record)), [])
        self.assertEqual(codex.parse_line(json.dumps(codex_record)), [])

    def test_codex_reads_messages_and_tool_calls(self) -> None:
        message_record = {
            "timestamp": "now",
            "type": "response_item",
            "payload": {
                "type": "message",
                "role": "assistant",
                "content": [{"type": "output_text", "text": "answer"}],
            },
        }
        call_record = {
            "timestamp": "later",
            "type": "response_item",
            "payload": {
                "type": "function_call",
                "name": "exec_command",
                "arguments": json.dumps({"command": "cargo test"}),
            },
        }
        self.assertEqual(codex.parse_line(json.dumps(message_record))[0].text, "answer")
        call = codex.parse_line(json.dumps(call_record))[0]
        self.assertEqual((call.kind, call.tool, call.text), ("tool_use", "exec_command", "cargo test"))


class DiscoveryTests(unittest.TestCase):
    def test_discovery_and_bounded_read_across_runtimes(self) -> None:
        with tempfile.TemporaryDirectory() as temporary:
            home = Path(temporary)
            claude_path = home / "claude" / "projects" / "-work" / "claude-id.jsonl"
            codex_path = home / "codex" / "sessions" / "2026" / "01" / "02" / "rollout-codex-id.jsonl"
            claude_path.parent.mkdir(parents=True)
            codex_path.parent.mkdir(parents=True)
            claude_path.write_text(
                json.dumps({"type": "user", "cwd": "/work", "message": {"content": "hello"}})
                + "\n"
                + json.dumps({"type": "assistant", "message": {"content": "a very long answer"}})
                + "\n",
                encoding="utf-8",
            )
            codex_path.write_text(
                json.dumps(
                    {
                        "type": "session_meta",
                        "payload": {"cwd": "/other"},
                    }
                )
                + "\n"
                + json.dumps(
                    {
                        "type": "response_item",
                        "payload": {
                            "type": "message",
                            "role": "assistant",
                            "content": [{"text": "codex says hi"}],
                        },
                    }
                )
                + "\n",
                encoding="utf-8",
            )
            with patch.dict(
                os.environ,
                {"CLAUDE_CONFIG_DIR": str(home / "claude"), "CODEX_HOME": str(home / "codex")},
                clear=False,
            ):
                sessions = discover_sessions()
                self.assertEqual({session.runtime for session in sessions}, {"claude", "codex"})
                claude_session = next(s for s in sessions if s.runtime == "claude")
                metadata, messages = read_session(claude_session.id, max_chars=8)
                self.assertEqual(metadata.cwd, "/work")
                self.assertEqual(len(messages), 1)
                self.assertTrue(messages[0].text.startswith("a very l"))

    def test_unknown_runtime_is_rejected(self) -> None:
        with self.assertRaisesRegex(ValueError, "unsupported runtime"):
            discover_sessions(runtime="other")


class ProviderTests(unittest.TestCase):
    def test_provider_rejects_arbitrary_paths_and_unbounded_reads(self) -> None:
        with self.assertRaisesRegex(ValueError, "session_id"):
            dispatch("history.read", {"path": "/etc/shadow"})
        with self.assertRaisesRegex(ValueError, "max_chars"):
            dispatch("history.read", {"session_id": "x", "max_chars": 10_000_000})

    def test_provider_requires_versioned_bounded_lines(self) -> None:
        import io

        with self.assertRaisesRegex(ProtocolError, "protocol version"):
            _read(io.BytesIO(b'{"v":99,"t":"welcome"}\n'))
        with self.assertRaisesRegex(ProtocolError, "line limit"):
            _read(io.BytesIO(b"x" * (8 * 1024 * 1024 + 1)))

    def test_recent_native_sessions_are_announced_without_transcript_text(self) -> None:
        import io

        with tempfile.TemporaryDirectory() as temporary:
            home = Path(temporary)
            path = home / "codex" / "sessions" / "2026" / "01" / "02" / "rollout-live.jsonl"
            path.parent.mkdir(parents=True)
            path.write_text(
                json.dumps({"type": "session_meta", "payload": {"cwd": "/work"}}) + "\n",
                encoding="utf-8",
            )
            with patch.dict(
                os.environ,
                {
                    "CODEX_HOME": str(home / "codex"),
                    "CLAUDE_CONFIG_DIR": str(home / "claude"),
                },
                clear=False,
            ):
                output = io.BytesIO()
                known: dict[str, str] = {}
                self.assertEqual(_announce_recent(output, 7, known), 9)
                first = [json.loads(line) for line in output.getvalue().splitlines()]
                output = io.BytesIO()
                self.assertEqual(_announce_recent(output, 9, known), 10)
                second = [json.loads(line) for line in output.getvalue().splitlines()]
            self.assertEqual([frame["method"] for frame in first], ["agent.register", "agent.heartbeat"])
            self.assertEqual([frame["method"] for frame in second], ["agent.heartbeat"])
            agent = first[0]["params"]["agent"]
            self.assertEqual(agent["runtime"], "codex")
            self.assertEqual(agent["labels"]["workspace"], "/work")
            self.assertNotIn("content", agent)


if __name__ == "__main__":
    unittest.main()
