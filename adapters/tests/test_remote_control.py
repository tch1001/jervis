"""Remote-control providers keep executable policy local and input authorization short."""

from __future__ import annotations

import base64
import io
import shutil
import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest.mock import patch

from adapters.gui_provider import GuiBackend, GuiProvider, InputSession, MacBackend
from adapters.provider_bus import CallError, ProtocolError, read_frame
from adapters.shell_provider import ShellProvider


class FakeGuiBackend(GuiBackend):
    """Record backend calls without observing or changing the test desktop."""

    name = "fake"

    def __init__(self) -> None:
        self.actions: list[tuple[object, ...]] = []

    def displays(self) -> list[dict[str, object]]:
        return [{"id": "main", "width": 100, "height": 80, "primary": True}]

    def windows(self, display: str | None) -> list[dict[str, object]]:
        return [{"id": "one", "display": display, "title": "Test"}]

    def screenshot(self, *, display: str | None, window: str | None, max_width: int) -> bytes:
        self.actions.append(("screenshot", display, window, max_width))
        return b"\x89PNG\r\n\x1a\nsmall"

    def click(self, x: int, y: int, button: str, display: str | None) -> None:
        self.actions.append(("click", x, y, button, display))

    def type_text(self, text: str, display: str | None) -> None:
        self.actions.append(("type", text, display))

    def key(self, key: str, modifiers: list[str], display: str | None) -> None:
        self.actions.append(("key", key, tuple(modifiers), display))


class ProviderBusTests(unittest.TestCase):
    def test_provider_bus_rejects_unversioned_and_oversized_frames(self) -> None:
        with self.assertRaisesRegex(ProtocolError, "protocol version"):
            read_frame(io.BytesIO(b'{"v":9,"t":"welcome"}\n'))
        with self.assertRaisesRegex(ProtocolError, "line limit"):
            read_frame(io.BytesIO(b"x" * (8 * 1024 * 1024 + 1)))


class ShellProviderTests(unittest.TestCase):
    def test_shell_runs_only_its_fixed_program_and_returns_bounded_output(self) -> None:
        with tempfile.TemporaryDirectory() as temporary:
            workspace = Path(temporary)
            shell = shutil.which("sh")
            if shell is None:
                self.skipTest("the PTY test requires a POSIX shell")
            provider = ShellProvider(
                Path(shell),
                [],
                [workspace],
                idle_timeout_seconds=60,
            )
            try:
                opened = provider.dispatch(
                    "shell.open", {"cwd": str(workspace)}, "open-once"
                )
                identifier = opened["session_id"]
                provider.dispatch(
                    "shell.write",
                    {
                        "session_id": identifier,
                        "text": "printf 'JERVIS_PTY_READY\\n'\nprintf 'HELLO REMOTE\\n'\n",
                    },
                    "write-once",
                )
                deadline = time.monotonic() + 3
                output = ""
                while time.monotonic() < deadline and "HELLO REMOTE" not in output:
                    provider.housekeeping()
                    output = provider.dispatch(
                        "shell.read",
                        {"session_id": identifier, "offset": 0},
                        None,
                    )["text"]
                    time.sleep(0.01)
                self.assertIn("JERVIS_PTY_READY", output)
                self.assertIn("HELLO REMOTE", output)
                with self.assertRaisesRegex(ValueError, "idempotency"):
                    provider.dispatch(
                        "shell.write", {"session_id": identifier, "text": "no"}, None
                    )
            finally:
                provider.close_all()
                self.assertTrue(
                    all(
                        session.process.poll() is not None
                        for session in provider.sessions.values()
                    )
                )

    def test_shell_rejects_a_working_directory_outside_local_roots(self) -> None:
        with tempfile.TemporaryDirectory() as temporary:
            parent = Path(temporary)
            workspace = parent / "allowed"
            outside = parent / "outside"
            workspace.mkdir()
            outside.mkdir()
            provider = ShellProvider(
                Path(sys.executable),
                ["-c", "pass"],
                [workspace],
                idle_timeout_seconds=60,
            )
            try:
                with self.assertRaisesRegex(ValueError, "outside configured"):
                    provider.dispatch(
                        "shell.open", {"cwd": str(outside)}, "outside-once"
                    )
            finally:
                provider.close_all()


class GuiProviderTests(unittest.TestCase):
    def test_observation_does_not_grant_input_and_input_sessions_expire(self) -> None:
        backend = FakeGuiBackend()
        provider = GuiProvider(backend)
        screenshot = provider.dispatch(
            "gui.screenshot", {"display": "main", "max_width": 800}, None
        )
        self.assertEqual(base64.b64decode(screenshot["data_base64"]), b"\x89PNG\r\n\x1a\nsmall")
        with self.assertRaisesRegex(ValueError, "idempotency"):
            provider.dispatch(
                "gui.input.begin", {"display": "main", "purpose": "test"}, None
            )

        begun = provider.dispatch(
            "gui.input.begin",
            {"display": "main", "purpose": "test", "ttl_seconds": 5},
            "begin-once",
        )
        token = begun["input_session"]
        provider.dispatch(
            "gui.click",
            {"input_session": token, "x": 12, "y": 23, "button": "left"},
            "click-once",
        )
        self.assertIn(("click", 12, 23, "left", "main"), backend.actions)

        provider.input_sessions[token] = InputSession(
            token=token,
            display="main",
            purpose="test",
            expires_at=time.time() - 1,
        )
        with self.assertRaisesRegex(RuntimeError, "unknown or expired"):
            provider.dispatch(
                "gui.key",
                {"input_session": token, "key": "return"},
                "expired-once",
            )

    def test_input_session_is_bound_to_a_known_display(self) -> None:
        provider = GuiProvider(FakeGuiBackend())
        with self.assertRaisesRegex(ValueError, "unknown display"):
            provider.dispatch(
                "gui.input.begin",
                {"display": "other", "purpose": "test"},
                "begin-other",
            )

    def test_macos_permission_failures_are_reported_as_local_grants(self) -> None:
        denied = CallError("operation_failed", "could not create image from display")
        with patch("adapters.gui_provider._run", side_effect=denied):
            with self.assertRaises(CallError) as caught:
                MacBackend._permission_run(
                    ["/usr/sbin/screencapture"], "Screen Recording", timeout=1
                )
        self.assertEqual(caught.exception.code, "permission_denied")
        self.assertIn("grant it locally", str(caught.exception))


if __name__ == "__main__":
    unittest.main()
