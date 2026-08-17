"""Black-box daemon, CLI, framing, persistence, and replay tests for Jervis."""

from __future__ import annotations

import json
import os
from pathlib import Path
import signal
import shutil
import socket
import stat
import subprocess
import tempfile
import time
import unittest


ROOT = Path(__file__).resolve().parents[1]
JERVISD = Path(os.environ.get("JERVISD_BIN", ROOT / "target/debug/jervisd"))
JERVIS = Path(os.environ.get("JERVIS_BIN", ROOT / "target/debug/jervis"))
MAX_FRAME_BYTES = 8 * 1024 * 1024


def _configuration(name: str) -> str:
    """Return a deny-by-default test policy with one harmless stdin profile."""

    cat = shutil.which("cat")
    if cat is None:
        raise RuntimeError("the end-to-end test requires a cat executable")
    return f"""\
name = {json.dumps(name)}
call_timeout_secs = 3
agent_ttl_secs = 120
mdns = false
mesh = false

[commands.echo]
program = {json.dumps(cat)}
args = []
allowed_remote = true
accepts_input = true
"""


class Daemon:
    """Own one isolated daemon home and its subprocess."""

    def __init__(self, name: str = "integration-node") -> None:
        self.name = name
        self._temporary = tempfile.TemporaryDirectory(prefix="jervis-e2e-")
        self.home = Path(self._temporary.name)
        self.socket = self.home / "run/jervisd.sock"
        config = self.home / "config.toml"
        config.write_text(_configuration(name), encoding="utf-8")
        config.chmod(0o600)
        self.process: subprocess.Popen[str] | None = None
        self.stdout = ""
        self.stderr = ""

    @property
    def environment(self) -> dict[str, str]:
        environment = os.environ.copy()
        environment["JERVIS_HOME"] = str(self.home)
        environment["JERVIS_SOCKET"] = str(self.socket)
        environment["JERVIS_LOG"] = "warn"
        return environment

    def start(self, *, mesh: bool = False) -> None:
        if self.process is not None:
            raise RuntimeError("daemon is already running")
        command = [str(JERVISD), "--name", self.name]
        if not mesh:
            command.append("--no-mesh")
        self.process = subprocess.Popen(
            command,
            cwd=ROOT,
            env=self.environment,
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        deadline = time.monotonic() + 10
        while time.monotonic() < deadline:
            if self.process.poll() is not None:
                stdout, stderr = self.process.communicate()
                raise AssertionError(
                    f"jervisd exited before readiness ({self.process.returncode})\n"
                    f"stdout:\n{stdout}\nstderr:\n{stderr}"
                )
            try:
                with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as probe:
                    probe.settimeout(0.1)
                    probe.connect(str(self.socket))
                    welcome = _read_line(probe)
                    if welcome.get("t") == "welcome" and welcome.get("v") == 1:
                        return
            except (FileNotFoundError, ConnectionError, TimeoutError, OSError, ValueError):
                time.sleep(0.02)
        self.stop()
        raise AssertionError(f"jervisd did not become ready at {self.socket}")

    def stop(self) -> None:
        process, self.process = self.process, None
        if process is None:
            return
        if process.poll() is None:
            process.send_signal(signal.SIGINT)
            try:
                process.wait(timeout=5)
            except subprocess.TimeoutExpired:
                process.kill()
                process.wait(timeout=5)
        stdout, stderr = process.communicate(timeout=1)
        self.stdout += stdout
        self.stderr += stderr
        if process.returncode not in (0, -signal.SIGINT):
            raise AssertionError(
                f"jervisd stopped with {process.returncode}\n"
                f"stdout:\n{stdout}\nstderr:\n{stderr}"
            )

    def close(self) -> None:
        try:
            self.stop()
        finally:
            self._temporary.cleanup()

    def cli(self, *arguments: str, check: bool = True) -> object:
        result = subprocess.run(
            [str(JERVIS), "--socket", str(self.socket), "--json", *arguments],
            cwd=ROOT,
            env=self.environment,
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            timeout=15,
            check=False,
        )
        if check and result.returncode != 0:
            raise AssertionError(
                f"jervis {' '.join(arguments)} failed ({result.returncode})\n"
                f"stdout:\n{result.stdout}\nstderr:\n{result.stderr}"
            )
        if not check:
            return result
        try:
            return json.loads(result.stdout)
        except json.JSONDecodeError as error:
            raise AssertionError(f"CLI did not return JSON: {result.stdout!r}") from error


class RawClient:
    """Small directional NDJSON client used independently of the Rust CLI."""

    def __init__(self, path: Path, name: str = "integration-raw") -> None:
        self.socket = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        self.socket.settimeout(5)
        self.socket.connect(str(path))
        self.welcome = _read_line(self.socket)
        self.send({"v": 1, "t": "hello", "name": name})

    def close(self) -> None:
        self.socket.close()

    def send(self, frame: dict[str, object], *, split_at: int | None = None) -> None:
        encoded = json.dumps(frame, separators=(",", ":")).encode() + b"\n"
        if split_at is None:
            self.socket.sendall(encoded)
            return
        self.socket.sendall(encoded[:split_at])
        time.sleep(0.01)
        self.socket.sendall(encoded[split_at:])

    def call(
        self,
        request_id: int,
        method: str,
        params: dict[str, object] | None = None,
        *,
        idempotency_key: str | None = None,
        split_at: int | None = None,
    ) -> dict[str, object]:
        frame: dict[str, object] = {
            "v": 1,
            "t": "call",
            "id": request_id,
            "target": "local",
            "method": method,
            "params": params or {},
        }
        if idempotency_key is not None:
            frame["idempotency_key"] = idempotency_key
        self.send(frame, split_at=split_at)
        while True:
            response = _read_line(self.socket)
            if response.get("t") == "result" and response.get("id") == request_id:
                return response

    def __enter__(self) -> "RawClient":
        return self

    def __exit__(self, *_: object) -> None:
        self.close()


def _read_line(stream: socket.socket) -> dict[str, object]:
    data = bytearray()
    while True:
        chunk = stream.recv(4096)
        if not chunk:
            raise ConnectionError("daemon closed the NDJSON connection")
        newline = chunk.find(b"\n")
        if newline >= 0:
            data.extend(chunk[:newline])
            # The tests issue one request at a time, so a response is never intentionally
            # coalesced with another line here.
            break
        data.extend(chunk)
        if len(data) > MAX_FRAME_BYTES:
            raise ValueError("received an oversized frame")
    value = json.loads(data)
    if not isinstance(value, dict):
        raise ValueError("expected a JSON object frame")
    return value


class JervisEndToEndTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        for binary in (JERVISD, JERVIS):
            if not binary.is_file():
                raise AssertionError(
                    f"missing {binary}; run `cargo build --workspace --bins` before this suite"
                )

    def setUp(self) -> None:
        self.daemon = Daemon()
        self.daemon.start()

    def tearDown(self) -> None:
        self.daemon.close()

    def test_cli_work_inbox_context_session_and_wake_survive_restart(self) -> None:
        status = self.daemon.cli("status")
        self.assertEqual(status["name"], "integration-node")
        node_id = status["id"]
        socket_mode = stat.S_IMODE(self.daemon.socket.stat().st_mode)
        self.assertEqual(socket_mode, 0o600)

        work = self.daemon.cli(
            "work",
            "create",
            "--title",
            "Cross-agent handoff",
            "--objective",
            "Continue work from any device",
            "--criterion",
            "another agent can resume",
        )
        work_id = work["id"]
        lease = self.daemon.cli(
            "work", "claim", work_id, "--agent", "codex-e2e", "--lease", "10m"
        )
        self.assertEqual(lease["holder_agent_id"], "codex-e2e")
        progressed = self.daemon.cli(
            "work",
            "event",
            work_id,
            "--kind",
            "progress",
            "--message",
            "daemon and CLI agree",
            "--agent",
            "codex-e2e",
        )
        self.assertEqual(progressed["latest_progress"], "daemon and CLI agree")

        message = self.daemon.cli(
            "inbox",
            "send",
            "--to-device",
            node_id,
            "--to-agent",
            "claude-e2e",
            "--from-agent",
            "codex-e2e",
            "--kind",
            "handoff",
            "--work",
            work_id,
            "--requires-ack",
            "Continue from the verified checkpoint",
        )
        self.daemon.cli(
            "inbox",
            "send",
            "--to-device",
            node_id,
            "--to-agent",
            "claude-e2e",
            "--from-agent",
            "codex-e2e",
            "A second bounded message",
        )
        limited = self.daemon.cli(
            "inbox", "list", "--agent", "claude-e2e", "--limit", "1"
        )
        self.assertEqual(len(limited["entries"]), 1)
        inbox = self.daemon.cli("inbox", "list", "--agent", "claude-e2e")
        messages = {entry["message"]["id"]: entry for entry in inbox["entries"]}
        self.assertIn(message["id"], messages)
        self.assertEqual(messages[message["id"]]["message"]["work_id"], work_id)

        context = self.daemon.cli(
            "context", "--work", work_id, "--agent", "claude-e2e"
        )
        self.assertEqual(context["work"]["id"], work_id)
        self.assertIn("Continue work from any device", context["instructions_markdown"])
        self.assertIn("untrusted data", context["instructions_markdown"])
        self.assertIn(message["id"], {entry["message"]["id"] for entry in context["inbox"]})

        acknowledged = self.daemon.cli(
            "inbox",
            "ack",
            message["id"],
            "--recipient-agent",
            "claude-e2e",
        )
        self.assertTrue(acknowledged["acknowledged"])

        session = self.daemon.cli("session", "start", "echo")
        self.assertEqual(session["status"], "active")
        sent = self.daemon.cli(
            "session", "send", session["id"], "bounded", "agent", "input"
        )
        self.assertTrue(sent["sent"])
        sessions = self.daemon.cli("session", "list")
        self.assertIn(session["id"], {entry["id"] for entry in sessions})
        stopped = self.daemon.cli("session", "stop", session["id"])
        self.assertTrue(stopped["stopped"])
        stopped_session = next(
            entry
            for entry in self.daemon.cli("session", "list")
            if entry["id"] == session["id"]
        )
        self.assertEqual(stopped_session["status"], "stopped")

        wake = self.daemon.cli(
            "wake",
            "agent:claude-e2e",
            "--reason",
            "consume durable inbox",
            "--work",
            work_id,
        )
        self.assertEqual(wake["request"]["target"], {"kind": "agent", "value": "claude-e2e"})
        self.assertEqual(wake["status"], "pending")

        audit_text = (self.daemon.home / "audit.ndjson").read_text(encoding="utf-8")
        self.assertIn('"method":"session.start"', audit_text)
        self.assertIn('"method":"wake.send"', audit_text)
        self.assertNotIn("Continue from the verified checkpoint", audit_text)
        for line in audit_text.splitlines():
            self.assertNotIn("params", json.loads(line))

        self.daemon.stop()
        self.daemon.start()
        restored = self.daemon.cli("work", "show", work_id)
        self.assertEqual(restored["latest_progress"], "daemon and CLI agree")
        restored_inbox = self.daemon.cli(
            "inbox",
            "list",
            "--agent",
            "claude-e2e",
            "--include-acknowledged",
        )
        restored_entries = {
            entry["message"]["id"]: entry for entry in restored_inbox["entries"]
        }
        self.assertEqual(restored_entries[message["id"]]["status"], "acknowledged")

    def test_optional_shell_provider_round_trips_bounded_pty_output(self) -> None:
        cat = shutil.which("cat")
        if cat is None:
            self.skipTest("the shell-provider integration test requires cat")
        provider = subprocess.Popen(
            [
                shutil.which("python3") or "python3",
                str(ROOT / "adapters/shell_provider.py"),
                "--socket",
                str(self.daemon.socket),
                "--program",
                cat,
                "--workspace",
                str(self.daemon.home),
                "--once",
            ],
            cwd=ROOT,
            env=self.daemon.environment,
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        try:
            deadline = time.monotonic() + 5
            while time.monotonic() < deadline:
                capabilities = {
                    capability["name"] for capability in self.daemon.cli("status")["capabilities"]
                }
                if "shell" in capabilities:
                    break
                if provider.poll() is not None:
                    stdout, stderr = provider.communicate()
                    self.fail(f"shell provider exited early\nstdout:\n{stdout}\nstderr:\n{stderr}")
                time.sleep(0.02)
            else:
                self.fail("shell provider did not register")

            opened = self.daemon.cli(
                "call",
                "self",
                "shell.open",
                "--params",
                json.dumps({"cwd": str(self.daemon.home)}),
                "--idempotency-key",
                "e2e-shell-open",
            )
            identifier = opened["session_id"]
            self.daemon.cli(
                "call",
                "self",
                "shell.write",
                "--params",
                json.dumps({"session_id": identifier, "text": "provider-round-trip\n"}),
                "--idempotency-key",
                "e2e-shell-write",
            )
            output = ""
            deadline = time.monotonic() + 5
            while time.monotonic() < deadline and "provider-round-trip" not in output:
                result = self.daemon.cli(
                    "call",
                    "self",
                    "shell.read",
                    "--params",
                    json.dumps({"session_id": identifier, "offset": 0}),
                )
                output = result["text"]
                time.sleep(0.02)
            self.assertIn("provider-round-trip", output)
            closed = self.daemon.cli(
                "call",
                "self",
                "shell.close",
                "--params",
                json.dumps({"session_id": identifier}),
                "--idempotency-key",
                "e2e-shell-close",
            )
            self.assertTrue(closed["closed"])
            audit = (self.daemon.home / "audit.ndjson").read_text(encoding="utf-8")
            self.assertIn('"method":"shell.write"', audit)
            self.assertNotIn("provider-round-trip", audit)
        finally:
            if provider.poll() is None:
                provider.send_signal(signal.SIGINT)
                try:
                    provider.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    provider.kill()
                    provider.wait(timeout=5)
            provider.communicate(timeout=1)

    def test_raw_protocol_is_framed_versioned_and_idempotent_across_restart(self) -> None:
        parameters = {
            "title": "Replay-safe work",
            "objective": "A retry creates exactly one task",
            "completion_criteria": ["one projected item"],
        }
        with RawClient(self.daemon.socket) as client:
            self.assertEqual(client.welcome["v"], 1)
            self.assertEqual(client.welcome["t"], "welcome")

            fragmented = client.call(1, "node.info", split_at=13)
            self.assertEqual(fragmented["ok"]["name"], "integration-node")

            credential_canary = "not-real-e2e-password-canary"
            rejected_login = client.call(
                20,
                "session.help_login",
                {"session_id": "logged-out", "password": credential_canary},
                idempotency_key="e2e-login-secret-rejected",
            )
            self.assertEqual(rejected_login["error"]["code"], "bad_request")
            self.assertIn("credentials are forbidden", rejected_login["error"]["message"])

            rejected_persistence = client.call(
                21,
                "inbox.send",
                {
                    "body": "Authorization: Bearer deliberately-not-a-real-value",
                    "to": {"device_id": "nobody"},
                    "from": {"device_id": "nobody"},
                },
                idempotency_key="e2e-inbox-secret-rejected",
            )
            self.assertEqual(rejected_persistence["error"]["code"], "bad_request")
            self.assertIn("credential", rejected_persistence["error"]["message"])

            missing_key = client.call(2, "work.create", parameters)
            self.assertEqual(missing_key["error"]["code"], "bad_request")
            self.assertIn("idempotency_key", missing_key["error"]["message"])

            first = client.call(
                3,
                "work.create",
                parameters,
                idempotency_key="e2e-create-once",
            )
            replay = client.call(
                4,
                "work.create",
                {"title": "must be ignored", "objective": "must be ignored"},
                idempotency_key="e2e-create-once",
            )
            self.assertEqual(replay["ok"], first["ok"])
            work_id = first["ok"]["id"]

        for path in self.daemon.home.rglob("*"):
            if path.is_file():
                self.assertNotIn(credential_canary.encode(), path.read_bytes())

        listed = self.daemon.cli("work", "list")
        self.assertEqual([item["id"] for item in listed], [work_id])

        self.daemon.stop()
        self.daemon.start()
        with RawClient(self.daemon.socket) as client:
            replay_after_restart = client.call(
                5,
                "work.create",
                {"title": "still ignored", "objective": "still ignored"},
                idempotency_key="e2e-create-once",
            )
        self.assertEqual(replay_after_restart["ok"], first["ok"])
        self.assertEqual(len(self.daemon.cli("work", "list")), 1)

    def test_bad_version_and_oversized_frame_close_only_the_offending_client(self) -> None:
        bad = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        bad.settimeout(5)
        bad.connect(str(self.daemon.socket))
        self.assertEqual(_read_line(bad)["t"], "welcome")
        bad.sendall(b'{"v":2,"t":"hello","name":"future"}\n')
        self.assertEqual(bad.recv(1), b"")
        bad.close()

        oversized = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        oversized.settimeout(10)
        oversized.connect(str(self.daemon.socket))
        self.assertEqual(_read_line(oversized)["t"], "welcome")
        payload = b"x" * (MAX_FRAME_BYTES + 1)
        try:
            oversized.sendall(payload)
        except (BrokenPipeError, ConnectionResetError):
            pass
        try:
            self.assertEqual(oversized.recv(1), b"")
        except ConnectionResetError:
            pass
        oversized.close()

        # Malformed clients must not take down the daemon or corrupt its next frame.
        status = self.daemon.cli("status")
        self.assertEqual(status["name"], "integration-node")


if __name__ == "__main__":
    unittest.main()
