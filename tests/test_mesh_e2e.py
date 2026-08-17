"""Opt-in authenticated two-node mesh integration test.

Run with `JERVIS_TEST_MESH=1 python3 -m unittest tests/test_mesh_e2e.py -v`.
The current iroh endpoint uses internet discovery/relay services, so this is intentionally
not part of offline CI. It should become mandatory once a deterministic direct-address
test transport exists.
"""

from __future__ import annotations

import json
import os
import subprocess
import unittest

from test_e2e import Daemon, JERVISD, ROOT, RawClient


@unittest.skipUnless(
    os.environ.get("JERVIS_TEST_MESH") == "1",
    "set JERVIS_TEST_MESH=1 where iroh discovery/relay access is available",
)
class MeshEndToEndTests(unittest.TestCase):
    def setUp(self) -> None:
        self.node_a = Daemon("mesh-a")
        self.node_b = Daemon("mesh-b")
        for node in (self.node_a, self.node_b):
            config = node.home / "config.toml"
            config.write_text(
                config.read_text(encoding="utf-8").replace("mesh = false", "mesh = true"),
                encoding="utf-8",
            )
            config.chmod(0o600)
        self.id_a = self._identity(self.node_a)
        self.id_b = self._identity(self.node_b)
        self.node_a.start(mesh=True)
        self.node_b.start(mesh=True)

    def tearDown(self) -> None:
        self.node_a.close()
        self.node_b.close()

    @staticmethod
    def _identity(node: Daemon) -> str:
        result = subprocess.run(
            [str(JERVISD), "--print-id"],
            cwd=ROOT,
            env=node.environment,
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            timeout=15,
            check=True,
        )
        return result.stdout.strip()

    @staticmethod
    def _add_peer(
        node: Daemon, peer_id: str, peer_name: str, scopes: list[str], request_id: int
    ) -> None:
        with RawClient(node.socket, "mesh-local-admin") as client:
            result = client.call(
                request_id,
                "peer.add",
                {"peer": {"id": peer_id, "name": peer_name, "scopes": scopes}},
                idempotency_key=f"mesh-add-{peer_name}",
            )
        if "error" in result:
            raise AssertionError(f"could not add peer: {json.dumps(result, indent=2)}")

    def test_scoped_remote_work_replay_and_live_revocation(self) -> None:
        # Scope policy lives on the target. B lets A coordinate work but intentionally
        # withholds session observation/control.
        self._add_peer(
            self.node_b,
            self.id_a,
            "mesh-a",
            ["node.info", "work.create", "work.list", "work.get"],
            1,
        )
        self._add_peer(self.node_a, self.id_b, "mesh-b", ["node.info"], 2)

        remote = self.node_a.cli(
            "call",
            "mesh-b",
            "node.info",
            "--params",
            "{}",
            "--timeout-ms",
            "30000",
        )
        self.assertEqual(remote["id"], self.id_b)

        denied = self.node_a.cli(
            "call",
            "mesh-b",
            "session.list",
            "--params",
            "{}",
            "--timeout-ms",
            "30000",
            check=False,
        )
        self.assertNotEqual(denied.returncode, 0)
        self.assertIn("forbidden", denied.stderr)

        parameters = json.dumps(
            {
                "title": "Mesh-owned task",
                "objective": "Create remotely exactly once",
                "completion_criteria": ["visible from node A"],
            }
        )
        first = self.node_a.cli(
            "call",
            "mesh-b",
            "work.create",
            "--params",
            parameters,
            "--idempotency-key",
            "mesh-create-once",
            "--timeout-ms",
            "30000",
        )
        replay = self.node_a.cli(
            "call",
            "mesh-b",
            "work.create",
            "--params",
            json.dumps({"title": "ignored", "objective": "ignored"}),
            "--idempotency-key",
            "mesh-create-once",
            "--timeout-ms",
            "30000",
        )
        self.assertEqual(replay, first)
        remote_list = self.node_a.cli(
            "call",
            "mesh-b",
            "work.list",
            "--params",
            "{}",
            "--timeout-ms",
            "30000",
        )
        self.assertEqual([item["id"] for item in remote_list], [first["id"]])

        # Revocation is checked on every inbound call, including a cached QUIC
        # connection; removing the peer must immediately remove authority.
        with RawClient(self.node_b.socket, "mesh-local-admin") as client:
            removed = client.call(
                3,
                "peer.remove",
                {"target": "mesh-a"},
                idempotency_key="mesh-revoke-a",
            )
        self.assertTrue(removed["ok"]["removed"])
        revoked = self.node_a.cli(
            "call",
            "mesh-b",
            "node.info",
            "--params",
            "{}",
            "--timeout-ms",
            "30000",
            check=False,
        )
        self.assertNotEqual(revoked.returncode, 0)
        self.assertRegex(
            revoked.stderr,
            r"forbidden|connection lost|not allowlisted|unreachable",
        )

        # A fresh connection is rejected by the transport allowlist itself. The target
        # logs this before it has decoded an application RPC frame.
        self.node_a.stop()
        self.node_a.start(mesh=True)
        rejected_handshake = self.node_a.cli(
            "call",
            "mesh-b",
            "node.info",
            "--params",
            "{}",
            "--timeout-ms",
            "30000",
            check=False,
        )
        self.assertNotEqual(rejected_handshake.returncode, 0)
        self.node_b.stop()
        self.assertIn("rejected unknown peer before RPC decoding", self.node_b.stderr)


if __name__ == "__main__":
    unittest.main()
