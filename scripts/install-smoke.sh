#!/bin/sh
# Verify that the documented no-service installation produces a usable fresh node.

set -eu

repository=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
scratch=$(mktemp -d "${TMPDIR:-/tmp}/jervis-install.XXXXXX")
daemon_pid=

cleanup() {
    if [ -n "$daemon_pid" ] && kill -0 "$daemon_pid" 2>/dev/null; then
        kill -INT "$daemon_pid" 2>/dev/null || true
        wait "$daemon_pid" 2>/dev/null || true
    fi
    case "$scratch" in
        "${TMPDIR:-/tmp}"/jervis-install.*) rm -rf -- "$scratch" ;;
        *) printf '%s\n' "refusing to remove unexpected scratch path: $scratch" >&2 ;;
    esac
}
trap cleanup EXIT HUP INT TERM

prefix=$scratch/prefix
node_home=$scratch/node

"$repository/install.sh" --no-service --prefix "$prefix"
test -x "$prefix/bin/jervisd"
test -x "$prefix/bin/jervis"
test -r "$prefix/share/jervis/JERVIS.md"
test -r "$prefix/share/jervis/adapters/provider_bus.py"
test -x "$prefix/share/jervis/adapters/shell_provider.py"
test -x "$prefix/share/jervis/adapters/gui_provider.py"

JERVIS_HOME=$node_home JERVIS_LOG=warn \
    "$prefix/bin/jervisd" --no-mesh --name install-smoke \
    >"$scratch/daemon.stdout" 2>"$scratch/daemon.stderr" &
daemon_pid=$!

ready=0
attempt=0
while [ "$attempt" -lt 200 ]; do
    if [ -S "$node_home/run/jervisd.sock" ]; then
        ready=1
        break
    fi
    if ! kill -0 "$daemon_pid" 2>/dev/null; then
        printf '%s\n' "installed jervisd exited before readiness" >&2
        sed -n '1,120p' "$scratch/daemon.stderr" >&2
        exit 1
    fi
    attempt=$((attempt + 1))
    sleep 0.05
done
test "$ready" -eq 1

JERVIS_HOME=$node_home "$prefix/bin/jervis" --json status \
    >"$scratch/status.json"
grep -q '"name":"install-smoke"' "$scratch/status.json"

kill -INT "$daemon_pid"
wait "$daemon_pid"
daemon_pid=

printf '%s\n' "installed Jervis smoke test passed"
