#!/bin/sh
# Exercise authenticated iroh routing where discovery/relay access is available.

set -eu

repository=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
cd "$repository"

cargo build --workspace --bins
JERVIS_TEST_MESH=1 python3 -m unittest discover -s tests -p 'test_mesh_e2e.py' -v

