#!/bin/sh
# Run every deterministic repository gate used by Jervis CI.

set -eu

repository=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
cd "$repository"

cargo fmt --all --check
cargo clippy --workspace --all-targets -- -D warnings
cargo test --workspace
python3 -m unittest discover -s adapters/tests -v
cargo build --workspace --bins
python3 -m unittest discover -s tests -v

