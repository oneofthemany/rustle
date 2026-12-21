#!/usr/bin/env bash
# Installs what Rustle needs: both Rust targets, and a project-local Z3.
set -euo pipefail
cd "$(dirname "$0")/.."
rustup target add aarch64-unknown-linux-gnu x86_64-unknown-linux-gnu
python3 -m pip install --quiet --upgrade --target .tools/z3 z3-solver==5.5.0.0
.tools/z3/bin/z3 --version
