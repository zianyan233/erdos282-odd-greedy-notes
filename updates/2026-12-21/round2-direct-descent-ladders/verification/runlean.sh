#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.local/bin:$HOME/.elan/bin:$PATH"
root="$(cd "$(dirname "$0")/.." && pwd)"
ref=<PRIOR_WORK_ROOT>/wsl-gemini-20261221-lane3-odd-global-slices
project=$FORMAL_CONJECTURES_DIR
build="${BUILD_DIR:-$root/.build}"
mkdir -p "$build"
export LEAN_PATH="$build:$ref/ref-synthesis-odd/.lean"
cd "$project"
exec flock /tmp/math-sprint-lean-build.lock lake env lean -DwarningAsError=true -s 131072 "$@"
