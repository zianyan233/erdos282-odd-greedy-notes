#!/usr/bin/env bash
# Compile a single module against previously prepared dependencies.
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
src=$(realpath "$1")
if [[ "$src" == */R3Window.lean ]]; then src="$root/.lean/R3Window.lean"; fi
shift
out=${BUILD_DIR:-$root/.lean}
mkdir -p "$out"
if [[ "$src" != "$root"/proofs/* && "$out/$(basename "$src" .lean).olean" -nt "$src" ]]; then echo "Using prepared $(basename "$src" .lean)"; exit 0; fi
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
cd $FORMAL_CONJECTURES_DIR
exec flock /tmp/math-sprint-lean-build.lock lake env lean --root="$(dirname "$src")" -o "$out/$(basename "$src" .lean).olean" "$src" "$@"
