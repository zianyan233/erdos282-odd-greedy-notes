#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_PATH="<workspace>/.lean"
DIR="$(cd "$(dirname "$0")" && pwd)"
UP="$HOME/open-math-agents/.oma/formal-conjectures"
LOCK="/tmp/math-sprint-lean-build.lock"

test "$(git -C "$UP" rev-parse HEAD)" = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"

if grep -nE '\b(sorry|admit|native_decide|sorryAx|axiom|unsafe|implemented_by)\b' "$DIR/proofs/GlobalUnconditionalCore.lean"; then
  echo "FORBIDDEN TOKEN IN GlobalUnconditionalCore.lean"
  exit 1
fi
echo "Passed forbidden-token scan and upstream commit check."

cd "$UP"
flock "$LOCK" lake env lean "$DIR/proofs/GlobalUnconditionalCore.lean" | tee "$DIR/verify_global.log"
if grep -n 'sorryAx' "$DIR/verify_global.log"; then
  echo "SORRY AXIOM DETECTED"
  exit 1
fi
echo "GLOBAL UNCONDITIONAL CORE VERIFIED CLEANLY."
