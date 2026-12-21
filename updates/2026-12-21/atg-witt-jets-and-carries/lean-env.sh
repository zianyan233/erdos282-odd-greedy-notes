#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
root="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
project=$FORMAL_CONJECTURES_DIR
cache="$root/.build"
mkdir -p "$cache"
export LEAN_PATH="$cache:$root/ref-lane2-ceiling42/.lean:$root/ref-lane3-slices/.build_cache:$root/ref-synthesis-odd/.lean"
check_lean() {
  (cd "$project" && flock /tmp/math-sprint-lean-build.lock lake env lean -DwarningAsError=true -s 131072 "$@")
}
compile() {
  local src="${2:-$root/proofs}"
  echo "Checking $1"
  check_lean --root="$src" -o "$cache/$1.olean" "$src/$1.lean"
}
