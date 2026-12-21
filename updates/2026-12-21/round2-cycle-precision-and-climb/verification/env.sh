#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.local/bin:$HOME/.elan/bin:$PATH"
here=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
project=$FORMAL_CONJECTURES_DIR
parent=<PRIOR_WORK_ROOT>
ref="$parent/wsl-codex-atg-20261221-odd-witt-carries"
cache="$here/.build"
mkdir -p "$cache"
export LEAN_PATH="$cache:$ref/.build:$ref/ref-lane2-ceiling42/.lean:$ref/ref-lane3-slices/.build_cache:$ref/ref-synthesis-odd/.lean"
check_source(){
  (cd "$project" && flock /tmp/math-sprint-lean-build.lock lake env lean --root="$here/lean" -s 131072 -DwarningAsError=true "$@")
}
compile_source(){
  check_source -o "$cache/$1.olean" "$here/lean/$1.lean"
}
