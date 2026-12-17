#!/usr/bin/env bash
set -euo pipefail

here=$(cd -- "$(dirname -- "$0")" && pwd)
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
cd $FORMAL_CONJECTURES_DIR
git rev-parse HEAD

for module in growth_core framework_core forced_word
do
  printf 'Checking %s.lean\n' "$module"
  flock /tmp/math-sprint-lean-build.lock lake env lean --root="$here" \
    -o "$build/$module.olean" "$here/$module.lean"
done
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
printf 'Checking eleven.lean\n'
flock /tmp/math-sprint-lean-build.lock lake env lean --root="$here" \
  -o "$build/eleven.olean" "$here/eleven.lean"
printf 'Checking upstream.lean\n'
flock /tmp/math-sprint-lean-build.lock lake env lean "$here/upstream.lean"
printf 'Lean exit status 0\n'
