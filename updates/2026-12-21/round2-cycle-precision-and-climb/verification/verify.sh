#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.local/bin:$HOME/.elan/bin:$PATH"
source "$(dirname "$0")/env.sh"
cd "$here"
pin=9097e2f90e66d2f6244209cb1c07f7120d17ec53
target=FormalConjectures/ErdosProblems/282.lean
export GIT_OPTIONAL_LOCKS=0
# Build into a fresh local directory. All imported objects are read in place.
build=$(mktemp -d "$cache/verify.XXXXXXXX")
cache=$build
export LEAN_PATH="$cache:${LEAN_PATH#*:}"
{
    echo "Pinned upstream $(git -C "$project" rev-parse HEAD)"
    test "$(git -C "$project" rev-parse HEAD)" = "$pin"
    git -C "$project" show "HEAD:$target" | cmp - "$project/$target"
    test "$(cat "$project/lean-toolchain")" = leanprover/lean4:v4.33.1
    sha256sum "$project/$target" "$project/lean-toolchain" "$project/lakefile.toml"
    echo "Lean is serialized with flock /tmp/math-sprint-lean-build.lock"
    (cd "$project" && flock /tmp/math-sprint-lean-build.lock lake env lean --version)
    echo "Direct dependency objects"
    sha256sum "$ref"/.build/{Local,Metric}.olean "$ref/ref-synthesis-odd/.lean/BurnJoint.olean" "$ref/ref-lane2-ceiling42/.lean/Classification.olean"
    echo "Local sources"
    sha256sum lean/*.lean
    python3 verification/audit.py scan
    for file in Branch Precision Characters Climb Spacing Alternative Stock Count Pairs Valleys PrimeBands Observe; do
        echo "Compiling $file.lean with -DwarningAsError=true"
        compile_source "$file"
    done
    echo 'Checking Audit.lean'
    check_source "$here/lean/Audit.lean" | tee "$cache/audit.log"
    python3 verification/audit.py check "$cache/audit.log"
    git -C "$project" show "HEAD:$target" | cmp - "$project/$target"
    echo 'PASS. The pinned target still matches its commit.'
} 2>&1 | tee verification/lean.log
