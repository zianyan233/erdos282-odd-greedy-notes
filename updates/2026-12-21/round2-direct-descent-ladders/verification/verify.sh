#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.local/bin:$HOME/.elan/bin:$PATH"
root="$(cd "$(dirname "$0")/.." && pwd)"
project=$FORMAL_CONJECTURES_DIR
ref=<PRIOR_WORK_ROOT>/wsl-gemini-20261221-lane3-odd-global-slices
pin=9097e2f90e66d2f6244209cb1c07f7120d17ec53
target=FormalConjectures/ErdosProblems/282.lean
cd "$root"
test "$(git -C "$project" rev-parse HEAD)" = "$pin"
git -C "$project" show "$pin:$target" | cmp - "$project/$target"
echo "Verified upstream $pin"
sha256sum "$project/$target"
test "$(cat "$project/lean-toolchain")" = leanprover/lean4:v4.33.1
export BUILD_DIR="$(mktemp -d "$root/verification/.verify.XXXXXXXX")"
trap 'rm -rf -- "$BUILD_DIR"' EXIT
verification/runlean.sh --version
python3 -B verification/generate.py --check
python3 -B verification/audit.py "$BUILD_DIR" make
mods=(Orbit Local Branches Boxes Masks Counting Density Ladder Obstruction Progression Refinement)
diff <(printf '%s\n' "${mods[@]}" | LC_ALL=C sort) <(LC_ALL=C sort "$BUILD_DIR/modules")
echo "Using checked upstream dependencies in $ref/ref-synthesis-odd/.lean"
for file in "$ref/ref-gemini-global/proofs/GlobalUnconditionalCore.lean" "$ref/proofs/UpstreamDirectSlices.lean" "$root"/lean/{Orbit,Local,Branches,Boxes,Masks,Counting,Density,Ladder,Obstruction,Progression,Refinement}.lean; do
  name="$(basename "$file" .lean)"
  sha256sum "$file"
  verification/runlean.sh --root="$(dirname "$file")" -o "$BUILD_DIR/$name.olean" "$file"
  echo "PASS $name"
done
verification/runlean.sh --root="$BUILD_DIR" "$BUILD_DIR/Audit.lean" | tee "$BUILD_DIR/audit.log"
python3 -B verification/audit.py "$BUILD_DIR" check
git -C "$project" show "$pin:$target" | cmp - "$project/$target"
echo 'PASS clean Lean build with warnings as errors'
