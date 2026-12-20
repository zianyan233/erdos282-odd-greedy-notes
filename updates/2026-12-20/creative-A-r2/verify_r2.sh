#!/usr/bin/env bash
# Rebuild the eight second-round Lean modules, then replay the independent checks.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
root="$PWD"
project=$FORMAL_CONJECTURES_DIR
pin=9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git -C "$project" rev-parse HEAD)" = "$pin"
target=FormalConjectures/ErdosProblems/282.lean
git -C "$project" diff --exit-code "$pin" -- "$target"
printf 'Upstream %s\n' "$pin"
sha256sum "$project/$target"
cat "$project/lean-toolchain"
python3 --version
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
if grep -nE '\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|sorryAx)\b' proofs/*.lean; then
    echo 'Disallowed proof token'
    exit 1
fi
echo 'Local Lean sources passed proof-token check'
total=0
for name in AuditR2 AuditSymbolR2 MobiusR2 AuditLocalR2 HeightR2 InverseR2 UpstreamR2 BudgetR2
do
    f="proofs/$name.lean"
    sha256sum "$f" > "$tmp/before"
    cat "$tmp/before"
    (cd "$project" && flock /tmp/math-sprint-lean-build.lock lake env lean "$root/$f" --root="$root/proofs" -o "$tmp/$name.olean") | tee "$tmp/lean"
    sha256sum -c "$tmp/before"
    count=$(grep -c 'depends on axioms' "$tmp/lean")
    test "$count" -eq "$(grep -c '^#print axioms' "$f")"
    if grep -E 'sorryAx|error:|error\(' "$tmp/lean"; then exit 1; fi
    if grep 'depends on axioms' "$tmp/lean" | grep -vF '[propext, Classical.choice, Quot.sound]'; then exit 1; fi
    printf 'Lean passed %s  (%s axiom reports)\n' "$f" "$count"
    total=$((total+count))
done
printf 'All eight modules passed with %s standard axiom reports\n' "$total"
for script in height2/check inverse2/check dynamics2/curves dynamics2/check
do
    printf '\nRunning python3 %s.py\n' "$script"
    sha256sum "$script.py"
    python3 "$script.py" | tee "$tmp/check"
    cmp "$tmp/check" "$script.log"
done
echo 'Verification complete. The full problem is open here.'
