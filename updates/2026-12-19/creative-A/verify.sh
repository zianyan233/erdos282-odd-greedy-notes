#!/usr/bin/env bash
# Rebuild the local partial theorems and replay all finite checks.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
here="$PWD"
project=$FORMAL_CONJECTURES_DIR
pin=9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git -C "$project" rev-parse HEAD)" = "$pin"
printf 'Upstream %s\n' "$pin"
sha256sum "$project/FormalConjectures/ErdosProblems/282.lean"
python3 --version
g++ --version | head -1
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
if grep -nE '\b(sorry|admit|native_decide|axiom|unsafe)\b' proofs/*.lean; then
    printf 'Disallowed proof token\n' >&2
    exit 1
fi
printf 'Local Lean sources passed proof-token check\n'
for f in proofs/*.lean
do
    sha256sum "$f"
    (cd "$project" && flock /tmp/math-sprint-lean-build.lock lake env lean "$here/$f") | tee "$tmp/lean"
    grep -q "depends on axioms" "$tmp/lean"
    if grep 'depends on axioms' "$tmp/lean" | grep -vF '[propext, Classical.choice, Quot.sound]'; then
        exit 1
    fi
    printf 'Lean passed %s\n' "$f"
done
for f in geometry/local geometry/sweep inverse/check spectral/check
do
    printf '\nRunning python3 %s.py\n' "$f"
    python3 "$f.py" | tee "$tmp/check"
    cmp "$tmp/check" "$f.log"
done
printf '\nBuilding critical capture search\n'
g++ -Wall -Wextra -Wpedantic -O3 -std=c++17 experiments/capture.cpp -o "$tmp/capture"
for args in '2 300 299 300' '4 360 359 360' '6 128 127 128' '8 70 69 70' '10 51 49 51' '12 45 45 45' '16 90 9 13' '8 108 1 108'
do
    "$tmp/capture" $args | tee -a "$tmp/search"
done
cmp "$tmp/search" experiments/capture.expected
printf '\nIndependent checks of capture search and sampled polynomial reconstruction\n'
python3 experiments/audit.py "$tmp/capture"
printf '\nAll listed checks passed. No OMA solution or disproof is verified.\n'
