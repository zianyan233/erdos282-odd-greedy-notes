#!/usr/bin/env bash
set -euo pipefail
source "$(cd "$(dirname "$0")" && pwd)/lean-env.sh"
pin=9097e2f90e66d2f6244209cb1c07f7120d17ec53
target=FormalConjectures/ErdosProblems/282.lean
(
  cd "$project"
  test "$(git rev-parse HEAD)" = "$pin"
  git show "$pin:$target" | cmp - "$target"
  echo "Upstream $pin"
  sha256sum "$target"
)
cd "$root"
export PYTHONDONTWRITEBYTECODE=1
python3 -B experiments/certificates.py --check
python3 -B experiments/pade.py
python3 -B -u experiments/search120.py > "$cache/search.log" 2>&1 &
search=$!
# Imported lane 2 supplies the compiled ceiling-42 DAG, including its
# Big kernel certificates. Lane 3 supplies GlobalUnconditionalCore.
# Hash the actual import tree and recheck the remaining source modules.
seed="$(sha256sum "$project/lean-toolchain" "$project/$target" lean-env.sh \
    ref-lane2-ceiling42/.lean/*.olean ref-lane3-slices/.build_cache/GlobalUnconditionalCore.olean \
    ref-synthesis-odd/.lean/*.olean | sha256sum)"
check_module() {
  local name="$1" src="${2:-$root/proofs}" file stamp key obj
  file="$src/$name.lean"
  stamp="$cache/$name.stamp"
  obj="$cache/$name.olean"
  key="$(
    {
      echo "$seed"
      sha256sum "$file"
      while read -r dep; do
        if [[ -s "$cache/$dep.stamp" ]]; then cat "$cache/$dep.stamp"; fi
      done < <(awk '/^import / {print $2}' "$file")
    } | sha256sum
  )"
  if [[ "${REBUILD:-0}" != 1 && -s "$obj" && -s "$stamp" ]] &&
     [[ "$(cat "$stamp")" = "$key $(sha256sum "$obj")" ]]; then
    echo "PASS $name (hash verified)"
    return
  fi
  compile "$name" "$src"
  echo "$key $(sha256sum "$obj")" > "$stamp"
  echo "PASS $name"
}
check_module UnitWindows "$root/ref-core-odd/proofs"
for name in GlobalWaveTranscendence UpstreamDirectSlices; do
  check_module "$name" "$root/ref-lane3-slices/proofs"
done
modules=(Local Measures Bound{0..4} Branches Coupled Jets JetFilter Legality
         DoublePole Carry Moments Pade WaveJet Discrepancy TransJet Wander Metric NewLocal AllWords Candidates Reduction)
for name in "${modules[@]}"; do check_module "$name"; done
wait "$search" || { cat "$cache/search.log"; exit 1; }
cat "$cache/search.log"
python3 -B experiments/audit.py prepare "$cache" "${modules[@]}"
check_lean --root="$cache" "$cache/Audit.lean" | tee "$cache/report"
python3 -B experiments/audit.py check "$cache"
