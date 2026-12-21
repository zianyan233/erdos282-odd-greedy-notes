#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
root="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
project=$FORMAL_CONJECTURES_DIR
base="$root/ref-core-odd/proofs"
cache="$root/.cache"
prebuilt="${CORE_OLEAN_DIR:-$root/../wsl-gemini-20261221-lane3-odd-global-slices/.build_cache}"
if [[ -s "$prebuilt/UnitWindows.olean" && -s "$prebuilt/Triple.olean" ]]; then
  cache="$cache/imports"
fi
export LEAN_PATH="$cache:$prebuilt:$root/ref-synthesis-odd/.lean"
check_lean() {
  (cd "$project" && flock /tmp/math-sprint-lean-build.lock lake env lean -DwarningAsError=true -s 131072 "$@")
}

# The reference verify.sh removes its build on exit. Reuse the existing
# Global chain and Period. Assemble only the additional proof material.
support() {
  mkdir -p "$cache"
  local key name
  if [[ -s "$prebuilt/UnitWindows.olean" && -s "$prebuilt/Triple.olean" ]]; then
    echo "Using compiled UnitWindows and Triple from $prebuilt"
    printf 'import UnitWindows\nimport Wide\n' > "$cache/BaseCycles.lean"
    printf 'import Triple\n' > "$cache/CoreReduction.lean"
    for name in BaseCycles CoreReduction; do
      check_lean --root="$cache" -o "$cache/$name.olean" "$cache/$name.lean"
    done
    return
  fi
  echo "Using the compiled reference chain from $prebuilt"
  (cd "$prebuilt" && sha256sum Global.olean Period.olean)
  key="$(cd "$base" && sha256sum Sieve.lean Graph.lean Wide.lean UnitWindows.lean Pass{1..6}.lean Exclusion.lean Triple.lean | sha256sum)"
  if [[ -f "$cache/key" && "$key" = "$(cat "$cache/key")" && -s "$cache/CoreReduction.olean" ]]; then
    echo "Using cached ceiling and window support $key"
    return
  fi
  {
    echo 'import Global'
    echo '/-! # Cycle and window lemmas from the reference proofs -/'
    for name in Sieve Graph Wide UnitWindows; do
      sed '/^import /d;s|^/-!|/-|' "$base/$name.lean"
    done
  } > "$cache/BaseCycles.lean"
  echo "Checking local cycle support"
  check_lean --root="$cache" -o "$cache/BaseCycles.olean" "$cache/BaseCycles.lean"
  for name in Pass{1..6}; do
    sed 's/^import Wide$/import BaseCycles/' "$base/$name.lean" > "$cache/$name.lean"
    echo "Checking ceiling certificate $name"
    check_lean --root="$cache" -o "$cache/$name.olean" "$cache/$name.lean"
  done
  {
    echo 'import Pass6'
    echo 'import Period'
    echo '/-! # Restart and ceiling reduction from the reference proofs -/'
    sed -n '234,277p;296,342p;389,438p;472,473p' "$base/Exclusion.lean"
    sed '/^import /d;s|^/-!|/-|' "$base/Triple.lean"
  } > "$cache/CoreReduction.lean"
  echo "Checking restart and ceiling reduction"
  check_lean --root="$cache" -o "$cache/CoreReduction.olean" "$cache/CoreReduction.lean"
  echo "$key" > "$cache/key"
}
