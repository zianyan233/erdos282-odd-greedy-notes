#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
cd $FORMAL_CONJECTURES_DIR
printf 'Upstream commit '
git rev-parse HEAD
flock /tmp/math-sprint-lean-build.lock lake env lean --version
for name in r2_integral r2_barrier r2_mass
do
  sourcefile="$here/$name.lean"
  if grep -nE '\b(sorry|admit|axiom|native_decide|unsafe)\b' "$sourcefile"; then
    echo 'Disallowed token in proof file'
    exit 1
  fi
  printf '+ flock /tmp/math-sprint-lean-build.lock lake env lean %s\n' "$sourcefile"
  output=$(flock /tmp/math-sprint-lean-build.lock lake env lean "$sourcefile" 2>&1) ||
    { printf '%s\n' "$output"; exit 1; }
  printf '%s\n' "$output"
  python3 - "$output" "$sourcefile" <<'PY'
import sys,re
output,source = sys.argv[1:]
names = re.findall(r'^#print axioms (\S+)',open(source).read(),re.M)
assert names
for name in names:
    m = re.search(r"'"+re.escape(name)+r"' depends on axioms:\s*\[([^]]*)\]",output)
    assert m and set(re.split(r',\s*',m[1])) <= {"propext","Classical.choice","Quot.sound"}, name
print("Standard axiom checks passed for", len(names), "declarations.")
PY
done
