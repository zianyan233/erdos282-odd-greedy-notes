#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
export root="$(cd "$(dirname "$0")" && pwd)"
project=$FORMAL_CONJECTURES_DIR
pin=9097e2f90e66d2f6244209cb1c07f7120d17ec53
target=FormalConjectures/ErdosProblems/282.lean

cd "$project"
test "$(git rev-parse HEAD)" = "$pin"
git show "$pin:$target" | cmp - "$target"
echo "Upstream pin verified: $pin"
sha256sum "$target"

if grep -nE '\b(sorry|admit|native_decide|sorryAx|axiom|unsafe|implemented_by)\b' "$root"/proofs/*.lean; then
  echo "ERROR: Forbidden token detected in proofs/*.lean"
  exit 1
fi
echo "PASS: Forbidden-token scan clean across proofs/*.lean"

echo "=== Running Python identity & slice density verifications ==="
timeout 90 python3 "$root/experiments/verify_identities.py"
timeout 90 python3 "$root/experiments/verify_all_slices.py"

export build="$(mktemp -d "$root/proofs/.verify.XXXXXX")"
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build:$root/.build_cache:$root/ref-synthesis-odd/.lean"

modules=(GlobalWaveTranscendence UpstreamDirectSlices)

python3 -B - "$root/proofs" "$build" "${modules[@]}" <<'PY'
from pathlib import Path
import re, sys

src, out = map(Path, sys.argv[1:3])
modules = sys.argv[3:]
assert set(modules) == {p.stem for p in src.glob("*.lean")}, (
    set(modules), {p.stem for p in src.glob("*.lean")}
)
names = []
for m in modules:
    stack = []
    code = (src / (m + ".lean")).read_text()
    assert not re.search(
        r"\b(sorry|admit|native_decide|sorryAx|axiom|unsafe|implemented_by)\b", code
    ), m
    for line in code.splitlines():
        if line.startswith("namespace "):
            stack.append(line.split()[1])
        if line.startswith("end "):
            assert stack.pop() == line.split()[1], line
        if match := re.match(r"^(?:theorem|lemma)\s+(\S+)", line):
            names.append(".".join(stack + [match[1]]))
    assert not stack, (m, stack)
assert len(names) == len(set(names)) and names
print(f"Prepared Audit.lean for {len(names)} public theorems/lemmas.")
(out / "names").write_text("\n".join(names))
(out / "Audit.lean").write_text(
    "".join(f"import {m}\n" for m in modules)
    + "\n/-! # Type and dependency audit for Direct Upstream Slices and Global Wave Transcendence -/\n"
    + "set_option pp.proofs false\n"
    + "".join(f"#check @{n}\n#print axioms {n}\n" for n in names)
)
PY

flock /tmp/math-sprint-lean-build.lock bash -c '
  rc=0
  for name in GlobalWaveTranscendence UpstreamDirectSlices; do
    echo "Compiling $name.lean..."
    if lake env lean -DwarningAsError=true -s 131072 --root="$root/proofs" -o "$build/$name.olean" "$root/proofs/$name.lean"; then
      echo "PASS $name"
    else
      echo "FAIL $name"
      rc=1
    fi
  done
  if [ "$rc" -ne 0 ]; then
    exit "$rc"
  fi
  echo "Running Audit.lean..."
  lake env lean -DwarningAsError=true -s 131072 --root="$build" "$build/Audit.lean" | tee "$build/audit"
'

python3 -B - "$build" <<'PY'
from pathlib import Path
import re, sys

out = Path(sys.argv[1])
names = set((out / "names").read_text().splitlines())
report = (out / "audit").read_text()
found = set()
used = set()
for name, deps in re.findall(
    r"'([^'\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
    report,
):
    found.add(name)
    used.update(a.strip() for a in deps.split(",") if a.strip())
assert found == names, f"Mismatch: {names ^ found}"
assert used <= {"propext", "Classical.choice", "Quot.sound"}, f"Forbidden axioms: {used}"
print(f"ALL {len(names)} DECLARATIONS VERIFIED CLEANLY. Axiom union: {sorted(used)}")
PY
