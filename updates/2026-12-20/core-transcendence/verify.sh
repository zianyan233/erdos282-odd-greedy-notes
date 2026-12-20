#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
root="$(cd "$(dirname "$0")" && pwd)"
project=$FORMAL_CONJECTURES_DIR
pin=9097e2f90e66d2f6244209cb1c07f7120d17ec53
target=FormalConjectures/ErdosProblems/282.lean
cd "$project"
test "$(git rev-parse HEAD)" = "$pin"
git show "$pin:$target" | cmp - "$target"
echo "Upstream $pin"
sha256sum "$target"
build="$(mktemp -d "$root/proofs/.verify.XXXXXX")"
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build:$root/ref-synthesis-odd/.lean"
check_lean() {
    flock /tmp/math-sprint-lean-build.lock lake env lean -DwarningAsError=true -s 131072 "$@"
}
modules=(Sieve Graph Certificate{1..6} Ceiling Period Dyadic Spread Series Waves Divisor Auxiliary Exclusion
    Wide Pass{1..6} Curves BranchCount Growth Expansion Norm CriticalValues Global Triple UnitWindows)
for name in "${modules[@]}"; do
    echo "Compiling $name"
    check_lean --root="$root/proofs" -o "$build/$name.olean" "$root/proofs/$name.lean"
    echo "PASS $name"
done
python3 -B - "$root/proofs" "$build" "${modules[@]}" <<'PY'
from pathlib import Path
import re, sys
src, out = map(Path, sys.argv[1:3])
modules = sys.argv[3:]
assert set(modules) == {p.stem for p in src.glob("*.lean")}
names = []
for m in modules:
    stack = []
    code = (src / (m + ".lean")).read_text()
    assert not re.search(r"\b(sorry|admit|native_decide|axiom)\b", code), m
    for line in code.splitlines():
        if line.startswith("namespace "):
            stack.append(line.split()[1])
        if line.startswith("end "):
            assert stack.pop() == line.split()[1], line
        if match := re.match(r"^(?:theorem|lemma)\s+(\S+)", line):
            names.append(".".join(stack + [match[1]]))
    assert not stack, m
assert len(names) == len(set(names)) and names
print(f"Source scan clean. Checking types and axiom dependencies of {len(names)} declarations.")
(out / "names").write_text("\n".join(names))
(out / "Audit.lean").write_text(
    "".join(f"import {m}\n" for m in modules)
    + "\n/-! # Local declarations and their axiom dependencies -/\n"
    + "set_option pp.proofs false\n"
    + "".join(f"#check {n}\n#print axioms {n}\n" for n in names))
PY
check_lean --root="$build" "$build/Audit.lean" | tee "$build/audit"
python3 -B - "$build" <<'PY'
from pathlib import Path
import re, sys
out = Path(sys.argv[1])
names = set((out / "names").read_text().splitlines())
report = (out / "audit").read_text()
found = set()
used = set()
for name, deps in re.findall(r"'([^'\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", report):
    found.add(name)
    used.update(a.strip() for a in deps.split(",") if a.strip())
assert found == names, names ^ found
assert used <= {"propext", "Classical.choice", "Quot.sound"}, used
print(f"PASS {len(names)} declarations. Axiom union {sorted(used)}")
PY
