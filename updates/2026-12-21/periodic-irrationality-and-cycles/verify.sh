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
timeout 60s python3 -B experiments/certificates.py --check
support
build="$(mktemp -d "$root/.cache/verify.XXXXXX")"
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build:$LEAN_PATH"
modules=(Alternation AlgebraicWindows Periodic PolynomialValues CycleArithmetic Probe OutsidePrimes
  ExpansionLaw Ramification Binary Isometry Seventeen Joint CrtEngine Bound{0..2} Coupled Reduction)
timeout 30s python3 -B - "$root/proofs" "$build" "${modules[@]}" <<'PY'
from pathlib import Path
import re, sys
src, out = map(Path, sys.argv[1:3])
modules = sys.argv[3:]
assert set(modules) == {p.stem for p in src.glob("*.lean")}
names = []
sources = []
known = {"CoreReduction", "BaseCycles"}
for m in modules:
    stack = []
    code = (src / (m + ".lean")).read_text()
    assert not re.search(r"\b(sorry|admit|native_decide|axiom|sorryAx|unsafe|implemented_by)\b", code), m
    # Coalesce imports, preserving all declaration text and section boundaries.
    deps = re.findall(r"^import (\w+)$", code, re.M)
    assert deps and set(deps) <= known, (m, deps)
    known.add(m)
    if sources:
        code = code.replace("/-!", "/-")  # One module docstring per Lean file.
    sources.append(f"\n-- proofs/{m}.lean\n" + re.sub(r"^import \w+$", "", code, flags=re.M))
    for line in code.splitlines():
        if line.startswith("namespace "):
            stack.append(line.split()[1])
        if line.startswith("end "):
            assert stack.pop() == line.split()[1], line
        if match := re.match(r"^(?:theorem|lemma|def|abbrev)\s+(\S+)", line):
            names.append(".".join(stack + [match[1]]))
    assert not stack, m
assert len(names) == len(set(names)) and names
print(f"Source scan clean. Auditing {len(names)} declarations in {len(modules)} source files.")
(out / "AllProofs.lean").write_text("import BaseCycles\nimport CoreReduction\n" + "".join(sources))
(out / "names").write_text("\n".join(names))
(out / "Audit.lean").write_text(
    "import AllProofs\n"
    + "\n/-! # Local declarations and their dependencies -/\n"
    + "set_option pp.proofs false\n"
    + "".join(f"#check {n}\n#print axioms {n}\n" for n in names))
PY
# With a shared compiler lock, check the proof bodies together in one
# fresh module. An optional run checks each file's own imports separately.
if [[ "${VERIFY_SEPARATE:-0}" == 1 ]]; then
  for name in "${modules[@]}"; do
    echo "Compiling $name"
    check_lean --root="$root/proofs" -o "$build/$name.olean" "$root/proofs/$name.lean"
    echo "PASS $name"
  done
  printf 'import %s\n' "${modules[@]}" > "$build/AllProofs.lean"
fi
echo "Compiling AllProofs with warningAsError"
sha256sum proofs/*.lean
check_lean --root="$build" -o "$build/AllProofs.olean" "$build/AllProofs.lean"
echo "PASS AllProofs"
check_lean --root="$build" "$build/Audit.lean" | tee "$build/audit"
timeout 30s python3 -B - "$build" <<'PY'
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
