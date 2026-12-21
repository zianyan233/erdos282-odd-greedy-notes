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
cache="$root/.lean"
mkdir -p "$cache"
build="$(mktemp -d "$cache/audit.XXXXXXXX")"
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$cache:$root/ref-core-odd/.lean:$root/ref-synthesis-odd/.lean"
check_lean() {
    flock /tmp/math-sprint-lean-build.lock lake env lean -DwarningAsError=true -s 131072 "$@"
}
# The reference normally removes its temporary objects. Build the missing
# dependencies locally. The two legacy interfaces are proved from the new DAG.
base=(Sieve Graph Wide Period Dyadic Spread Series Waves Divisor Auxiliary
      Curves BranchCount Growth Expansion Norm CriticalValues Global)
modules=(Box42 Segments42 PhaseSupport WheelTail Refine42_{1..8}
         Certificate6 Pass6 PrimeSupport Classification RoundThree)
order=("${base[@]}" Box42 Segments42 PhaseSupport WheelTail Refine42_{1..8}
       Certificate6 Pass6 Ceiling Exclusion Triple PrimeSupport Classification RoundThree)
# Reuse a checked object only if sources, direct imports and the object
# itself match its recorded hashes. REBUILD=1 requests all fresh objects.
seed="$(sha256sum lean-toolchain "$target" "$root/ref-synthesis-odd/.lean/IntersectionDecode.olean")"
for name in "${order[@]}"; do
    src="$root/proofs"
    if [[ ! -f "$src/$name.lean" ]]; then src="$root/ref-core-odd/proofs"; fi
    file="$src/$name.lean"
    obj="$cache/$name.olean"
    stamp="$cache/$name.checked"
    key="$(
        {
            echo "$seed"
            sha256sum "$file"
            while read -r dep; do
                if [[ "$dep" != "IntersectionDecode" ]]; then
                    cat "$cache/$dep.checked"
                fi
            done < <(awk '/^import / {print $2}' "$file")
        } | sha256sum | cut -d' ' -f1
    )"
    if [[ "${REBUILD:-0}" != 1 && -s "$obj" && -s "$stamp" ]] &&
        [[ "$(cat "$stamp")" = "$key $(sha256sum "$obj")" ]]; then
        echo "PASS $name (checked cache)"
        continue
    fi
    echo "Compiling $name"
    check_lean --root="$src" -o "$cache/$name.olean" "$file"
    echo "$key $(sha256sum "$obj")" > "$stamp"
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
        match = re.match(r"^(?:theorem|lemma)\s+(\S+)", line)
        if match:
            names.append(".".join(stack + [match[1]]))
    assert not stack, m
assert len(names) == len(set(names)) and names
print(f"Source scan clean for {len(modules)} local modules.")
print(f"Checking types and axiom dependencies of all {len(names)} local theorems and lemmas.")
(out / "names").write_text("\n".join(names))
(out / "Audit.lean").write_text(
    "import RoundThree\n\n/-! Check the types and axiom dependencies of all local proofs. -/\n"
    "set_option pp.proofs false\n"
    + "".join(f"#check {n}\n#print axioms {n}\n" for n in names))
PY
check_lean --root="$build" "$build/Audit.lean" | tee "$build/report"
python3 -B - "$build" <<'PY'
from pathlib import Path
import re, sys
out = Path(sys.argv[1])
names = set((out / "names").read_text().splitlines())
report = (out / "report").read_text()
found, used = set(), set()
for name, deps in re.findall(r"'([^'\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", report):
    found.add(name)
    used.update(a.strip() for a in deps.split(",") if a.strip())
assert found == names, names ^ found
assert used <= {"propext", "Classical.choice", "Quot.sound"}, used
print(f"PASS {len(names)} declarations. Axiom union {sorted(used)}")
PY
