#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
up=$FORMAL_CONJECTURES_DIR
ref=FormalConjectures/ErdosProblems/282.lean
expected=9097e2f90e66d2f6244209cb1c07f7120d17ec53
tmp=$(mktemp -d /tmp/d282-r2-verify-XXXXXXXX)
trap 'rm -rf -- "$tmp"' EXIT
echo 'Erdos 282 partial results, Lab D, Round 2'
date -u '+%F %T UTC'
commit=$(git -C "$up" rev-parse HEAD)
echo "upstream $commit"
test "$commit" = "$expected"
git -C "$up" diff --exit-code "$commit" -- "$ref"
sha256sum "$up/$ref"
cat "$up/lean-toolchain"
(cd "$up" && flock /tmp/math-sprint-lean-build.lock lake env lean --version)
python3 --version
python3 -c 'import sympy; print("sympy", sympy.__version__)'
echo 'Checking exact Python transcripts'
for file in experiments_r2/*.py; do
    sha256sum "$file" "${file%.py}.txt"
    echo "+ python3 $file"
    python3 "$file" | tee "$tmp/out"
    diff -u "${file%.py}.txt" "$tmp/out"
    echo 'PASS exact transcript'
done

echo 'Source hashes and count of new named proofs'
sha256sum proofs/{Recycling,Markov,Shadows}.lean r2/*.lean verify_r2.sh
grep -cE '^(private )?(theorem|lemma) ' r2/*.lean
python3 - <<'PYCOUNT'
from pathlib import Path
import re
s = [p.read_text() for p in sorted(Path("r2").glob("*.lean"))]
print("Round 2 declarations",sum(len(re.findall(r'^(?:private )?(?:theorem|lemma)\s+', text, re.M)) for text in s))
PYCOUNT
echo 'Each Lean source is the byte concatenation listed here plus #check and #print axioms.'
echo 'Combined = Recycling + Audit + Inert + Spread + NoPower + Gate + Half'
cat proofs/Recycling.lean r2/{Audit,Inert,Spread,NoPower,Gate,Half}.lean > "$tmp/Combined.lean"
echo 'FourTerms = Markov + Four'
cat proofs/Markov.lean r2/Four.lean > "$tmp/FourTerms.lean"
echo 'Support = Shadows + Support'
cat proofs/Shadows.lean r2/Support.lean > "$tmp/Support.lean"
mkdir "$tmp/audited"
echo 'The two #check commands inspect target types only.'
echo 'All checks run serially under flock /tmp/math-sprint-lean-build.lock.'
for source in "$tmp"/{Combined,FourTerms,Support}.lean; do
    file="$tmp/audited/$(basename "$source")"
    echo "Checking $source"
    sha256sum "$source"
    if grep -Enw 'sorry|admit|axiom|native_decide|sorryAx|unsafe|implemented_by|extern' "$source"; then
        echo "Disallowed declaration or tactic in $source"
        exit 1
    fi
    python3 - "$source" "$file" <<'PY'
from pathlib import Path
import re, sys
src, dest = map(Path,sys.argv[1:])
text = src.read_text()
decls = []
extra = []
for line in text.splitlines():
    if line.startswith("namespace "):
        namespace = line.split()[1]
    m = re.match(r'^(?:private )?(?:theorem|lemma)\s+(\S+)', line)
    if m:
        decls.append(namespace+"."+m[1])
if src.name == "Combined.lean":
    extra.extend(["#check type_of% @Erdos282.erdos_282",
                  "#check type_of% @Erdos282.erdos_282.variants.sq"])
extra.extend("#print axioms "+name for name in decls)
dest.write_text(text+"\n"+"\n".join(extra)+"\n")
assert dest.read_bytes().startswith(src.read_bytes())
assert len(decls) == len(set(decls))
print("Named theorem and lemma audits", len(decls))
dest.with_suffix('.names').write_text("\n".join(decls)+"\n")
PY
    echo "+ (cd $up && flock /tmp/math-sprint-lean-build.lock lake env lean $file)"
    (cd "$up" && flock /tmp/math-sprint-lean-build.lock lake env lean "$file") | tee "$tmp/audit"
    python3 - "$tmp/audit" "${file%.lean}.names" <<'PY'
from pathlib import Path
import re, sys
audit = Path(sys.argv[1]).read_text()
names = Path(sys.argv[2]).read_text().splitlines()
assert not re.search(r"warning:|error:|sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler",audit), "review failed"
matches = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", audit)
for name,axioms in matches:
    assert {a.strip() for a in axioms.split(",")} <= {"propext","Classical.choice","Quot.sound"}, (name,axioms)
passed = {name for name,_ in matches} | set(re.findall(r"'([^']+)' does not depend on any axioms",audit))
passed = {re.sub(r"^_private\.[^.]+\.\d+\.", "", name) for name in passed}
missing = set(names)-passed
assert not missing, ("missing axiom checks",missing)
print("PASS Lean and standard-axiom audit",len(names))
PY
done
echo "Total audited declarations $(cat "$tmp"/audited/*.names | wc -l)"
echo "PASS partial results only. No OMA.solution or OMA.disproof."
