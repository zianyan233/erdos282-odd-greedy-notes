"""Generate the Lean audit from all named local declarations and validate its output."""

from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parents[1]
build = Path(sys.argv[1])
scanned = set()
theorems = set()
modules = []
for file in sorted((root / "lean").glob("*.lean")):
    modules.append(file.stem)
    code = file.read_text()
    bad = re.search(
        r"\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|implemented_by|extern)\b",
        code,
    )
    if bad:
        raise SystemExit(f"Forbidden token {bad[0]} in {file}")
    assert code.count("namespace OddGreedy.Descent") == 1
    for kind, name in re.findall(
        r"^(theorem|lemma|def|structure|instance|abbrev|inductive)\s+(\S+)", code, re.M
    ):
        full = "OddGreedy.Descent." + name
        assert full not in scanned and not name.startswith("(")
        scanned.add(full)
        if kind in ("theorem", "lemma"):
            theorems.add(full)
if sys.argv[2] == "make":
    print(f"Clean source scan for {len(modules)} proof modules")
    header = "".join(f"import {m}\n" for m in modules)
    header += "\n/-! Local theorem signatures and axiom dependencies. -/\n"
    body = "".join(f"#check @{x}\n#print axioms {x}\n" for x in sorted(scanned))
    (build / "Audit.lean").write_text(header + body)
    (build / "modules").write_text("\n".join(modules))
else:
    obj = (build / "audit.log").read_text()
    reports = re.findall(
        r"'([^'\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
        obj,
    )
    found = {x for x, _ in reports}
    assert found == scanned and len(reports) == len(scanned), found ^ scanned
    used = {d.strip() for _, deps in reports for d in deps.split(",") if d.strip()}
    assert used <= {"Classical.choice", "propext", "Quot.sound"}, used
    print(
        f"Checked {len(scanned)} named declarations including {len(theorems)} theorems and lemmas"
    )
    print(f"Axiom union {sorted(used)}")
