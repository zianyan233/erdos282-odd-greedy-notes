#!/usr/bin/env python3
"""Check all local declaration names, banned tokens, and Lean's dependency reports."""
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parent.parent
order = "Branch Precision Characters Climb Spacing Alternative Stock Count Pairs Valleys PrimeBands Observe".split()
prefix = 'OddGreedy.PowerTest.Signal.'
path = root / 'lean' / 'Audit.lean'
bad = re.compile(r'\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|implemented_by|extern)\b')
names = []
proofs = 0
lines = ['import Observe', '', '/-! Named results and transitive dependency reports for all local declarations. -/', '']
main = ['read_iff_at', 'mismatch', 'lag_prime', 'observe_42', 'climb_prime', 'high_products',
        'square_gap', 'stock_lower', 'composite_bound', 'prime_alternative', 'cubic_or_prime',
        'bounded_of_no_prime_rise']
for key in main:
    lines.append('#check ' + prefix + key)
for module in order:
    f = root / 'lean' / (module + '.lean')
    src = f.read_text()
    lines += ['', '-- ' + module]
    for kind, name in re.findall(r'^(theorem|lemma|def|instance) (\w+)\b', src, re.M):
        names.append(prefix + name)
        proofs += kind in ('theorem', 'lemma')
        lines.append('#print axioms ' + prefix + name)
contents = '\n'.join(lines) + '\n'
if sys.argv[1] == 'generate':
    path.write_text(contents)
if path.read_text() != contents or len(names) != len(set(names)):
    raise SystemExit('audit declaration list is stale')
if {f.stem for f in path.parent.glob('*.lean')} != set(order + ['Audit']):
    raise SystemExit('unexpected set of Lean sources')
for f in path.parent.glob('*.lean'):
    match = bad.search(f.read_text())
    if match:
        raise SystemExit(f'forbidden token in {f}: {match.group()}')
if sys.argv[1] == 'check':
    data = Path(sys.argv[2]).read_text()
    if re.search(r'sorryAx|warning:|error:', data):
        raise SystemExit('unexpected diagnostic or proof dependency')
    reports = re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",data)
    found = [name for name, _ in reports]
    if sorted(found) != sorted(names):
        raise SystemExit(f'missing={set(names)-set(found)}, extra={set(found)-set(names)}, count={len(found)}')
    deps = {s.strip() for _, values in reports for s in values.split(',') if s.strip()}
    if deps - {'propext','Classical.choice','Quot.sound'}:
        raise SystemExit(f'unexpected dependencies {deps}')
    print('PASS. Dependencies in all reports:', ', '.join(sorted(deps)))
print(f'PASS. {len(order)} modules, {len(names)} named declarations including {proofs} lemmas/theorems. Source scan clean.')
