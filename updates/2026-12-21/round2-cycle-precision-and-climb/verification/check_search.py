#!/usr/bin/env python3
"""Compare the last count in each run to the table in the notes."""
import re
from pathlib import Path

here = Path(__file__).resolve().parent
runs = {}
for line in (here / 'search.log').read_text().splitlines():
    if line.startswith('height'):
        key = line.split('= ')[1]
        runs[key] = None
    else:
        m = re.fullmatch(r'(\d+) .* completed (\d+) critical (\d+) odd (\d+) all (\d+)',line)
        if not m:
            raise SystemExit('Inspect the search output: ' + line)
        if m[1] == key.split()[0]:
            runs[key] = [int(x) for x in m.groups()[1:]]
if len(runs) != 6 or any(x is None for x in runs.values()):
    raise SystemExit('Missing search output')
table = (here / 'README.md').read_text()
for key, counts in runs.items():
    row = '| ' + key + ' | ' + ' | '.join(f'{x:,}' for x in counts) + ' |'
    if row not in table:
        raise SystemExit('Expected row: ' + row)
print('PASS. The six final search counts agree with the table.')
