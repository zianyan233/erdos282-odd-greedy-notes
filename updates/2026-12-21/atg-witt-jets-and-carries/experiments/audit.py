"""Audit all local declarations and the imported interfaces of the reduction."""
import re
import sys
from pathlib import Path

def prepare(cache, modules):
    assert set(modules)=={p.stem for p in Path('proofs').glob('*.lean')}
    names=[]
    for module in modules:
        text=(Path('proofs')/(module+'.lean')).read_text()
        assert not re.search(r'\b(sorry|admit|native_decide|axiom|sorryAx|unsafe|implemented_by)\b',text),module
        stack=[]
        for line in text.splitlines():
            if line.startswith('namespace '):
                stack.append(line.split()[1])
            if line.startswith('end '):
                assert stack.pop()==line.split()[1]
            m=re.match(r'^(?:noncomputable )?(?:theorem|lemma|def|abbrev|structure)\s+(\S+)',line)
            if m:
                names.append('.'.join(stack+[m[1]]))
        assert not stack,module
    print('PASS source scan for',len(modules),'modules and',len(names),'local declarations')
    names.extend(['OddGreedy.PowerTest.unrestricted_round_three_support',
        'OddGreedy.GlobalWave.test_wave_center_residual_transcendental',
        'OddGreedy.DirectSlices.erdos_282_two_div_odd_slice',
        'OddGreedy.DirectSlices.erdos_282_three_div_odd_slice',
        'OddGreedy.DirectSlices.erdos_282_four_div_four_step_slice'])
    assert len(set(names))==len(names)
    (cache/'names').write_text('\n'.join(names))
    (cache/'Audit.lean').write_text(''.join(f'import {m}\n' for m in modules)+
        '\n/-! # Kernel dependency audit -/\nset_option pp.proofs false\n'+
        ''.join(f'#check @{n}\n#print axioms {n}\n' for n in names))

def check(cache):
    want=set((cache/'names').read_text().splitlines())
    text=(cache/'report').read_text()
    names=set()
    axioms=set()
    for n,deps in re.findall(r"'([^'\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",text):
        names.add(n)
        axioms.update(d.strip() for d in deps.split(',') if d.strip())
    assert names==want,want^names
    assert axioms<={'propext','Classical.choice','Quot.sound'},axioms
    print('PASS',len(names),'declarations. Axiom union',sorted(axioms))
    print('PASS verification complete')

if __name__=='__main__':
    assert __debug__
    if sys.argv[1]=='prepare':
        prepare(Path(sys.argv[2]),sys.argv[3:])
    else:
        check(Path(sys.argv[2]))
