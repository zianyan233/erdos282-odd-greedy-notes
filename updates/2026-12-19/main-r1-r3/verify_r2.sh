#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
python3 -u - <<'PY'
import hashlib, os, re, subprocess, sys
from datetime import datetime, timezone
from pathlib import Path
from tempfile import TemporaryDirectory
from concurrent.futures import ThreadPoolExecutor
import scipy

here = Path.cwd()
formal = Path('$FORMAL_CONJECTURES_DIR')
target = Path('FormalConjectures/ErdosProblems/282.lean')
repo = here/'repo-latest'
lock = ['flock', '/tmp/math-sprint-lean-build.lock', 'lake', 'env', 'lean']
assert __debug__
print('Erdos 282 Round 2 verification', datetime.now(timezone.utc).isoformat())
print('Python', sys.version.split()[0], 'SciPy', scipy.__version__)
for base, ref in [(repo, 'e18ab15ef6c7294182db75e429f4eb4dc1375c1f'),
                  (formal, '9097e2f90e66d2f6244209cb1c07f7120d17ec53')]:
    head = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=base, text=True).strip()
    print(base, head)
    assert head == ref
assert subprocess.check_output(['git','show','HEAD:'+str(target)],cwd=formal) == (formal/target).read_bytes()
subprocess.run(['git','diff','--exit-code','HEAD','--','lean/forced_word.lean','lean/growth_core.lean','verification/experiments'],cwd=repo,check=True)
print('Upstream target file agrees with the pin. Only the type of the open theorem is inspected.')
print('Working tree changes in upstream build configuration, if any')
subprocess.run(['git','status','--porcelain','--','lakefile.toml','lean-toolchain','lake-manifest.json'],cwd=formal,check=True)
print(' '.join(lock), '--version')
subprocess.run(lock+['--version'],cwd=formal,check=True)

def digest(p):
    print(hashlib.sha256(p.read_bytes()).hexdigest(), p.name)

def computations():
    output = []
    for path in [*sorted(Path('experiments').glob('*.py')),
                 Path('repo-latest/verification/experiments/r2_critic_graph.py')]:
        proc = subprocess.run([sys.executable, str(path)], text=True, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT)
        output.append((path, proc.stdout, proc.returncode))
    return output

with TemporaryDirectory(prefix='odd282-check-') as tmp, ThreadPoolExecutor(max_workers=1) as pool:
    calc = pool.submit(computations)
    work = Path(tmp)
    source = repo/'lean/forced_word.lean'
    lines = source.read_text().splitlines(keepends=True)
    ranges = [(14,16),(91,119),(402,721),(744,744)]
    bridge = work/'FreshBridge.lean'
    bridge.write_text(lines[0] + '/-! The fresh-step reduction from forced_word.lean by @zianyan233 and contributors. -/\n' +
                      ''.join(''.join(lines[i-1:j]) for i,j in ranges) +
                      '\n' + ''.join('#print axioms OddGreedy.Forced.'+s+'\n' for s in ['ready_inf','tail_info','two_inf']))
    print('FreshBridge uses lines 1, 14-16, 91-119, 402-721, 744 of',source)
    digest(source)
    env = os.environ.copy()
    env['LEAN_PATH'] = str(work) + (os.pathsep + env['LEAN_PATH'] if env.get('LEAN_PATH') else '')
    order = ['Source','SourceGrowth','Aggregate','SourceSquares','Crossing','FreshBridge','UpstreamSource',
             'Split','SourceFourier','Intersection','IntersectionMoment','IntersectionCritical',
             'Rotation','R2Gain','R2Budget','growth_core','R2Gap','R2Upstream','R2Global','R2Cubic']
    assert {p.stem for p in Path('proofs').glob('*.lean')} == set(order)-{'FreshBridge','growth_core'}
    forbid = r'\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx)\b'
    allowed = {'propext','Classical.choice','Quot.sound'}
    checked = 0
    for name in order:
        src = bridge if name == 'FreshBridge' else here/'proofs'/(name+'.lean')
        if name == 'growth_core': src = repo/'lean/growth_core.lean'
        digest(src)
        body = src.read_text()
        assert not re.search(forbid, body), src
        expected = re.findall(r'^#print axioms\s+(\S+)',body,re.M)
        assert expected, name
        args = lock+['--root='+str(src.parent),'-o',str(work/(name+'.olean')),str(src)]
        print('$', ' '.join(args))
        proc = subprocess.run(args,cwd=formal,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        print(proc.stdout,end='')
        proc.check_returncode()
        assert 'sorryAx' not in proc.stdout
        found = re.findall(r"'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",proc.stdout)
        assert len(found) == len(expected), (found,expected)
        for (decl,used),want in zip(found,expected,strict=True):
            assert decl == want or decl.endswith('.'+want), (decl,want)
            assert {s.strip() for s in used.split(',') if s.strip()} <= allowed, used
        checked += len(found)
    print('PASS Lean modules',len(order)-2,'plus FreshBridge and growth_core. Axiom reports',checked,
          'including 3 FreshBridge and 4 growth_core reports. Only standard axioms.')
    for path,output,code in calc.result():
        digest(path)
        print('$ python3',path)
        print(output,end='')
        assert code == 0, path
    print('PASS exact finite checks, new residue potential and prior ceiling-36 graph rerun')
print('PASS',datetime.now(timezone.utc).isoformat())
PY
