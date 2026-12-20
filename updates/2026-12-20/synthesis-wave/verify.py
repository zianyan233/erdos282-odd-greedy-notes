"""Rebuild the combined odd-greedy modules in a clean temporary directory."""
import hashlib
import json
import os
import re
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
UP = Path('$FORMAL_CONJECTURES_DIR')
TARGET = Path('FormalConjectures/ErdosProblems/282.lean')
PIN = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
MAIN = HERE / 'refs/main-odd'
REPO = MAIN / 'repo-latest'
LABA = HERE / 'refs/lab-A/proofs'
LABD = HERE / 'refs/lab-D'
LOCK = ['flock', '/tmp/math-sprint-lean-build.lock', 'lake', 'env', 'lean']
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
BAD = re.compile(r'\b(sorry|admit|axiom|unsafe|native_decide|sorryAx|implemented_by|extern)\b')


def sha(data):
    return hashlib.sha256(data).hexdigest()


def inspect():
    assert __debug__, 'Assertions required for verification'
    print('Odd greedy synthesis', datetime.now(timezone.utc).isoformat())
    for repo, pin, target in [(UP, PIN, TARGET),
                              (REPO, 'e18ab15ef6c7294182db75e429f4eb4dc1375c1f',
                               Path('lean/forced_word.lean'))]:
        commit = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=repo, text=True).strip()
        print(repo, commit)
        assert commit == pin
        body = (repo / target).read_bytes()
        assert body == subprocess.check_output(['git', 'show', 'HEAD:' + str(target)], cwd=repo)
        print(sha(body), target)
    print('The upstream open theorem is inspected only for its type.')
    print('Existing build configuration differences')
    subprocess.run(['git', 'status', '--porcelain', '--', 'lakefile.toml', 'lean-toolchain',
                    'lake-manifest.json'], cwd=UP, check=True)
    print('$', ' '.join(LOCK + ['--version']))
    subprocess.run(LOCK + ['--version'], cwd=UP, check=True)


def read(path):
    data = path.read_bytes()
    print(sha(data), path.relative_to(HERE))
    return data.decode()


def dependencies():
    print('Original input SHA256 digests')
    # The complete forced-word module contains the same bridge as AuditR2.
    # Import it once to avoid duplicate declarations. Preserve OddAudit intact.
    result = {'FreshBridge': read(REPO / 'lean/forced_word.lean')}
    old = read(LABA / 'AuditR2.lean')
    assert old.count('\nnamespace OddAudit\n') == 1
    result['AuditR2'] = ('import FreshBridge\n'
                         '/-! OddAudit using the common fresh-tail bridge. -/\n'
                         'open Filter Erdos282\n' + old[old.index('namespace OddAudit\n'):])
    print('AuditR2 imports FreshBridge and retains the complete OddAudit namespace.')
    for name in ['AuditLocalR2', 'MobiusR2', 'UpstreamR2', 'HeightR2', 'BudgetR2']:
        result[name] = read(LABA / (name + '.lean'))
    result['Support'] = read(LABD / 'proofs/Shadows.lean') + read(LABD / 'r2/Support.lean')
    print('Support is the byte concatenation of Shadows and Support, as in lab-D.')
    for name in ['Source', 'SourceGrowth', 'Aggregate', 'SourceSquares', 'Crossing',
                 'R2Gain', 'R2Budget', 'UpstreamSource', 'Rotation', 'R3Pair',
                 'R3Reciprocity', 'R3Window', 'IntersectionCritical']:
        result[name] = read(MAIN / 'proofs' / (name + '.lean'))
    assert sha(result['R3Window'].encode()) == '29d323fbc57497215b2d92850290c82550c6d68d7d36bd0e0ca69f1fdff12266'
    for decl in ['center', 'small_next', 'small', 'tight']:
        key = 'private theorem ' + decl + ' {'
        assert result['R3Window'].count(key) == 1
        result['R3Window'] = result['R3Window'].replace(key, key.removeprefix('private '))
    print('R3Window exposes center, small_next, small and tight. All proof terms are unchanged.')
    # Also check the standalone input in proofs/ as its own compilation unit.
    # The common part has already been compiled through FreshBridge and AuditR2.
    standalone = read(HERE / 'proofs/MonotoneLogLog.lean')
    prefix, suffix = standalone.split('\nnamespace GeminiLogLog\n')
    assert old.startswith(prefix)
    result['BurnLogLog'] = ('import AuditR2\n/-! The supplied log-log lemmas on the shared trace. -/\n'
                            'open Filter Erdos282\nnamespace OddAudit\n'
                            'open OddGreedy.Forced\nnamespace GeminiLogLog\n'
                            + suffix + '\nend OddAudit\n')
    print('BurnLogLog preserves the complete GeminiLogLog namespace over the common bridge.')
    return result


def audit_body(src):
    namespace = []
    names = []
    for line in src.splitlines():
        if line.startswith('namespace '):
            namespace.append(line.split()[1])
        elif line.startswith('end ') and namespace and line.split()[1] == namespace[-1]:
            namespace.pop()
        match = re.match(r'^(?:@\[[^\]]+\]\s+)?(?:private )?(?:theorem|lemma)\s+(\S+)', line)
        if match:
            names.append('.'.join([*namespace, match[1]]))
    assert names and len(names) == len(set(names)), names
    reports = re.findall(r'^#print axioms\s+(\S+)', src, re.M)
    extra = [n for n in names if not any(n == r or n.endswith('.' + r) for r in reports)]
    return src + '\n' + ''.join('#print axioms ' + n + '\n' for n in extra), set(names)


def compile_one(work, name, src):
    assert not BAD.search(src), (name, BAD.search(src))
    body, expected = audit_body(src)
    target = work / (name + '.lean')
    obj = target.with_suffix('.olean')
    target.write_text(body)
    print('\nChecking', name, 'with axiom reports on', len(expected), 'named proofs')
    print(sha(target.read_bytes()), target.name, '(with additional #print axioms)')
    cmd = LOCK + ['--root=' + str(work), '-o', str(obj), str(target)]
    print('$', ' '.join(cmd))
    env = dict(os.environ, LEAN_PATH=str(work))
    proc = subprocess.run(cmd, cwd=UP, env=env, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(proc.stdout, end='')
    proc.check_returncode()
    assert not re.search(r'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler|error:', proc.stdout)
    assert target.read_text() == body
    matches = re.findall(r"'(\S+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                         proc.stdout)
    assert len(matches) == len(re.findall('^#print axioms ', body, re.M)), name
    passed = set()
    for decl, used in matches:
        assert {s.strip() for s in used.split(',') if s.strip()} <= ALLOWED, (decl, used)
        passed.add(re.sub(r'^_private\.[^.]+\.\d+\.', '', decl))
    assert expected <= passed, (name, sorted(expected - passed))
    print('PASS', name, len(expected), 'named proofs')
    return [sha(src.encode()), sha(obj.read_bytes()), len(expected)]


def verify(work, deps_only=False):
    inspect()
    pending = dependencies()
    external = len(pending)
    if not deps_only:
        for path in sorted((HERE / 'proofs').glob('*.lean')):
            assert path.stem not in pending
            pending[path.stem] = read(path)
    done = {}
    manifest = work / 'completed.json'
    cache = json.loads(manifest.read_text()) if manifest.exists() else {}
    while pending:
        for name, src in list(pending.items()):
            deps = re.findall(r'^import (\S+)', src, re.M)
            if any(d in pending for d in deps):
                continue
            assert all(d in done or d in ['Mathlib', 'FormalConjectures.ErdosProblems.«282»']
                       for d in deps), (name, deps)
            sig = [[d, done[d][1]] for d in deps if d in done]
            obj = work / (name + '.olean')
            if name in cache and cache[name][0] == sha(src.encode()) and cache[name][3] == sig \
                    and obj.is_file() and cache[name][1] == sha(obj.read_bytes()):
                done[name] = cache[name]
                print('Reusing verified input and object from this run', name, cache[name][:3])
            else:
                done[name] = compile_one(work, name, src) + [sig]
                cache[name] = done[name]
                manifest.write_text(json.dumps(cache))
            del pending[name]
            break
        else:
            raise RuntimeError(f'Circular imports in {pending.keys()}')
    for name in list(done)[external:]:
        assert done[name][0] == sha((HERE / 'proofs' / (name + '.lean')).read_bytes()), name
    print('PASS', external, 'dependency modules and', len(done)-external,
          'new modules with', sum(row[2] for row in done.values()), 'named theorem/lemma reports.')
    print('Only standard axioms.', datetime.now(timezone.utc).isoformat())


if __name__ == '__main__':
    assert len(sys.argv) == 1
    with TemporaryDirectory(prefix='odd282-synthesis-') as tmp:
        verify(Path(tmp))
