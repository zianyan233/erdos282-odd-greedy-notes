"""Exact obstruction on triples of positive jumps in a forced increasing run.

See THEORY_REPORT_R2.md. A vertex is (a,b) in jumps t*a^2,t*b^2.
Enumerate both signs by integer square root, then topologically sort after
removing constant self-loops. A residue filter only speeds enumeration.
"""
from collections import Counter, defaultdict, deque
from functools import lru_cache
from math import isqrt
import sys

MOD = 3*5*7*11
SQUARES = {x*x % MOD for x in range(MOD)}

def check_fourth():
    # (441,81,63,7) is forbidden by a third inversion at the middle value zero.
    z,w,u,v = (i*i for i in (441,81,63,7))
    assert u*v == 441**2
    assert u*u + 4*(w+u)*441 == 5859**2
    vals = [(u+sgn*5859)//2 for sgn in (1,-1)]
    assert vals == [4914,-945]
    fail = [u*u-4*(w+u)*441] + [(u+w)**2-4*(z+w+u)*x for x in vals]
    assert all(pow(x,20,41)==40 for x in fail)
    # Direct cross-check with the summed quadratic equations modulo 41.
    live = {-v % 41}
    S = 0
    for jump in (u,w,z):
        live = {x for x in range(41) if any(
                (x*(x-S)+(S+jump)*y)%41==0 for y in live)}
        S += jump
    assert not live
    print('Extra inverse test, discriminants', fail, 'all nonsquares mod 41.')
    cycle = [441,81,63,7,147,147,441]
    for i,u0 in enumerate(cycle):
        a,b,c=u0,cycle[(i+1)%7],cycle[(i+2)%7]
        assert any(n>=0 and isqrt(n)**2==n for n in
                   (b**4 + s*4*b*c*(a*a+b*b) for s in (-1,1)))
    print('A nonconstant closed walk passes all tests on triples:', cycle)

def graph(bound):
    @lru_cache(None)
    def possible(x, y):
        return [c for c in range(1,bound+1,2)
                if (x+y*c)%MOD in SQUARES or (x-y*c)%MOD in SQUARES]
    adj = defaultdict(list)
    indeg = Counter()
    count = loops = 0
    edges = set()
    for b in range(1,bound+1,2):
        x = b**4
        for a in range(1,bound+1,2):
            y = 4*b*(a*a+b*b)
            for c in possible(x%MOD, y%MOD):
                m,n = x+y*c, x-y*c
                if isqrt(m)**2 != m and (n<0 or isqrt(n)**2 != n):
                    continue
                count += 1
                if a==b==c:
                    loops += 1
                    continue
                # Split (81,63) by whether the preceding letter was 441.
                edges.add((a,b,c))
                for state in ([0,1] if (a,b)==(81,63) else [0]):
                    if state and c==7:
                        continue
                    dst = (b,c,int((a,b,c)==(441,81,63)))
                    src = (a,b,state)
                    adj[src].append(dst)
                    indeg[dst] += 1
                    indeg[src] += 0
    assert loops == (bound+1)//2
    todo = deque(v for v in indeg if not indeg[v])
    length = Counter()
    visited = 0
    while todo:
        v = todo.popleft()
        visited += 1
        for w in adj[v]:
            length[w] = max(length[w], length[v]+1)
            indeg[w] -= 1
            if not indeg[w]:
                todo.append(w)
    assert visited == len(indeg), [v for v in indeg if indeg[v]][:30]
    print(f"B={bound}, J≤{(bound+2)**2-1}: {count} edges, {loops} loops, "
          f"{visited} vertices incident to non-loop edges. "
          f"Longest path without loops = {max(length.values(),default=0)}.")
    return edges
def small_check():
    B = 39
    explicit = set()
    for a in range(1,B+1,2):
        for b in range(1,B+1,2):
            for c in range(1,B+1,2):
                for sign in (-1,1):
                    n = b**4 + sign*4*(a*a+b*b)*b*c
                    if n >= 0 and isqrt(n)**2 == n and not a==b==c:
                        explicit.add((a,b,c))
    assert graph(B)==explicit

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    check_fourth()
    small_check()
    B = int(sys.argv[1]) if len(sys.argv)>1 else 999
    assert B>=1 and B%2
    graph(B)
