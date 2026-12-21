"""Exhaust b0 < 2^120 by split CRT. Uses Python integers plus uint64 interval indexing.

A surviving local class is necessary, never assumed sufficient. At regular
primes, join overlapping short orbit windows by an affine Taylor expansion.
The simple one-digit lifting algorithm is used independently on small cases.
"""
from collections import defaultdict
from itertools import product
from math import gcd, prod
import sys

import numpy as np
from residues import WORDS, lifts, probe

PLANS = {
    3: [(23,17),(5,26),(2,3),(3,3),(37,1)],
    4: [(37,16),(2,40),(3,12),(5,2),(7,1)],
}
LIMIT = 1 << 120
GRID = 1 << 64

def regular_cover(w,p,e,phase=0):
    """Yield all needed residues. Only use on odd primes with unit slopes."""
    if e <= 4:
        yield from list(lifts(w,p,e,phase,48))[-1][1]
        return
    # The prefix has h digits. Consume k at the left, leaving h-k >= e-h
    # known in the overlap. Each increasing precision is a power of p.
    k, steps = 0, 0
    while k < e//3:
        k += valuation(w[(phase+steps)%8],p)
        steps += 1
    h = (e+k+1)//2
    assert 0 < k < h < e and h-k >= e-h
    H, M, D = p**h, p**(h-k), p**(e-h)
    by_low = defaultdict(list)
    for z in regular_cover(w,p,e-k,(phase+steps)%8):
        by_low[z%M].append(z//M)
    for x in regular_cover(w,p,h,phase):
        y, J, m = x, 1, p**e
        for i in range(phase, phase+steps):
            a, c = w[i%8], w[(i+1)%8]
            d = gcd(a,m)
            assert y%p and (y+c)%d == 0 and (2*y+c)%p
            m //= d
            inv = pow(a//d,-1,m)
            J = J*(2*y+c)*inv % D
            y = y*((y+c)//d)*inv % m
        # A change H*j at entry becomes M*(J*j mod D) at the join.
        # Quadratic terms vanish since the remaining known digits >= e-h.
        assert m == M*D
        invJ = pow(J,-1,D)
        high = y//M
        for q in by_low[y%M]:
            yield x + H*((q-high)*invJ % D)

def valuation(a,p):
    n=0
    while a%p==0:
        a//=p
        n+=1
    return n

def validate():
    for r,p,e in [(3,23,7),(3,5,10),(4,37,6)]:
        w=WORDS[r]
        fast=sorted(regular_cover(w,p,e))
        slow=sorted(list(lifts(w,p,e,length=96))[-1][1])
        assert fast==slow
        print('cross-check',r,p,e,len(fast))
    # Compare modular endpoint handling, including wraparound.
    for start in [0,1,GRID-17,GRID-1]:
        table=np.array([0,1,4,GRID-1],dtype=np.uint64)
        hits=list(pairs(table,np.array([start],dtype=np.uint64),6))
        assert sorted(hits)==[(i,0) for i,x in enumerate(table) if (int(x)+start)%GRID<=6]

def pairs(sorted_left,right,width):
    """All (i,j) with (left[i]+right[j]) mod GRID in [0,width]."""
    low=-right
    high=low+np.uint64(width)
    begin=np.searchsorted(sorted_left,low)
    end=np.searchsorted(sorted_left,high,side='right')
    for j in np.flatnonzero((begin!=end)|(high<low)).tolist():
        if high[j]<low[j]:
            for i in range(int(begin[j]),len(sorted_left)):
                yield i,j
            for i in range(int(end[j])):
                yield i,j
        else:
            for i in range(int(begin[j]),int(end[j])):
                yield i,j

def search(r):
    w=WORDS[r]
    plan=PLANS[r]
    mods=[p**e for p,e in plan]
    N=prod(mods)
    assert N>LIMIT
    print('cycle',r,'modulus',N,flush=True)
    # CRT terms divided by N lie in [0,1). Each floor loses < 1 grid unit.
    # Add len(plan) to cover all downward errors, including across zero.
    offset=len(plan)
    width=LIMIT*GRID//N+offset
    assert width < GRID
    def terms(k):
        p,e=plan[k]
        m=mods[k]
        inv=pow(N//m,-1,m)
        if k==0 or r==3 and k==1:
            xs=list(regular_cover(w,p,e))
        else:
            xs=list(lifts(w,p,e,length=128))[-1][1]
        print(' ',p,e,len(xs),flush=True)
        proj=np.fromiter(((x*inv%m)*GRID//m for x in xs),dtype=np.uint64,count=len(xs))
        return xs,proj
    left,L=terms(0)
    order=L.argsort()
    L=L[order]
    right,R=terms(1)
    parts=[terms(i) for i in range(2,len(plan))]
    coeff=[(N//m)*pow(N//m,-1,m) for m in mods]
    pairs_checked=hits=0
    for inds in product(*(range(len(x)) for x,_ in parts)):
        extra=sum(int(a[j]) for (_,a),j in zip(parts,inds))
        shifted=R+np.uint64((extra+offset)%GRID)
        base=sum(c*xs[j] for c,(xs,_),j in zip(coeff[2:],parts,inds))
        for i,j in pairs(L,shifted,width):
            pairs_checked+=1
            x=(left[order[i]]*coeff[0]+right[j]*coeff[1]+base)%N
            if x>=LIMIT:
                continue
            hits+=1
            # Refining even one necessary local condition can eliminate x.
            for p in [37,23 if r==3 else 3]:
                m=p**36
                if not probe(w,p,m,x%m,240):
                    break
            else:
                raise AssertionError(('survivor',r,x))
    print('cycle',r,'grid pairs',pairs_checked,'below limit',hits,'survivors 0',flush=True)

if __name__=='__main__':
    assert __debug__
    validate()
    if '--small' not in sys.argv:
        for r in (3,4):
            search(r)
