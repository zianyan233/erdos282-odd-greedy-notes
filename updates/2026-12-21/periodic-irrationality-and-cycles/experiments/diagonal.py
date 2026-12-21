"""Exhaustive diagonal CRT exclusion on cycles 1 and 2. Run with timeout 240s.

Only modular trajectories are computed. For large depths we lift through
blocks ending at the next division by p, retaining *all* necessary inputs.
"""
from bisect import bisect_left
from itertools import product
from math import prod
from residues import WORDS, PRIMES, probe, lifts

def odd_lifts(w, p, depth):
    """A nonzero slope for every retained input permits solving one linear
    equation per next branch. The probe uses the quadratic precision gain,
    so it can reject a critical class only after checking its entire ball.
    """
    assert p in (13,29) and 1 <= depth <= 19
    start, blocks = 0, []
    for _ in range(depth):
        j = start
        while j < start+8 and w[j%8]%p:
            j += 1
        assert j < start+8 and w[j%8]%p**2 != 0
        candidates = {}
        for x in range(1,p):
            if not probe(w,p,p,x,16,start): continue
            b,slope = x,1
            for k in range(start,j+1):
                a,c = w[k%8], w[(k+1)%8]
                assert b%p
                inv = pow(a//p if k==j else a,-1,p)
                slope = slope*(2*b+c)*inv%p
                b = b*(b+c)*inv%p
            assert b == 0 and slope != 0
            candidates[x] = slope
        blocks.append((start, candidates))
        start = j+1
    paths = []
    for e,(start,_) in enumerate(blocks):
        m = p**(e+1)
        path = []
        for k in range(start):
            a,c = w[k%8],w[(k+1)%8]
            if a%p==0: m //= p
            path.append((c, pow(a//p if a%p==0 else a,-1,m),m,a%p==0))
        assert m == p and len(path) <= 152
        paths.append(path)

    # From a residue modulo p^e, the next digit changes the output
    # after e divisions by slope times that digit modulo p. At every
    # intervening step the input difference is divisible by p.
    def extend(x,e,slope):
        y = x
        for c,inv,m,div in paths[e]:
            if not div:
                y = y*(y+c)*inv%m
            else:
                assert (y+c)%p == 0
                y = y*((y+c)//p)*inv%m
        invslope = pow(slope,-1,p)
        for z,delta in blocks[e][1].items():
            u = x+((z-y)*invslope%p)*p**e
            assert 0 <= u < p**(e+1) < 2**100
            if e+1 == depth:
                yield u
            else:
                yield from extend(u,e+1,slope*delta%p)
    yield from extend(0,0,1)

def reject(w,x,primes):
    assert 0 < x < 2**120
    for length in range(1,97):
        for p in primes:
            if not probe(w,p,p**(min(100,length*4+1)),x%(p**(min(100,length*4+1))),length):
                return length
    raise AssertionError(('surviving input', x))

def search(r):
    w = WORDS[r]
    big,other = ((18,[(5,12),(17,6),(19,1),(2,1)]) if r==1 else
                 (17,[(13,8),(2,20),(17,2),(19,1),(23,1)]))
    assert {p for p,_ in other}|{29} == set(PRIMES[r])
    M = 29**big * prod(p**k for p,k in other)
    bound = 1<<120
    assert bound < M < 1<<160
    def scale(m):
        return (M//m)*pow(M//m,-1,m)
    parts = []
    for p,e in other:
        m,S = list(lifts(w,p,e,length=96))[-1]
        if p == 13:
            assert sorted(S)==sorted(odd_lifts(w,p,e))
        print(f'cycle {r}, p={p} depth={e}, {len(S)} classes')
        parts.append([x*scale(m)%M for x in S])
    assert prod(map(len,parts)) <= 1<<20
    # All classes below bound satisfy 0 <= (u-v) mod M < bound.
    # Query both pieces of the interval if it crosses zero.
    right = sorted(-sum(z)%M for z in product(*parts))
    assert sorted(odd_lifts(w,29,4)) == sorted(list(lifts(w,29,4,length=96))[-1][1])
    n = hits = total = last = 0
    factor = scale(29**big)
    for a in odd_lifts(w,29,big):
        n += 1
        assert n <= 1<<20
        u = a*factor%M
        for t in ((u,u+M) if u<bound else (u,)):
            left = bisect_left(right,t-bound+1)
            end = bisect_left(right,t)
            for v in right[left:end]:
                x = t-v
                assert x%29**big == a
                last = max(last,reject(w,x,PRIMES[r]))
                hits += 1
                assert hits<50000
                total += x
    assert n == 2**(big+(r==1))
    print(f'cycle {r}, p=29 depth={big}, {n} classes')
    print(f'CRT modulus {M}, pairs {n*len(right)}, hits {hits}, sum {total}, last rejection {last}')
    print(f'cycle {r} excludes all positive b0 below 2^120 for infinite chains',flush=True)

if __name__ == '__main__':
    for r in (1,2):
        search(r)
