"""Bounded local computations. All classes over-approximate possible infinite inputs."""
from math import gcd
WORDS = ((8,11,16,13,16,11,8,13), (19,20,29,20,19,34,25,34), (16,19,32,29,26,23,34,29), (23,24,25,36,23,30,37,30), (24,35,36,37,40,27,32,37))
PRIMES = ((2,11,13), (2,5,17,19,29), (2,13,17,19,23,29), (2,3,5,23,37), (2,3,5,7,37))

def probe(w, p, m, x, length=128, phase=0, trace=False):
    assert 0 < m < 2**512 and 0 <= length <= 256
    for k in range(phase, phase+length):
        if m == 1:
            return True
        assert m.bit_length() <= 1024 and 0 <= x < m
        a,c = w[k%8],w[(k+1)%8]
        if x%p == 0 or (x+c)%gcd(a,m):
            return False
        M = m*gcd(m,2*x+c)
        d = gcd(a,M)
        if trace: print(k,m,x,M,d)
        if x*(x+c)%d:
            return False
        m = M//d
        x = x*(x+c)//d*pow(a//d,-1,m)%m
    return True

def lifts(w,p,depth,phase=0,length=128):
    assert 1 <= depth <= 40
    S = [0]
    m = 1
    for _ in range(depth):
        assert len(S) * p <= 2000000
        S = [x+i*m for x in S for i in range(p) if probe(w,p,m*p,x+i*m,length,phase)]
        m *= p
        yield m,S

