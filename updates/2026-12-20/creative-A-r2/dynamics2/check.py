#!/usr/bin/env python3
"""Exact period-two inverse search. No floating point or heuristic pruning."""
from bisect import bisect_left
from math import gcd

def powers(k):
    f = []
    p = 2
    while k > 1:
        m = 1
        while k % p == 0:
            m *= p
            k //= p
        if m > 1:
            f.append((p, m))
        p += 1
    return f

def admissible(a, c):
    return (3*a < 2*c < 4*a and gcd(a,c) == 1 and a*c % 4 == 2 and
            all(p % 3 == 1 for p, _ in powers(a*c//2)))

def mod_step(x, num, den, modulus, power):
    inv = pow(den//power, -1, modulus//power)
    y = x*x+3
    assert y % power == 0
    return (num*(y//power)*inv - x) % (modulus//power), modulus//power

def target(a,c,m,n,x):
    # m=p^e with p^e exactly dividing ac/2, x mod m^(n+1).
    # Return d_(2n) if p|c, otherwise d_(2n+1), mod m.
    mod = m**(n+1)
    first = c % m == 0
    for _ in range(n):
        x, mod = mod_step(x, a, c, mod, m if first else 1)
        x, mod = mod_step(x, c, 3*a, mod, 1 if first else m)
    assert mod == m
    return x % m if first else -x % m

def local(a,c,m):
    roots = [x for x in range(m) if (x*x+3) % m == 0]
    assert len(roots) == 2
    layer = [0]
    M, n = 1, 0
    while True:
        nxt = []
        for x in layer:
            u = target(a,c,m,n,x)
            v = target(a,c,m,n,x+M)
            inv = pow(v-u,-1,m)
            for r in roots:
                y = x+M*((r-u)*inv % m)
                assert target(a,c,m,n,y) == r
                nxt.append(y)
        layer = nxt
        M *= m
        n += 1
        assert len(set(layer)) == 2**n
        yield M, layer

def crt_lifts(M,m,res):
    u = M//m * pow(M//m,-1,m)
    return [(u*x)%M for x in res]

def least(a,c,mods):
    # Minimize a sum of three independent CRT components modulo M.
    (m,X),(l,Y) = mods
    M = 6*m*l
    xs = crt_lifts(M,m,X)
    ys = sorted(crt_lifts(M,l,Y))
    zs = crt_lifts(M,6,[z for z in (1,3,5) if (a*z-c)*z % 3 == 0])
    assert len(zs)==2
    best = M+5
    for x in xs:
        for z in zs:
            v = (x+z-5)%M
            j = bisect_left(ys,M-v)
            y = ys[0] if j == len(ys) else ys[j]
            best = min(best, 5 + (v+y)%M)
    assert best%m in X and best%l in Y and best%2==1 and (a*best-c)*best%3==0
    return best

def replay(a,c,x,n):
    # Direct greedy replay of the first 2n transitions, then check the next raw gap.
    b = a*x-c
    assert b>2*a and b%2 and gcd(a,b)==1
    for i in range(2*n+1):
        A,B,g = (a,c,1) if i%2==0 else (c,a,3)
        d = (b+A-1)//A
        d += (d+1)%2
        if i==0:
            assert d==x
        r = A*d-b
        if r!=g*B:
            return False
        if i==2*n:
            break
        if gcd(b*d,r)!=g:
            return False
        b = (b*d)//g
    return True

def main():
    pairs=[(a,c) for a in range(2,100) for c in range(3*a//2+1,2*a) if admissible(a,c)]
    print('pairs with first numerator <100', len(pairs), 'first five', pairs[:5])
    assert pairs[:2]==[(26,43),(26,49)]
    for a,c,depth in ((26,43,13),(26,49,6),(37,62,6)):
        K = a*c//2
        assert len(powers(K)) == 2
        streams = [local(a,c,m) for p,m in powers(K)]
        print('A C',a,c,'odd support',powers(K))
        print('cycles | number of classes | least initial label | least initial denominator')
        prev = 0
        for n in range(1,depth+1):
            mods=[next(s) for s in streams]
            d=least(a,c,mods)
            assert prev<=d
            prev=d
            print(n, 2*4**n, d, a*d-c)
            if n<=6:
                assert replay(a,c,d,n)
            if n==1:
                good=[z for z in range(5,6*K+5,2) if replay(a,c,z,1)]
                assert min(good)==d and len(good)==8
        print('direct replay through 6 cycles and exhaustive first cycle passed')
    print('all exact CRT checks passed')

if __name__=='__main__':
    main()
