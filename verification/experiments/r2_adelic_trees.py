#!/usr/bin/env python3
"""Exact short representatives for the three tests in R2_ADELIC.md.

Use a shallower tree as a sieve on the centered interval, then test the
remaining digits. All arithmetic is integral. Default is about 10-20s.
Use --deep for joint depth 6 and longer one-prime tables.
"""
from bisect import bisect_left, bisect_right
from functools import cache
from math import prod
from sys import argv
from cylinders import P, classes, dyadic_allowed, odd_allowed, test_data
from diagonal import data, lift


@cache
def local_data(p, N):
    return test_data(p, (4 if p == 2 else 1) * {2: 1024, 11: 121, 13: 169}[p]**N, 8*N, True)


def valid(p, k, x):
    if p == 3:
        q = 3**k
        x %= q
        for _ in range(k):
            y = x*(x+1)
            if y % 3:
                return False
            q //= 3
            x = y//3 % q
        return True
    if p == 13:
        return odd_allowed(x, test_data(13, 13**k, 4*k, True))
    return all(fn(x, local_data(r, k)) for r, fn in
               ((2, dyadic_allowed), (11, odd_allowed), (13, odd_allowed)))


def lifted(p, d, old):
    q = p**d
    if p == 13:
        steps = data(d)
        return [x+q*t for x in old for t in lift(x, steps, d)]
    return [x+q*t for x in old for t in range(3) if valid(3, d+1, x+q*t)]


def triangle(Q, H, hits, trivial=()):
    assert len(set(hits)) == len(hits)
    assert all(H*abs(x) < Q for x in hits)
    v = sum(Q-H*abs(x) for x in hits)
    residual = sum(Q-H*abs(x) for x in hits if x not in trivial)
    return v, Q, 1000*v//Q, 1000*residual//Q, sorted(x for x in hits if x not in trivial)


def single(p, max_k):
    print('site', p, 'depth, QT, Q, floor(1000*T), floor(1000*T_without_known), centered hits without known')
    R, d, q = [0], 0, 1
    for k in range(1, max_k+1):
        Q, H = p**k, 2**k
        r = (Q-1)//H
        # q>r. Each parent gives at most one representative on each side.
        while q <= r:
            R = lifted(p, d, R)
            d, q = d+1, q*p
            assert len(R) == 2**d
        hits = [y for x in R for y in (x, x-q) if abs(y) <= r and valid(p, k, y)]
        if k <= (6 if p == 13 else 10):
            assert sorted(hits) == [x for x in range(-r, r+1) if valid(p, k, x)]
        trivial = () if p == 13 else (0, 2, -1, -3)
        print(k, *triangle(Q, H, hits, trivial), flush=True)


def scan(p, lo, hi):
    R, d, q = [0], 0, 1
    while q <= hi:
        R = lifted(p, d, R)
        d, q = d+1, q*p
    R = [x for x in R if lo <= x <= hi]
    print('fixed scan', p, lo, hi, 'from depth', d)
    while R:
        print('depth', d, 'count', len(R), 'smallest', min(R), flush=True)
        d += 1
        R = [x for x in R if valid(p, d, x)]
    print('empty at depth', d)


def joint(N):
    Q, H = 4*P**N, 512**N//4
    r = (Q-1)//H
    # Keep full 11,13 precision and at most three periods at 2.
    # Sort the smallest pair of lists, then do cyclic range searches.
    blocks = [classes(2, min(3, N)), classes(11, N), classes(13, N)]
    m = prod(q for q, _ in blocks)
    assert 2*r < m
    basis = []
    for q, S in blocks:
        a = (m//q)*pow(m//q, -1, q)
        basis.append([(a*x) % m for x in S])
    a, b, c = sorted(basis, key=len)
    pairs = sorted((x+y) % m for x in a for y in b)
    hits = []
    trials = 0
    for z in c:
        for center in (-z, m-z, 2*m-z):
            if center+r < 0 or center-r >= m:
                continue
            for t in range(bisect_left(pairs, center-r), bisect_right(pairs, center+r)):
                x = pairs[t]-center
                trials += 1
                if dyadic_allowed(x, local_data(2, N)):
                    assert valid(0, N, x)
                    hits.append(x)
    if N <= 2:
        check = [(x+y+z) % Q for x in a for y in b for z in c]
        assert len(set(check)) == H
        assert sorted(hits) == sorted(x if x < Q//2 else x-Q for x in check if min(x, Q-x) <= r)
    print(N, 'sieved', trials, *triangle(Q, H, hits), flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    deep = '--deep' in argv
    print('joint N, sieved candidates, QT, Q, floor(1000*T) twice, centered hits')
    for n in range(1, 7 if deep else 6):
        joint(n)
    for site, k in ((13, 23 if deep else 20), (3, 46 if deep else 40)):
        single(site, k)
    scan(13, 17, 10**10)
    scan(3, 3, 10**6)
