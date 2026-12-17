#!/usr/bin/env python3
"""Reproducible exact stress checks for the first-crossing arguments.

The asymptotic theorems use proofs. These finite regressions exercise the
integer identities, signs, endpoints and the choices of CRT orientation.
"""
from itertools import combinations
from math import gcd, isqrt, prod
from random import Random


def primes_to(n):
    return [p for p in range(2, n+1) if all(p % k for k in range(2, isqrt(p)+1))]


def crt(residues, moduli):
    total = prod(moduli)
    return sum(x * (total//p) * pow(total//p, -1, p)
               for x, p in zip(residues, moduli)) % total


def short_pair(p, q):
    x = crt((0, -1, 1), (p, q, 3))
    y = 3*p*q-x-1
    assert x % 3 == y % 3 == 1 and x != y
    if x > y:
        x, y, p, q = y, x, q, p
    if x <= p*q:
        return x, 1
    return y-x-1, 2


def test_barriers():
    pool = primes_to(1000)[2:]
    counts = [0, 0, 0]
    for p, q in combinations(pool, 2):
        h, r = short_pair(p, q)
        counts[r] += 1
        assert p <= h <= p*q and h % 3 == r
        assert h*(h+r) % (p*q) == 0
        for prev in range(h-3, h):
            for step in (1, 3):
                nxt = prev+step
                assert (nxt < h or gcd(prev, nxt) > 1 or gcd(nxt, p*q) > 1)
    print('pairs tested, adjacent and separated', sum(counts), counts[1:])
    rng = Random(282)
    for jump in range(3, 22, 2):
        m = jump-1
        for _ in range(100):
            ps = rng.sample([p for p in pool if p > jump], m)
            P = prod(ps)
            h = crt(range(0, -jump, -1), [jump]+ps)
            rev = crt(range(0, -jump, -1), [jump]+ps[::-1])
            assert h+rev == jump*(P-1)
            z = min(h, rev)
            assert min(ps) <= z < jump*P//2+1
            assert all(gcd(z+i, P) > 1 for i in range(1, jump))
            for prev in range(z-jump+1, z+1):
                for step in range(1, jump+1, 2):
                    nxt = prev + step
                    assert (nxt <= z or gcd(prev, nxt) > 1 or gcd(nxt, P) > 1)
    print('general reversed CRT cases', 1000)


def test_potential():
    rng = Random(160031)
    for m in range(2, 65):
        S = (1 << m) - 1
        weights = [(1 << (m-1-r))-1 for r in range(m-1)]
        for _ in range(200):
            costs = [rng.randrange(-2**140, 2**140) for r in range(m)]
            T = sum(w*x for w, x in zip(weights, costs))
            U = sum(w*x for w, x in zip(weights, costs[1:]))
            assert U-2*T == sum(costs)-S*costs[0]
            # Iterate D_{i+1}=2*D_i+E_i at equality.
            D = [costs[0]]
            for e in costs[1:]:
                D.append(2*D[-1]+e)
            assert sum(D) == S*D[0]+U
    print('exact potential and error-weight identities', 63*200)


def test_valuation():
    drops = equal = samples = 0
    for p in primes_to(50)[1:]:
        for u in range(6):
            for v in range(6):
                for k in range(1, 5):
                    # a=2, b odd, d odd with valuations u,v.  Include
                    # high-cancellation ties by constructing 2d-b explicitly.
                    b, d = p**u, p**v
                    if u == v:
                        d = b*(p**k+1)//2
                        if d % 2 == 0:
                            d += b*p**k
                    r = abs(2*d-b)
                    g = gcd(r, b*d)
                    assert g == gcd(r, b*b)
                    nxt = (b*d)//g
                    assert nxt % p**u == 0 or g % p**(u+1) == 0
                    if nxt % p**u:
                        drops += 1
                        assert u == v and r % p**(u+1) == 0
                    equal += (u == v)
                    samples += 1
    print('valuation cases, ties, drops', samples, equal, drops)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    test_barriers()
    test_potential()
    test_valuation()
