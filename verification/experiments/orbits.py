#!/usr/bin/env python3
"""Actual orbits for two definitions of a least lift, with exact modular tracing."""
from collections import Counter
from math import gcd, lcm, prod
from pathlib import Path
import re
from cylinders import WORD, P, minimal

PRIMES = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)
CAP = 10


def read_rows():
    source = (Path(__file__).resolve().parent.parent/'prior-odd.lean').read_text()
    rows = [tuple(map(int, s.split(','))) for s in
            re.findall(r'^  \| [0-7] => ⟨([0-9,]+)⟩$', source, re.M)]
    assert len(rows) == 8 and prod(row[4] for row in rows) == P
    for i, (a, r, h, j, m, n, k, l, d) in enumerate(rows):
        c, u, v = rows[(i+1) % 8][:3]
        assert a == WORD[i] and 0 <= j < m
        assert gcd(l, 286) == 1 and d % 286 == 0
        # These are polynomial identities of degree at most two.
        for x in (0, 1, 2):
            b = r+h*(j+m*x)
            unit = n+572*x
            assert a*unit == b+c and b*unit == u+v*(k+l*x+d*x*x)
    return rows


def old_seed(rows, rounds):
    """Preimage of the final free row parameter, using unique Hensel lifts."""
    target, modulus = 0, 1
    for _, _, _, j, m, _, k, l, d in reversed(rows*rounds):
        x = 0
        while (k+l*x+d*x*x-target) % modulus:
            correction = (k+l*x+d*x*x-target) * pow(l+2*d*x, -1, modulus)
            x = (x-correction) % modulus
        target, modulus = j + m*x, modulus*m
    assert modulus == P**rounds and 0 <= target < modulus
    return 277 + 1144*target


def valuation(x, p):
    # 0 is a possible residue, interpreted here as valuation at least CAP.
    v = 0
    while v < CAP and x % p == 0:
        v += 1
        x //= p
    return v


def support(x):
    return {p: v for p in PRIMES if (v := valuation(x, p))}


def check_ratchet(a, b, d, r, g, e):
    assert g == gcd(r, b*b) == gcd(r, b*d)
    assert a*d == b+r
    for p, t in support(b).items():
        if t == CAP:
            continue
        vr, vd, ve = map(lambda z: valuation(z, p), (r, d, e))
        assert (ve < t) == (vr > t)
        if vr > t:
            assert vd == t and ve == max(0, 2*t-vr)
        elif vr == t:
            assert ve == vd
        else:
            assert ve == t


def trace(seed, rounds, rows=None):
    steps = 8*rounds+64
    # Each step consumes a*g, which divides lcm(1,...,32), since gcd(a,g)=1.
    modulus = lcm(*range(1, 33))**(steps+1) * prod(PRIMES)**CAP
    a, b = 8, seed % modulus
    direct = seed
    assert seed > 16 and seed % 2
    following = []
    events = [(0, support(b))]
    cancelled = []
    for i in range(steps):
        r = (a-b) % (2*a)
        d = (b+r)//a
        g = gcd(r, b*d)
        c, e = r//g, b*d//g
        assert 0 < r < 2*a and gcd(a, r) == 1 and d % 2
        assert modulus % (a*g) == 0
        check_ratchet(a, b, d, r, g, e)
        if rows and i < 8*rounds:
            _, offset, h, j, m, *_ = rows[i % 8]
            assert (b-offset-h*j) % (h*m) == 0
        if g > 1:
            cancelled.append((i, g))
        change = {p: (u, v) for p in PRIMES
                  if (u := valuation(b, p)) != (v := valuation(e, p))}
        if change:
            events.append((i+1, change))
        if i < 8*rounds:
            assert c == WORD[(i+1) % 8] and g == 1
        else:
            following.append(c)
        modulus //= a*g
        if i < 9:
            # Cross-check against the actual unreduced integer calculation.
            full_d = (direct+a-1)//a
            full_d += 1 - full_d % 2
            assert a*full_d-direct == r and gcd(r, direct*full_d) == g
            direct = direct*full_d//g
            assert direct % modulus == e % modulus
        if c < 2 or c > 16:
            print(f'  seed={seed}  a_after_{8*rounds}={following}  '
                  f'last_step=(i={i},a={a},b_mod_2a={b % (2*a)},r={r},g={g})')
            print(f'  cancellations (i,g)={cancelled}  small_prime_events={events}')
            return
        a, b = c, e % modulus
    raise AssertionError('Trace horizon exhausted. No escape claim in this case.')


def small_spectrum():
    counts = Counter()
    drops = Counter()
    for a in range(2, 17):
        for b in range(2*a+1, 5001, 2):
            if gcd(a, b) != 1:
                continue
            r = (a-b) % (2*a)
            d = (b+r)//a
            g = gcd(r, b*d)
            e = b*d//g
            check_ratchet(a, b, d, r, g, e)
            counts[g] += 1
            for p, u in support(b).items():
                if (v := valuation(e, p)) < u:
                    drops[p, u, v] += 1
    print('proper reduced test cases', sum(counts.values()))
    print('g histogram', dict(sorted(counts.items())))
    print('valuation drops (p, from, to)', dict(sorted(drops.items())))


def small_factorizations():
    b = 121229
    for i, factors in enumerate(((121229,), (5, 7, 433), (61, 199, 13759),
                                 (83, 231065001976561))):
        if i:
            a = WORD[i-1]
            d = (b+WORD[i])//a
            assert a*d == b+WORD[i] and d == prod(factors)
            b *= d
        else:
            assert prod(factors) == b
        for p in factors:
            q = 3
            while q*q <= p:
                assert p % q
                q += 2
        print('b0' if not i else f'd{i-1}', 'prime factors', factors)


if __name__ == '__main__':
    small_spectrum()
    small_factorizations()
    print('events (index, {p: (old valuation, new valuation)}), index 0 stores initial values')
    print('tracked primes', PRIMES, 'valuation cap', CAP)
    print('minimum over all branches')
    for n in (1, 2, 3, 4):
        trace(minimal(n), n)
    print('minimum over prior-odd.lean row itinerary')
    rows = read_rows()
    for n in (1, 2, 3, 4, 8, 16):
        trace(old_seed(rows, n), n, rows)
