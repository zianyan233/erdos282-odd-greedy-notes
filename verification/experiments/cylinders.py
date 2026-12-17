#!/usr/bin/env python3
"""Exact local branches and least ordinary denominator in each whole-word cylinder."""
from bisect import bisect_left
from functools import cache
from math import gcd, prod
from sys import argv

WORD = (8, 11, 16, 13, 16, 11, 8, 13)
P = 2**10 * 11**2 * 13**2


def branches():
    for i in (1, 3, 5, 7):
        a, r, t = [WORD[j % 8] for j in range(i, i+3)]
        valid = [b for b in range(1, r, 2) if (b*(b+r) - a*(r-t)) % (2*r) == 0]
        assert valid == ([7, 9] if r == 16 else [1, 7])
        print(f'p=2   phase={i} mod={r}   allowed={valid}')
    for p, starts in [(11, (0, 2, 6)), (13, (0, 4))]:
        for i in starts:
            valid, critical = [], []
            for x in range(p):
                b, derivative = x, 1
                for j in range(i, i+8):
                    a, r = WORD[j % 8], WORD[(j+1) % 8]
                    derivative = derivative * (2*b+r) % p
                    if a == p:
                        if (b+r) % p == 0:
                            (valid if derivative else critical).append(x)
                        break
                    b = b*(b+r)*pow(a, -1, p) % p
            assert (valid, critical) == {
                (11, 0): ([2, 9], []), (11, 2): ([4, 5], []),
                (11, 6): ([1, 3, 6, 8], [10]),
                (13, 0): ([4, 11], []), (13, 4): ([6, 9], [])
            }[p, i]
            print(f'p={p}  phase={i}             regular={valid} critical={critical}')
    images = set()
    for x in range(10, 121, 11):
        b = x
        for j in (6, 7, 0):
            b = b*(b+WORD[(j+1)%8])*pow(WORD[j], -1, 121) % 121
        assert (b+16) % 11 == 0
        images.add(b*(b+16)//11 % 11)
    assert images == {7}
    print('critical b6 = 10 mod 11 forces next b2 residues', sorted(images))


@cache
def test_data(p, m, steps, use_gain):
    data = []
    for j in range(steps):
        a, r = WORD[j % 8], WORD[(j+1) % 8]
        h = gcd(a, p**4)
        # At p=2 the product b(b+r) gains one bit when r is even:
        # two odd representatives differ by m, their secant is even.
        if use_gain and p == 2 and r % 2 == 0:
            assert m % 2 == 0
            m *= 2
        assert m % h == 0
        m //= h
        data.append((r, h, pow(a//h, -1, m), m))
    return data


def dyadic_allowed(b, data):
    if not b % 2:
        return False
    for r, h, inv, m in data:
        z = b*(b+r)
        if z % h:
            return False
        b = z//h * inv % m
        if not b % 2:
            return False
    # For p odd and p | a, the test h | b(b+r) alone is insufficient.
    # The check in odd_allowed below enforces p | (b+r).
    return True


def odd_allowed(b, data):
    for r, h, inv, m in data:
        if h > 1 and (b+r) % h:
            return False
        b = b*((b+r)//h)*inv % m
    return True


def classes(p, rounds):
    """Lift against the *full* prefix, without assuming the branching formulas."""
    m, residues = 1, [0]
    for j in range(8*rounds):
        a = WORD[j % 8]
        if a % p:
            continue
        if p == 2:
            new = m * (16 if j == 0 else a//2)
        else:
            new = m*p
        data = test_data(p, new, j+1, True)
        if p == 2:
            residues = [x for b in residues for x in range(b, new, m) if dyadic_allowed(x, data)]
        else:
            residues = [x for b in residues for x in range(b, new, m) if odd_allowed(x, data)]
        m = new
    expect = {2: (2**(10*rounds+2), 16**rounds//2),
              11: (11**(2*rounds), 8**rounds//2), 13: (13**(2*rounds), 4**rounds)}
    assert (m, len(residues)) == expect[p]
    assert len(set(residues)) == len(residues)
    # Independent brute-force check at full precision for one cycle, retaining
    # one spare p-adic digit and *without* taking the 2-adic precision gain.
    if rounds == 1:
        raw = p * prod(gcd(a, p**4) for a in WORD)
        data = test_data(p, raw, 8, False)
        brute = {x for x in range(raw) if
                 (dyadic_allowed(x, data) if p == 2 else odd_allowed(x, data))}
        assert brute == {x for b in residues for x in range(b, raw, m)}
    return m, residues


def minimal(rounds):
    local = [classes(p, rounds) for p in (2, 11, 13)]
    modulus = prod(m for m, _ in local)
    count = prod(len(R) for _, R in local)
    assert (modulus, count) == (4*P**rounds, 512**rounds//4)

    # CRT gives three additive terms. Find the least sum modulo modulus
    # exceeding 8 by a meet-in-the-middle search, avoiding 512^rounds work.
    terms = []
    for m, residues in local:
        coefficient = modulus//m * pow(modulus//m, -1, m)
        terms.append([coefficient*x % modulus for x in residues])
    even, a, b = terms
    pair = sorted((x+y) % modulus for x in a for y in b)
    candidates = []
    for x in even:
        pos = bisect_left(pair, (9-x) % modulus)
        y = pair[pos % len(pair)]
        residue = (x+y) % modulus
        candidates.append(residue if residue > 8 else residue+modulus)
    best = min(candidates)
    assert best > 16 and all(best % m in R for m, R in local)
    print(f'N={rounds}  local_counts={[len(R) for _, R in local]}  count={count}  '
          f'modulus={modulus}  least_b>8={best}')
    return best


if __name__ == '__main__':
    branches()
    for n in map(int, argv[1:] or (1, 2, 3, 4)):
        minimal(n)
