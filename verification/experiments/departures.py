#!/usr/bin/env python3
"""Finite checks for the exact post-cycle law in README.md. No Monte Carlo."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import gcd
from cylinders import WORD, P, classes, test_data


def transfer(x, p, m, phase):
    """Evaluate the target step in one local ring, discarding consumed digits."""
    a, c = WORD[phase], WORD[(phase+1) % 8]
    h = gcd(a, p**4)
    assert m % h == 0 and (x+c) % h == 0
    m //= h
    return x*((x+c)//h)*pow(a//h, -1, m) % m, m


def harmonic_test(n, p):
    """Check the output digit at the last p-division against actual prefix lifts."""
    m, good = classes(p, n)
    stop = 8*n - {2: 1, 11: 2, 13: 0}[p]
    data = test_data(p, m*p, stop, True)
    digits = Counter()
    for b in good:
        for x in range(b, p*m, m):
            for r, h, inv, modulus in data:
                assert (x+r) % h == 0
                x = x*((x+r)//h)*inv % modulus
            digits[x] += 1
    expected = {1, 3} if p == 2 else set(range(p))
    assert set(digits) == expected and set(digits.values()) == {len(good)}
    return len(good)


def dyadic(x):
    """Terminal b7 is odd. Return the successive defects at even phases."""
    m = 2**15
    x, m = transfer(x, 2, m, 7)
    seen = []
    for j in (0, 2, 4, 6):
        a = WORD[j]
        assert m % (2*a) == 0
        r = (a-x) % (2*a)
        seen.append(r)
        if r != WORD[j+1]:
            break
        x, m = transfer(x, 2, m, j)
        x, m = transfer(x, 2, m, j+1)
    return tuple(seen)


def odd_defect(x, p, m):
    assert m % p == 0
    return (-x * pow(2, -1, p) % p)*2


def at11(x):
    """Terminal b6. A zero defect entry means cancellation at the preceding step."""
    m = 121
    for j in (6, 7, 0):
        x, m = transfer(x, 11, m, j)
    r1 = odd_defect(x, 11, m)
    if r1 != 16:
        return (r1, None, None)
    for j in (1, 2):
        x, m = transfer(x, 11, m, j)
    cancels22 = x % 11 == 0
    for j in (3, 4):
        x, m = transfer(x, 11, m, j)
    return (16, cancels22, odd_defect(x, 11, m))


def at13(x):
    """Terminal b0, after all eight target steps."""
    m = 169
    for j in (0, 1, 2):
        x, m = transfer(x, 13, m, j)
    r3 = odd_defect(x, 13, m)
    if r3 != 16:
        return r3, None
    for j in (3, 4, 5, 6):
        x, m = transfer(x, 13, m, j)
    return 16, odd_defect(x, 13, m)


def full_return(x, p):
    for j in range(8):
        x, _ = transfer(x, p, p, j)
    return x


def frozen_primes():
    for p, deadline in ((3, 1), (5, 1), (7, 1), (23, 3), (41, 4), (97, 8)):
        active = set(range(p))
        for _ in range(deadline):
            assert active != {0}
            active = {full_return(x, p) for x in active}
        assert active == {0}
        print(f'forced p={p} by cycle {deadline}')
    nonzero = {}
    for p in (19, 29):
        images = Counter(full_return(x, p) for x in range(p))
        nxt = {full_return(x, p) for x in images if x}
        assert 0 not in nxt and all(full_return(y, p) == y for y in nxt)
        nonzero[p] = Q(p-images[0], p)
        print(f'p={p} first return images={dict(sorted(images.items()))}; '
              f'nonzero mass stays {nonzero[p]}')
    return nonzero


def small_states():
    # 4 -> 3 -> 2 -> 1 is the only surviving three-edge case from 4.
    assert all(x*(x+3)*pow(4, -1, 3) % 3 == 1 for x in (1, 2))
    assert all(x*(x+2)*pow(3, -1, 4) % 4 == 1 for x in (1, 3))


def classify(d, e, f):
    # Return value 1 denotes forced termination, possibly via a numerator <= 4.
    # At 19 or 29 we still need to weight by the independent nonzero mass.
    r1, cancels22, r5 = e
    r3, r7 = f
    assert d[0] in (3, 11) and r1 in (0, 4, 16)
    if d[0] == 3 or r1 != 16:
        return 1
    assert d[1] in (5, 13, 21, 29)
    if d[1] != 13:
        return 29 if d[1] == 29 else 1
    assert r3 in (0, 4, 12, 16, 22)
    if r3 != 16:
        return 22 if r3 == 22 and not cancels22 else 1
    assert d[2] in (3, 11, 19, 27)
    if d[2] != 11:
        return 19 if d[2] == 19 else 1
    assert r5 in (0, 2, 8, 10, 18)
    if r5 != 8:
        return 1
    assert d[3] in (5, 13)
    if d[3] != 13:
        return 1
    assert r7 in (0, 2, 6, 8, 20)
    return 8 if r7 == 8 else 1


def exact_law():
    nonzero = frozen_primes()
    ds = Counter(dyadic(x) for x in range(1, 2**15, 2))
    es = Counter(at11(x) for x in range(121))
    fs = Counter(at13(x) for x in range(169))
    for p, counts in ((2, ds), (11, es), (13, fs)):
        print(f'p={p} local classes', dict(sorted(counts.items())))
    counts = Counter()
    for (d, i), (e, j), (f, k) in product(ds.items(), es.items(), fs.items()):
        counts[classify(d, e, f)] += i*j*k
    total = sum(counts.values())
    law = {key: Q(value, total) for key, value in counts.items()}
    for key, mass in nonzero.items():
        law[1] += law[key]*(1-mass)
        law[key] *= mass
    assert sum(law.values()) == 1
    assert (law[29], law[22], law[19], law[8]) == (
        Q(135, 2552), Q(141, 12584), Q(5, 3952), Q(512, P))
    upward = sum(law[i] for i in (19, 22, 29))
    repeat = law[8]
    eventual = upward/(1-repeat)
    print('one-cycle law (1=forced termination, 8=another cycle)',
          {k: str(v) for k, v in sorted(law.items())})
    print('ever exceeds 16', eventual, float(eventual))
    # Check finite geometric truncations independently of denominator growth.
    pending, escaped = Q(1), Q(0)
    for n in range(1, 201):
        escaped += pending*upward
        pending *= repeat
        assert escaped+pending*eventual == eventual
    assert eventual == Q(11784721, 180273976)


if __name__ == '__main__':
    small_states()
    for n in (1, 2, 3, 4):
        counts = [harmonic_test(n, p) for p in (2, 11, 13)]
        print(f'N={n} output lifts per digit at 2,11,13', counts)
    exact_law()
