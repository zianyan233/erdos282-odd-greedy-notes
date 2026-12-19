"""Exact finite verification of the residue potential in R2_PURITY.md.

The construction and the closure check use different methods for the
local relation. All masks are nonnegative integers. No floating point.
"""
from collections import deque
from functools import cache
from math import gcd

B, W = 320, 30
PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
          47, 53, 59, 61, 67, 71, 73, 79, 83)
MODS = (256, 81, 125, 49, 121) + PRIMES[5:]
FULL = tuple((1 << m) - 1 for m in MODS)


def price(g):
    k = 0
    while g >= 3:
        k += 1
        g //= 3
    return k


@cache
def backward(j, a, c, g, R):
    """Solve a g y = b(b+g c) mod m for y, varying b."""
    p, m = PRIMES[j], MODS[j]
    h = gcd(m, a*g)
    e = gcd(2*a, m)
    k = m // h
    inv = pow(a*g//h, -1, k)
    result = 0
    for b in range((a-c*g) % e, m, e):
        if 2*a % p == 0 and b % p == 0:
            continue
        z = b*(b+c*g)
        if z % h:
            continue
        y = z//h * inv % k
        if 2*c % p == 0 and y % p == 0 and k > 1:
            continue
        if R == FULL[j] or any((R >> t & 1) and (2*c % p or t % p)
                                for t in range(y, m, k)):
            result |= 1 << b
    return result


def build():
    arcs = [[] for _ in range(B+1)]
    for a in range(2, B+1):
        for c in range(2, min(B, a+3, 2*a-1)+1):
            if (a+c) % 2 == 0:
                continue
            for g in range(1, (2*a-1)//c + 1, 2):
                if gcd(a, c*g) == 1:
                    arcs[c].append((a+3-W*price(g), a, g))
    for row in arcs:
        row.sort()
    pot = [{FULL: x} for x in range(B+1)]
    queue = deque((x, x, FULL) for x in range(2, B+1))
    while queue:
        c, v, R = queue.popleft()
        for cut, a, g in arcs[c]:
            if cut >= v:
                break
            S = []
            for j, r in enumerate(R):
                s = backward(j, a, c, g, r)
                if not s:
                    break
                S.append(s)
            else:
                S = tuple(S)
                z = v + a - cut
                if pot[a].get(S, 0) < z:
                    pot[a][S] = z
                    queue.append((a, z, S))
    backward.cache_clear()
    return pot


@cache
def outputs(j, f, unit):
    """All output residues indexed by their product with f modulo m."""
    m, p = MODS[j], PRIMES[j]
    masks = [0]*m
    for y in range(m):
        if not unit or y % p:
            masks[f*y % m] |= 1 << y
    return masks


@cache
def direct(j, a, c, g, R):
    """Brute check of the defining congruences by residue tables."""
    m, p = MODS[j], PRIMES[j]
    out = outputs(j, a*g % m, 2*c % p == 0)
    e = gcd(m, 2*a)
    mask = 0
    for b in range(m):
        if (b+c*g-a) % e or (2*a % p == 0 and b % p == 0):
            continue
        if out[b*(b+c*g) % m] & R:
            mask |= 1 << b
    return mask


def check(pot):
    required = lifted = 0
    for c in range(2, B+1):
        assert pot[c][FULL] == c
        # Enumerate input options again, starting at the destination.
        incoming = []
        for a in range(max(2, c-3), B+1):
            if (a-c) % 2 != 1 or gcd(a, c) > 1:
                continue
            for g in range(1, 2*a, 2):
                if g*c >= 2*a:
                    break
                if gcd(a, g) > 1:
                    continue
                k = price(g)
                assert 3**k <= g < 3**(k+1)
                incoming.append((a+3-W*k, a, g))
        incoming.sort()
        for R, v in pot[c].items():
            assert len(R) == len(MODS) and v >= c
            assert all(0 < r <= f for r, f in zip(R, FULL))
            for cut, a, g in incoming:
                if cut >= v:
                    break
                required += 1
                S = []
                for j, r in enumerate(R):
                    s = direct(j, a, c, g, r)
                    if not s:
                        break
                    S.append(s)
                else:
                    lifted += 1
                    assert pot[a][tuple(S)] + 3 >= v + W*price(g)
    direct.cache_clear()
    upper = [max(row.values()) for row in pot]
    # Above B, Phi(a,b) = a. For high to high use B+1 >= 2W.
    # For high to low start the general exponential estimate at m=6.
    assert B+1 >= 2*W and W*6 + max(upper) <= 3**6+3 and W <= 2*3**6
    for a in range(B+1, 3**6+1):
        for c in range(2, B+1):
            if (a+c) % 2 == 0 or gcd(a, c) > 1:
                continue
            for g in range(1, (2*a-1)//c + 1, 2):
                if gcd(a, g) == 1:
                    assert upper[c] + W*price(g) <= a + 3
    print('PASS residue potential', B, W, MODS)
    print('boxes', sum(map(len, pot[2:])), 'inequalities tested', required,
          'nonempty preimages', lifted, 'max potential', max(upper),
          'max correction', max(v-a for a, v in enumerate(upper)))


if __name__ == '__main__':
    assert __debug__
    check(build())

