#!/usr/bin/env python3
"""Independent arithmetic checks for R3_EXTREMAL.md, §§1–2.

The finite example tests simultaneous lifting and the ordinary odd-greedy
steps. It is not used for the asymptotic existence claims.
"""
from itertools import product
from math import gcd


def finite_checks():
    for e, s, t, x, y, f in product(range(2), repeat=6):
        d = 1 - s
        left = e + d + s * (e + x + f) + t * (d + y) + f * s + e * d
        right = s * x + t * y + (1 + s) * (1 + t)
        assert (left - right) % 2 == 0

    for p in (5, 47):
        for z in (-11, -39):
            assert pow(z, (p - 1) // 2, p) == 1
    for p, expected in ((11, (-1, -1, 1, 1, 1)), (13, (1, -1, 1, -1, -1))):
        assert all(pow(z, (p - 1) // 2, p) == e % p
                   for z, e in zip((-1, 2, 3, 5, 47), expected))

    seen = 0
    for m, A, C in product(range(1, 32, 2), repeat=3):
        for v, ratio in ((1, 5), (3, 3)):
            if (C - ratio * A) % 8:
                continue
            d, B, F = low_lift(m, A, C, v)
            assert d % 2 == B % 2 == 1
            assert (F - 5 * C) % 8 == 0
            assert F in {13 * C * 11 ** (2 * i) % 32 for i in range(4)}
            seen += 1
    print("Reciprocity sign checks:", 64, "dyadic residue checks:", seen)


def low_lift(m, A, C, v):
    d, = [d for d in range(16)
          if ((3 * m) ** 2 + 3 * A * (2 * m * d - v * C) - 4) % 32 == 0]
    B = (2 * m * d**2 * pow(v, -1, 16) - C * d) % 16
    F = -B**2 * pow(3 * C, -1, 32) % 32
    return d, B, F


def choose(target, p, q, check):
    best = None
    for u in range(3, target.bit_length()):
        base = p**u
        if base >= target:
            break
        w = 3
        value = base * q**3
        while value < target:
            if check(u, w, value) and (best is None or value > best[0]):
                best = value, u, w
            w += 1
            value *= q
    assert best is not None
    return best


def example_word():
    # A legal finite sample needs no asymptotic tracking rule.
    g = [z for sign in (0, 1, 0) for z in (1, 3, 3**sign, 3)]
    a = [64 * 5**36 * 47**36]
    u = w = 0
    for i in range(10):
        j = (i + 1) // 2
        limit = (2 * a[-1] - 1) // g[i] + 1
        if i % 2:
            h = 64 if j % 2 == 0 else 2
            V, _, _ = choose((limit - 1) // h + 1, 5, 47,
                             lambda m, n, _: (m + n - j) % 2 == 0)
            a.append(h * V)
        else:
            s = int(g[i - 1] != g[i])
            F = None
            if i > 0 and j % 2 == 0:
                F = low_lift(a[i - 2] // 2, a[i - 3], a[i - 1], g[i - 2])[2]
            V, u, w = choose(limit, 11, 13,
                             lambda r, z, value: (i == 0 or
                             ((r - u - 1 - s) % 2 == (z - w - s) % 2 == 0 and
                              (F is None or value % 32 == F))))
            a.append(V)
        assert 0 < g[i] * a[i + 1] < 2 * a[i]
    return a, g


def valuation(x, p):
    assert x
    e = 0
    while x % p == 0:
        e += 1
        x //= p
    return e


def simple_root(p, e, fun, deriv):
    z = next(t for t in range(p) if fun(t) % p == 0)
    m = p
    for _ in range(1, e):
        z += m * (-fun(z) // m * pow(deriv(z), -1, p) % p)
        m *= p
    assert fun(z) % m == 0
    return z


def root2(n, e, z=1, k=3):
    assert z % 2 and (z**2 - n) % (2**k) == 0
    for j in range(k, e):
        if (z**2 - n) % (2 ** (j + 1)):
            z += 2 ** (j - 1)
    assert (z**2 - n) % (2**e) == 0
    return z



def lift(a, g, p, N):
    e = 6 + sum(valuation(z, p) for z in a[:N])
    M = p**e
    end = N if a[N] % p == 0 else N + 1
    b = -g[end] * a[end + 1] % M
    for i in reversed(range(end)):
        A, C, v = a[i], a[i + 1], g[i]
        future = b
        if A % p == 0:
            d = simple_root(p, e, lambda z: A * z**2 - v * C * z - v * future,
                            lambda z: 2 * A * z - v * C)
            b = (A * d - v * C) % M
        else:
            assert C % p == 0
            if p == 2:
                half = v * C // 2
                R = half**2 + A * v * future
                if C % 4 == 0:
                    B = low_lift(a[i - 1] // 2, a[i - 2], A, g[i - 1])[1]
                    b = (root2(R, e, B, 5) - half) % M
                else:
                    assert R % 32 == 4
                    b = (2 * root2(R // 4, e - 2) - half) % M
            else:
                b = simple_root(p, e, lambda z: z * (z + v * C) - A * v * future,
                                lambda z: 2 * z + v * C)
            d = (b + v * C) * pow(A, -1, M) % M
        assert b % p != 0 and d % p != 0
        assert (A * d - b - v * C) % M == (b * d - v * future) % M == 0
    return b, M


def verify_prefix():
    a, g = example_word()
    N = 8
    b, modulus = 9, 27
    for p in (2, 5, 47, 11, 13):
        z, M = lift(a, g, p, N)
        b += modulus * ((z - b) * pow(modulus, -1, M) % M)
        modulus *= M
    while b <= 2 * a[0]:
        b += modulus
    print("Initial numerator and denominator bits:", a[0].bit_length(), b.bit_length())
    assert b % 2 and gcd(a[0], b) == 1
    previous = 1
    all_d = 1
    for i in range(N):
        # Pick the first odd integer above the current reciprocal.
        d = b // a[i] + 1
        d += int(d % 2 == 0)
        assert previous < d and d % 2
        defect = a[i] * d - b
        cancel = gcd(defect, b * d)
        assert (defect // cancel, cancel) == (a[i + 1], g[i])
        assert d % cancel == 0 and gcd(d // cancel, 3 * all_d) == 1
        all_d *= d
        b = b * d // cancel
        previous = d
    print("Verified greedy edges:", N, "cancellations:", g[:N],
          "final denominator bits:", b.bit_length())


if __name__ == "__main__":
    finite_checks()
    verify_prefix()

