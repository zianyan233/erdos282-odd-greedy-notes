"""Exact finite checks for §§1 and 6 on actual odd-greedy blocks."""
from fractions import Fraction as Q
from math import gcd


def mul(a, b):
    out = [Q(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def ev(p, x):
    value = Q(0)
    for c in reversed(p):
        value = value * x + c
    return value


def check(block, d, t, gaps):
    n = 1 << (len(gaps) - 1)
    assert len(block) == n + 1 and block[n]
    assert ev(block, d[0]) == d[-1]
    assert block[n - 1] == -(n // 2) * gaps[0] * block[n]
    # Distinct leading residues in the reverse equation, with arbitrary
    # coefficient polynomials (1 + B^k). Compute all degrees exactly.
    powers = [[Q(1)], block, mul(block, block)]
    terms = []
    for j in range(n):
        term = powers[1 + j % 2].copy()
        term[0] += 1
        terms.append([Q(0)] * j + term)
    assert {((len(term) - 1) % n) for term in terms} == set(range(n))
    # Reciprocal identity for the same sequence of labels and a different
    # starting reciprocal. The second gaps here need not be greedy gaps.
    shifted = [x / (1 + x) for x in t]
    second = [x - y for x, y in zip(d, shifted)]
    derivative = Q(1)
    p = [Q(0), Q(1)]
    for i, s in enumerate(second[:-1]):
        assert 1 / shifted[i + 1] == 1 / shifted[i] - Q(1, d[i])
        assert shifted[i + 1] == shifted[i] + shifted[i] ** 2 / s
        derivative *= 1 + 2 * shifted[i] / s
        q = [x / s for x in mul(p, p)]
        for k, x in enumerate(p):
            q[k] += x
        p = q
    assert ev(p, shifted[0]) == shifted[-1]
    assert ev([i * p[i] for i in range(1, len(p))], shifted[0]) == derivative


def replay(a, b):
    d, t, s = [], [], []
    block = [Q(0), Q(1)]
    for i in range(5):
        x = b // a
        x += 1 + x % 2
        r = a * x - b
        if r >= 2 * a or r == 0:
            break
        d.append(x)
        t.append(Q(b, a))
        s.append(Q(r, a))
        if i:
            z = [c / s[-2] for c in mul(block, block)]
            for k, c in enumerate(block):
                z[k] -= c
            z[0] += s[-1]
            block = z
            check(block, d, t, s)
            yield i
        g = gcd(r, b * x)
        assert g % gcd(b, x) == 0
        a, b = r // g, b * x // g


if __name__ == "__main__":
    count = [0] * 5
    starts = 0
    for b in range(5, 102, 2):
        for a in range(2, (b + 1) // 2):
            if gcd(a, b) == 1:
                starts += 1
                for i in replay(a, b):
                    count[i] += 1
    print("fresh starts", starts)
    print("blocks by length 1 through 4", *count[1:])
    print("exact polynomial, degree, derivative and reciprocal checks passed")
