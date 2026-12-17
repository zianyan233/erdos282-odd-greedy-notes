#!/usr/bin/env python3
"""Exact triangular-kernel statistic for the 13-adic tree.

Each surviving representative at depth k has 2 children at depth k+1.
The next digit is recovered using the derivative of the normalized map,
so the search uses O(k*2**k) modular operations. The samples below do
not decide the liminf condition in the report.
"""
from sys import argv

WORD = (8, 11, 16, 13, 16, 11, 8, 13)
ROOTS = ((4, 11), (6, 9))


def data(depth):
    # Starting precision 13**(depth+1). Consume each division by 13.
    modulus = 13**(depth+1)
    out = []
    for i in range(4*depth):
        a, c = WORD[i % 8], WORD[(i+1) % 8]
        if a == 13:
            modulus //= 13
        inv = 1 if a == 13 else pow(a, -1, modulus)
        out.append((c, inv, modulus, inv % 13, a == 13))
    return out


def lift(x, steps, depth):
    # H(x+t*13^depth) = H(x) + t*slope mod 13 after depth blocks,
    # where the denominators 13 have been removed in the slope.
    b = x
    slope = 1
    for c, inv, modulus, digit, divide in steps:
        slope = (slope * (2*b+c) * digit) % 13
        if divide:
            assert (b+c) % 13 == 0
            b = b*((b+c)//13) % modulus
        else:
            b = b*(b+c)*inv % modulus
    assert slope != 0
    return tuple((r-b)*pow(slope, -1, 13) % 13 for r in ROOTS[depth % 2])


def brute(x, steps):
    for c, inv, modulus, digit, divide in steps:
        if divide:
            if (x+c) % 13:
                return False
            x = x*((x+c)//13) % modulus
        else:
            x = x*(x+c)*inv % modulus
    return True


def probe(max_depth):
    a, Q = [0], 1
    print('k, size, near zero on circle, triangle numerator, denominator, floor(1000*mass)')
    for k in range(1, max_depth+1):
        steps = data(k-1)
        nxt = [x+Q*t for x in a for t in lift(x, steps, k-1)]
        if k <= 9:
            trial = data(k)
            assert sorted(nxt) == sorted(x+Q*t for x in a for t in range(13)
                                         if brute(x+Q*t, trial))
        a, Q = nxt, Q*13
        H = 2**k
        assert len(a) == H
        if k <= 16:
            assert set(a) == {(-11-x) % Q for x in a}
        vals = [Q-H*min(x, Q-x) for x in a if H*min(x, Q-x) < Q]
        T = sum(vals)
        print(k, H, len(vals), T, Q, 1000*T//Q, flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    probe(int(argv[1]) if len(argv)>1 else 17)
