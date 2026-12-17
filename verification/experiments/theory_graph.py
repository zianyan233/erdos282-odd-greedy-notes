#!/usr/bin/env python3
"""Exact critical-point exclusion for the local 13-adic denominator maps.

This checks a finite condition for pulling a count through a transient prefix.
No large integer orbit is simulated. Run from the repository root with
python3 experiments/theory_graph.py 16 31
"""
from collections import Counter
from math import gcd
from sys import argv

from symbol_graph import advance, options


def audit(bound):
    assert 2 <= bound <= 31
    p = 13
    moduli = (32, 27, 25, 7, 11, 17, 19, 23, 29, 31, 49, 243, 625, 1024, 289, 961)
    start = tuple(tuple(range(m)) for m in moduli)
    edges = [list(options(a, bound)) for a in range(bound+1)]
    counts = Counter()
    precision = p**8
    half = pow(2, -1, precision)

    def scan(a, x, m, residues, depth, loss):
        # At depth zero only, replace x by the critical point of each map.
        counts[depth, loss] += 1
        assert depth < 45 and loss <= 6
        for c, g in edges[a]:
            r = c*g
            b = x if depth else (-r*half) % precision
            k = gcd(a*g, p)
            assert (a*g) % (p*p) != 0
            if a % p == 0 and (b+r) % p != 0:
                continue
            if k == p and b*(b+r) % p != 0:
                continue
            new_m = m//k
            y = b*(b+r)//k * pow((a*g)//k, -1, new_m) % new_m
            if c % p == 0 and y % p == 0:
                continue
            target = []
            for mod, subset in zip(moduli, residues):
                image = advance(mod, subset, a, c, g)
                if not image:
                    break
                target.append(image)
            else:
                scan(c, y, new_m, tuple(target), depth+1, loss+int(k == p))

    for a in range(2, bound+1):
        scan(a, 0, precision, start, 0, 0)
    max_length = max(i for i, _ in counts)
    max_loss = max(k for _, k in counts)
    print(f'B={bound}: {sum(counts.values())} nodes incl. roots, '
          f'maximum surviving length {max_length}, max 13-adic loss {max_loss}')
    if bound == 31:
        assert (sum(counts.values()), max_length, max_loss) == (181879, 44, 6)
    advance.cache_clear()


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with Python assertions enabled')
    for bound in map(int, argv[1:] or (16, 31)):
        audit(bound)
