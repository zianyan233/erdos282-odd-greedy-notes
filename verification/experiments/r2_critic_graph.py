#!/usr/bin/env python3
"""Classify infinite numerator tails up to 36, then check local realizability.

Uses the exact prime-power transitions from the first session. A refinement
starts at every vertex with no residue history. Deleting all edges between
distinct strongly connected components preserves a tail of every infinite path.
No upper bound on the denominator or on time is used.
"""

from collections import Counter
from math import gcd
from sys import argv

from symbol_graph import WORD, advance, options, refine, shape

C = (19, 20, 29, 20, 19, 34, 25, 34)
D = (16, 19, 32, 29, 26, 23, 34, 29)
W = (8, 11, 16, 13, 22, 23, 16, 17, 32, 13)
PASSES = (
    (64, 27, 25, 7, 11, 13, 17, 19, 23, 29, 31),
    (49, 169, 243, 625),
    (1024, 289, 961),
    (2401, 729, 2197),
)
COUNTS = (
    ((2706363, 3333505), (71569, 73292)),
    ((697843, 713630), (117838, 120007)),
    ((1052190, 1054924), (64312, 64312)),
    ((551871, 545260), (11424, 11424)),
)


def recurrent(graph):
    """Kosaraju's two traversals, then compact the nonempty components."""
    labels, out = graph
    rev = [[] for _ in out]
    for i, row in enumerate(out):
        for j, _ in row:
            rev[j].append(i)
    seen, ends = set(), []
    for root in range(len(out)):
        if root in seen:
            continue
        stack = [root]
        while stack:
            v = stack.pop()
            if v < 0:
                ends.append(~v)
            elif v not in seen:
                seen.add(v)
                stack.append(~v)
                stack.extend(w for w, _ in out[v])
    assert len(ends) == len(out)
    comp = [-1] * len(out)
    for root in reversed(ends):
        if comp[root] >= 0:
            continue
        stack = [root]
        while stack:
            v = stack.pop()
            if comp[v] >= 0:
                continue
            comp[v] = root
            stack.extend(rev[v])
    # Independently check that every discarded inter-component edge strictly
    # advances a finite topological order. This alone suffices for exclusion.
    rank = {v: i for i, v in enumerate(reversed(ends))}
    kept = []
    for v, row in enumerate(out):
        assert comp[v] >= 0
        for w, _ in row:
            assert rank[comp[v]] <= rank[comp[w]]
        if any(comp[w] == comp[v] for w, _ in row):
            kept.append(v)
    index = {v: i for i, v in enumerate(kept)}
    return ([labels[v] for v in kept],
            [[(index[w], g) for w, g in out[v] if comp[w] == comp[v]] for v in kept])


def primitive_cycles(graph):
    labels, out = graph
    assert all(len(row) == 1 for row in out)
    assert len(labels) == len({row[0][0] for row in out})
    seen, count = set(), Counter()
    for start in range(len(labels)):
        if start in seen:
            continue
        cycle = []
        v = start
        while v not in seen:
            seen.add(v)
            w, g = out[v][0]
            cycle.append((labels[v], g))
            v = w
        assert v == start
        for n in range(1, len(cycle) + 1):
            if cycle[:n] * (len(cycle) // n) == cycle:
                cycle = cycle[:n]
                break
        key = min(tuple(cycle[t:] + cycle[:t]) for t in range(n))
        count[key] += 1
    return count


def decorate(word):
    return tuple((x, 3 if word == W and x == 32 else 1) for x in word)


def certify():
    labels = list(range(2, 37))
    graph = labels, [[(c - 2, g) for c, g in options(a, 36)] for a in labels]
    for moduli, expected in zip(PASSES, COUNTS, strict=True):
        graph = refine(graph, moduli)
        before = shape(graph)
        graph = recurrent(graph)
        print('moduli', moduli, 'reachable', before, 'recurrent', shape(graph), flush=True)
        assert (before, shape(graph)) == expected
    cycles = primitive_cycles(graph)
    assert cycles == {decorate(WORD): 1150, decorate(C): 72,
                      decorate(D): 18, decorate(W): 56}
    for cycle, count in sorted(cycles.items()):
        print('cycles', count, cycle)


def reject_spurious():
    # The feasible residues become empty in the rotation beginning at 13 -> 22.
    cycle, m = decorate(W), 2**14
    residues, counts = tuple(range(m)), []
    for i in range(3, 13):
        a, g = cycle[i % 10]
        c = W[(i + 1) % 10]
        residues = advance(m, residues, a, c, g)
        counts.append(len(residues))
    assert counts == [684, 1368, 556, 704, 352, 1024, 512, 2048, 1024, 0]
    print('W modulo', m, 'surviving residues', counts)
    advance.cache_clear()


def odd_primes(word):
    """All regular segment roots. The segment ending in 25 consumes two digits."""
    n = len(word)
    primes = [p for p in range(3, max(word)+1, 2)
              if all(p % d for d in range(2, p)) and any(x % p == 0 for x in word)]
    for p in primes:
        for start in range(n):
            if word[start-1] % p:
                continue
            regular, critical = [], []
            for x in range(p):
                y, deriv = x, 1
                for k in range(n):
                    j = (start+k) % n
                    a, c = word[j], word[(j+1) % n]
                    deriv = deriv * (2*y+c) % p
                    if a % p == 0:
                        if (y+c) % p == 0:
                            (regular if deriv else critical).append(x)
                        break
                    y = y*(y+c)*pow(a, -1, p) % p
            print('p', p, 'start', start, 'end', j, 'regular', regular, 'critical', critical)
            if word == D and p == 23:
                assert not regular and critical == [1, 2, 15, 16, 19, 21] and start == 6
            else:
                assert regular
            if not critical:
                continue
            # A critical residue needs a second digit test through the next division.
            # A genuine survivor must land at a legal residue of the next segment.
            assert word == D
            target = {(13, 5): 7, (17, 7): 9, (23, 6): 19, (29, 0): 14}[p, start]
            for x in critical:
                for digit in range(p):
                    y = x + p*digit
                    for t in range(n):
                        i = (start+t) % n
                        a, c = word[i], word[(i+1) % n]
                        assert y % p != 0
                        if a % p == 0:
                            assert a % (p*p) != 0 and (y+c) % p == 0
                            assert (y*(y+c)//p)*pow(a//p, -1, p) % p == target
                            break
                        y = y*(y+c)*pow(a, -1, p*p) % (p*p)
            print('D critical images at p', p, 'phase', (i+1) % n, 'residue', target)


def v2(x):
    assert x
    return (x & -x).bit_length() - 1


def two_adic():
    # Every odd-input pair for C gives an odd output.
    for i in range(0, 8, 2):
        a, b, c = C[i], C[i+1], C[(i+2) % 8]
        mod = 2**(1+v2(b))
        for x in range(1, mod, 2):
            y = x*(x+b)*pow(a, -1, mod) % mod
            assert y % 2 and v2(y+c) == v2(b)
    print('C all odd phase-zero inputs admissible at 2')
    # D sends the full 637 mod 4096 ball bijectively onto 125 mod 512.
    center, radius = 637, 12
    radii = [radius]
    for j, a in enumerate(D):
        c = D[(j+1) % 8]
        h, e = v2(a), v2(2*center+c)
        assert center % 2 and v2(center+c) == h and radius > max(h, e)
        radius += e - h
        center = ((center*(center+c)) >> h) * pow(a >> h, -1, 2**radius) % (2**radius)
        radii.append(radius)
    assert (center, radius) == (125, 9) and (637-center) % 2**radius == 0
    print('D 637 mod 4096 -> 125 mod 512, congruence precisions', radii)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with Python assertions enabled')
    if argv[1:] != ['--local-only']:
        certify()
    reject_spurious()
    for w in (C, D):
        assert all(1 < w[i] < 2*w[i-1] and gcd(w[i], w[i-1]) == 1
                   and (w[i]+w[i-1]) % 2 == 1 for i in range(len(w)))
        print('word', w)
        odd_primes(w)
    two_adic()
