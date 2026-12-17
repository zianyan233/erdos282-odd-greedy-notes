#!/usr/bin/env python3
"""Reproducible exclusion certificate for bounded reduced odd-greedy tails.

Only necessary conditions are propagated.  Each edge carries a cancellation g,
and each vertex carries the current reduced numerator.  No numerical cutoff
on denominators is used.  The graph can overestimate possible trajectories.
"""
from collections import Counter, deque
from functools import cache
from math import gcd
from sys import argv

WORD = (8, 11, 16, 13, 16, 11, 8, 13)
PHASE = {(a, WORD[(i+1) % 8], 1): i for i, a in enumerate(WORD)}


def options(a, bound):
    for c in range(2, min(bound+1, 2*a)):
        if (a+c) % 2 == 0:
            continue
        for g in range(1, (2*a-1)//c+1, 2):
            if gcd(a, g*c) == 1:
                yield c, g


@cache
def prime(m):
    p = next(p for p in range(2, m+1) if m % p == 0)
    while m % p == 0:
        m //= p
    assert m == 1
    return p


@cache
def advance(m, residues, a, c, g):
    """One exact local image of entire residue classes, then truncate to m."""
    p = prime(m)
    h = gcd(m, a*g)
    d = gcd(m, 2*a)
    assert (a*g//h) % p and (2*a//d) % p
    inv = pow(a*g//h, -1, m)
    r = c*g
    values = set()
    for x in residues:
        if (x + r - a) % d or (2*a % p == 0 and x % p == 0):
            continue
        # The result mod m only depends on the source mod m*h.
        for b in range(x, m*h, m):
            z = b*(b+r)
            if z % h:
                continue
            y = z//h * inv % m
            if 2*c % p != 0 or y % p != 0:
                values.add(y)
    return tuple(sorted(values))


def refine(graph, moduli):
    """Forget the old history at an arbitrary vertex, then propagate new factors."""
    label, out = graph
    initial = tuple(tuple(range(m)) for m in moduli)
    states = [(v, initial) for v in range(len(out))]
    index = {state: j for j, state in enumerate(states)}
    nodes, edges = [], []
    # Iterating a list in Python visits each appended state exactly once.
    for v, residues in states:
        a = label[v]
        nodes.append(a)
        row = []
        for w, g in out[v]:
            c = label[w]
            target = []
            for m, subset in zip(moduli, residues):
                image = advance(m, subset, a, c, g)
                if not image:
                    break
                target.append(image)
            else:
                key = (w, tuple(target))
                dst = index.get(key)
                if dst is None:
                    dst = index[key] = len(states)
                    states.append(key)
                row.append((dst, g))
        edges.append(row)
    advance.cache_clear()
    return nodes, edges


def trim(graph, sources):
    """Delete all sources or all sinks repeatedly. Return core and number of rounds."""
    label, out = graph
    back = [[] for _ in out]
    for v, row in enumerate(out):
        for w, g in row:
            back[w].append((v, g))
    links, reverse = (out, back) if sources else (back, out)
    degree = list(map(len, reverse))
    queue = deque((v, 1) for v, d in enumerate(degree) if d == 0)
    rounds = 0
    while queue:
        v, rounds = queue.popleft()
        for w, _ in links[v]:
            degree[w] -= 1
            if degree[w] == 0:
                queue.append((w, rounds+1))
    kept = [v for v, d in enumerate(degree) if d]
    renumber = {v: i for i, v in enumerate(kept)}
    return ([label[v] for v in kept],
            [[(renumber[w], g) for w, g in out[v] if degree[w]] for v in kept]), rounds


def phase_check(graph):
    """Check every surviving edge and every pair of consecutive edges."""
    label, out = graph
    wrong = Counter()
    for v, row in enumerate(out):
        for w, g in row:
            edge = (label[v], label[w], g)
            if edge not in PHASE:
                wrong[edge] += 1
                continue
            for u, h in out[w]:
                if PHASE.get((label[w], label[u], h)) != (PHASE[edge]+1) % 8:
                    wrong[edge + (label[u], h)] += 1
    return wrong


def shape(graph):
    return (len(graph[0]), sum(map(len, graph[1])))


def certify(bound):
    assert 2 <= bound <= 31
    labels = list(range(2, bound+1))
    graph = labels, [[(c-2, g) for c, g in options(a, bound)] for a in labels]
    base = [32, 27, 25] + [p for p in (7, 11, 13, 17, 19, 23, 29, 31) if p <= bound]
    print(f'B={bound}   states/edges   core states/edges   left/right trimmed')
    left = right = 0
    for moduli in [base, [49, 169, 243, 625], [1024, 289, 961]]:
        graph = refine(graph, moduli)
        before = shape(graph)
        graph, r = trim(graph, sources=False)
        graph, l = trim(graph, sources=True)
        # Removing a source never deletes an outgoing edge from a retained vertex.
        left += l
        right += r
        print(moduli, before, shape(graph), (l, r), flush=True)
        wrong = phase_check(graph)
        if not wrong:
            print(f'certified: discard {left} initial and {right} final edges; '
                  f'all interior labels follow {WORD}, g=1')
            return left, right
    print('unresolved edge patterns', len(wrong), sorted(wrong.items())[:12])
    return None


if __name__ == '__main__':
    for B in map(int, argv[1:] or (16, 25, 30, 31)):
        result = certify(B)
        if B <= 31:
            assert result is not None
