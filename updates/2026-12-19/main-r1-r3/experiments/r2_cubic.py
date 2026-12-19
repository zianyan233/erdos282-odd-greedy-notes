"""Exact checks of two forced prefixes at a rational lower bound on the cubic root.

Use the signed labels of R2_RADICAL.md. The second test has symbol 0 for
unassigned entries from later times. See R2_CUBIC.md for the induction.
"""
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog

U, V = 144448, 100000
ZNUM, HNUM, DEN = 95854, 66347, 100000


def constants():
    L = Fraction(U, V)
    upper = Fraction(144449, 100000)
    assert 8 * L**3 - 16 * L - 1 < 0 < 8 * upper**3 - 16 * upper - 1
    Z = 2 / L**2
    assert Z <= Fraction(ZNUM, DEN) and 16 * (1 - Z) >= Fraction(HNUM, DEN)
    m, m2 = 2 * (1 - 1 / L), 4 * (L - 1) / (2 * L - 1)
    assert m2 > m > Fraction(1, 2) and 3 * (L - 1) > 1
    assert (3 * L + 1) * m2 / 4 >= L * m
    assert (3 * L + 1) * L * m / 2 > 2 and (L + 2) * m > 2


def rows(word, induction):
    """Integer rows A y <= b. Zero entries have exponent one."""
    n = len(word)
    e = [2 if t < 0 else 1 for t in word]
    if induction:
        yield {0: DEN}, ZNUM
    for j in range(int(induction), n):
        row = {j: e[j] * (U + V) + U - V}
        if j:
            row[j - 1] = -2 * V
        yield row, 0 if j else 2 * V
    for k in range(1, max(map(abs, word)) + 1):
        scale = 1 << (k - 1)
        js = [j for j, t in enumerate(word) if abs(t) == k]
        yield {j: scale * e[j] for j in js}, 1
        f = js[0]
        yield {f: -scale * (V + (U - V) * e[f])}, -2 * (U - V)
    # The unshown entries from the full lists alone total at least
    # 2 minus the displayed mass with nonzero labels.
    row = {j: -(U - V) * e[j] for j in range(n) if word[j]}
    row[n - 1] = row.get(n - 1, 0) - V
    yield row, -2 * (U - V)
    if induction:
        # The total unshown mass, including zero labels, is at least
        # 2 + HNUM/DEN minus the displayed mass.
        row = {j: -DEN * (U - V) * e[j] for j in range(n)}
        row[n - 1] -= DEN * V
        yield row, -(2 * DEN + HNUM) * (U - V)


def refuted(word, induction):
    system = list(rows(word, induction))
    n = len(word)
    matrix = np.zeros((len(system), n))
    rhs = np.zeros(len(system))
    scale = []
    for i, (terms, b) in enumerate(system):
        s = max(map(abs, terms.values()))
        scale.append(s)
        for j, a in terms.items():
            matrix[i, j] = a / s
        rhs[i] = b / s
    result = linprog(rhs, A_ub=-matrix.T, b_ub=np.zeros(n),
                     A_eq=np.ones((1, len(system))), b_eq=[1.], method='highs',
                     options={'dual_feasibility_tolerance': 1e-9,
                              'primal_feasibility_tolerance': 1e-9})
    if not result.success or result.fun >= 0:
        return False
    # The optimizer is only a source of proposals. Combine the original
    # rows using nonnegative integers, then evaluate a box lower bound.
    total, bound = [0] * n, 0
    for v, s, (row, b) in zip(result.x, scale, system, strict=True):
        weight = max(0, round(float(v) * (1 << 72) / s))
        for j, a in row.items():
            total[j] += weight * a
        bound += weight * b
    return sum(min(a, 0) for a in total) > bound


def force(induction, pattern, depth):
    active = [(1,)] if induction else [(1,), (-1,)]
    skipped = rejected = 0
    counts = []
    for size in range(1, depth + 1):
        to_test = []
        for w in active:
            assert len(w) == size
            if w[:len(pattern)] == pattern:
                skipped += 1
            elif refuted(w, induction):
                rejected += 1
            else:
                to_test.append(w)
        counts.append(len(to_test))
        active = []
        for w in to_test:
            k = max(map(abs, w))
            choices = [*range(0 if induction else 1, k), k + 1, -k - 1]
            active.extend(w + (j,) for j in choices)
    assert not to_test and skipped == 1
    print('PASS forced word', pattern, 'integer refutations', rejected,
          'remaining unmatched prefixes by depth', counts)


if __name__ == '__main__':
    assert __debug__
    constants()
    force(False, (1, 2, 1, 3, 4, 5, 3, 6), 17)
    force(True, (1, 0, 2, 3, 4, 2, 5), 16)
