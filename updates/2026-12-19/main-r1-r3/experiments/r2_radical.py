"""Rule out a repeated leading prime in the full dyadic array.

A word records each coefficient by its time label. A negative first
appearance is a square. All eliminations require an integer certificate.
See R2_RADICAL.md for the extension rule and the row inequalities.
"""
from fractions import Fraction
from scipy.optimize import linprog
import numpy as np

U, V = 144449, 100000


def check_constants():
    L = Fraction(U, V)
    m = 2*(1-1/L)
    m2 = 4*(L-1)/(2*L-1)
    assert m > Fraction(1, 2) and m2 > m and 3*(L-1) > 1
    assert (3*L+1)*m2/4 >= L*m
    assert (3*L+1)*L*m/2 > 2 and (L+2)*m > 2
    # An infinite array showing the obstruction for a slightly smaller L.
    lo, hi = Fraction(144448, 100000), L
    assert 8*lo**3-16*lo-1 < 0 < 8*hi**3-16*hi-1
    # Outward intervals for the first ten entries of the word in section 4.
    A = (1/hi, 1/lo)
    Z = (2/hi**2, 2/lo**2)
    X = (1-1/(4*lo), 1-1/(4*hi))

    def scale(I, d):
        return I[0]/d, I[1]/d

    def complement(I):
        return 1-I[1], 1-I[0]

    terms = [A, scale(Z, 2), complement(A), scale(X, 4), (Fraction(1, 8),)*2,
             (Fraction(1, 16),)*2, scale(complement(X), 4), scale(Z, 32),
             scale(complement(Z), 2), scale(X, 64)]
    for j in (1, 2, 3, 4, 8):  # the four other ratios equal the cubic root
        assert terms[j][0] > hi*terms[j+1][1] > 0


def rows(word):
    """Rows A*y <= b for logarithms y_j of the bases, scaled by D_0."""
    n = len(word)
    e = [2 if t < 0 else 1 for t in word]
    for j, exponent in enumerate(e):
        row = {j: exponent*(U+V)+U-V}
        if j:
            row[j-1] = -2*V
        yield row, 2*V if j == 0 else 0
    for label in range(1, max(map(abs, word))+1):
        scale = 1 << (label-1)
        indices = [j for j, t in enumerate(word) if abs(t) == label]
        yield {j: scale*e[j] for j in indices}, 1
        first = indices[0]
        yield {first: -scale*(V+(U-V)*e[first])}, -2*(U-V)
    row = {j: -(U-V)*e[j] for j in range(n)}
    row[n-1] -= V
    yield row, -2*(U-V)


def refuted(word):
    system = list(rows(word))
    n = len(word)
    matrix = np.zeros((len(system), n))
    for i, (terms, _) in enumerate(system):
        for j, coeff in terms.items():
            matrix[i, j] = coeff
    result = linprog([rhs for _, rhs in system], A_ub=-matrix.T,
                     b_ub=np.zeros(n), A_eq=np.ones((1, len(system))), b_eq=[1.],
                     method='highs', options={'dual_feasibility_tolerance': 1e-9,
                                              'primal_feasibility_tolerance': 1e-9})
    if not result.success or result.fun >= 0:
        return False
    # Recheck the proposed contradiction on [0,1]^n using only Python ints.
    total = [0]*n
    bound = 0
    for proposal, (row, rhs) in zip(result.x, system, strict=True):
        weight = max(0, round(float(proposal)*(1 << 52)))
        for j, coeff in row.items():
            total[j] += coeff*weight
        bound += rhs*weight
    return sum(min(x, 0) for x in total) > bound


def main():
    assert __debug__
    check_constants()
    active = [(1,), (-1,)]
    counts = []
    rejected = 0
    while active:
        assert len(active[0]) <= 35 and len(active) < 3000
        live = [w for w in active if not refuted(w)]
        counts.append(len(live))
        rejected += len(active)-len(live)
        active = []
        for w in live:
            k = max(map(abs, w))
            active.extend(w+(j,) for j in [*range(1, k), k+1, -k-1])
    print('Survivors starting with length 1', counts)
    print('PASS square at maximum excluded at lambda', Fraction(U, V),
          'rejections by exact certificates', rejected)


if __name__ == '__main__':
    main()

