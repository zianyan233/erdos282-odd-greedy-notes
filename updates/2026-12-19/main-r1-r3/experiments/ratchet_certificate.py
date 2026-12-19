"""Exact verification of the repeated-maximum exclusion at lambda = 29/20.

SciPy suggests nonnegative integer multipliers.  Only exact integer
inequalities can discard a word.  A missing or failed suggestion keeps it.
"""
from scipy.optimize import linprog
import numpy as np

def rows(word):
    """Inequalities sum(a[i]*x[i]) <= b, with x=(M_0,...,M_n,ell_0,...,ell_n)."""
    n = len(word)
    k = max(word)
    for j, label in enumerate(word):
        yield {n+j: 1, j: -1}, 0
        if word.index(label) != j:
            yield {j: 1, n+j: -1}, 0
        # 40 ell_prev >= 49 M_j + 9 ell_j, starting with ell_prev <= 1.
        row = {j: 49, n+j: 9}
        if j:
            row[n+j-1] = -40
        yield row, (40 if j == 0 else 0)
    for label in range(k+1):
        scale = 1 << label
        yield {j: scale for j, x in enumerate(word) if x == label}, 1
        yield {word.index(label): -29*scale}, -18
    # 20 ell_last >= 9 (2 - sum of masses shown)
    yield {**{j: -9 for j in range(n)}, 2*n-1: -20}, -18

def refuted(word):
    n = len(word)
    system = list(rows(word))
    # Seek a linear combination with small right side and nonnegative coefficients.
    matrix = np.zeros((len(system), 2*n))
    for i, (terms, _) in enumerate(system):
        for j, coeff in terms.items():
            matrix[i,j] = coeff
    result = linprog([rhs for _,rhs in system], A_ub=-matrix.T,
                     b_ub=np.zeros(2*n), A_eq=np.ones((1,len(system))), b_eq=[1.],
                     method='highs', options={'dual_feasibility_tolerance':1e-9,
                                              'primal_feasibility_tolerance':1e-9})
    if not result.success or result.fun >= 0:
        return False
    # Discard only if an exact integer linear combination of the original
    # rows contradicts the box 0 <= x_j <= 1.
    total = [0]*(2*n)
    bound = 0
    for proposal,(row,rhs) in zip(result.x,system):
        weight = max(0,round(float(proposal)*(1<<52)))
        for j,coeff in row.items():
            total[j] += coeff*weight
        bound += rhs*weight
    return sum(min(t,0) for t in total) > bound

def main():
    active = [(0,1)]
    counts = []
    rejected = 0
    while active:
        assert len(active) < 3000 and len(active[0]) <= 35
        live = [word for word in active if not refuted(word)]
        counts.append(len(live))
        rejected += len(active) - len(live)
        active = [word+(j,) for word in live
                  for j in [*range(max(word)),max(word)+1]]
    print('Survivors from length 2 onward', counts)
    print('Rejected words with exact certificates', rejected)
    print('Repeated maximum excluded for lambda = 29/20')

if __name__ == '__main__':
    main()
