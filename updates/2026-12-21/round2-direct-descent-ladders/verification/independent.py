"""Validate the six initial residue products by backwards exact preimages.

Only data are read from the Lean text. This computation neither imports the
generator nor uses its derivative estimates or multipliers.
"""

from ast import literal_eval
from fractions import Fraction
from math import gcd, lcm, prod
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
src = (root / "lean/Masks.lean").read_text()


def preimage(path, p, final=None):
    """Return a minimal local modulus and its set of compatible residues."""
    N, R = final or ((2, {1}) if p == 2 else (1, {0}))
    for a, c in reversed(list(zip(path, path[1:]))):
        g = 1
        while a % (g * p) == 0:
            g *= p
        # Retain every possible p-adic digit lost in division, no Taylor tests.
        M = g * N
        inv = pow(a // g, -1, N)
        r = (a - c) % (g * (2 if p == 2 else 1))
        step = g * (2 if p == 2 else 1)
        S = {x for x in range(r, M, step) if x * ((x + c) // g) * inv % N in R}
        while M > 1:
            projected = {x % (M // p) for x in S}
            if len(projected) * p != len(S):
                break
            M, S = M // p, projected
        N, R = M, S
    return N, R


def read(a, row):
    term = re.search(rf"def box{a}_{row} : Box := (\[.*?\])\n\n", src, re.S)
    data = literal_eval(term[1])
    for m, r in data:
        assert len(r) == len(set(r)) and all(0 <= j < m for j in r)
    return {m: set(r) for m, r in data}


def check_prior():
    # The old uncovered inputs go 3,...,7. At 7 a multiple of 7 would stop.
    for a in [3, 2]:
        path = list(range(a, 8))
        prior = [preimage(path, p) for p in [2, 3, 5]]
        prior.append(preimage(path, 7, (7, set(range(1, 7)))))
        print(f"Old remainder for {a}/b", [(m, sorted(v)) for m, v in prior])
        assert prior == (
            [(2, {1}), (9, {8}), (5, {2, 4}), (7, {1, 2, 4, 5, 6})]
            if a == 3
            else [(4, {3}), (9, {7, 8}), (5, {1, 3, 4}), (7, {1, 2, 3, 5, 6})]
        )
        for c in range(2, 14, 2):
            N, S = preimage(path + [c], 7)
            if S:
                print(f"At 7, output {c} for input residues {sorted(S)} modulo {N}")
                assert c in (2, 8)


def check_boxes(a):
    periods = []
    counts = []
    boxes = []
    paths = [
        list(range(a, 25)),
        list(range(a, 22)) + [28],
        list(range(a, 18)) + [26, 51],
    ]
    for row, path in enumerate(paths):
        masks = read(a, row)
        exact = dict(preimage(path, p) for p in (2, 3, 5, 7, 11, 13, 17, 19, 23))
        exact.pop(1, None)
        assert masks == exact, (
            a,
            row,
            {m: sorted(v) for m, v in exact.items() if masks.get(m) != v},
        )
        assert lcm(*masks) == prod(masks)
        assert all(
            any(m in old and not old[m] & S for m, S in masks.items()) for old in boxes
        )
        periods.append(prod(masks))
        counts.append(prod(map(len, masks.values())))
        boxes.append(masks)
        print(
            f"{a}/b row {row}   {counts[-1]} / {periods[-1]}",
            [(m, len(R)) for m, R in masks.items()],
        )
    M = lcm(*periods)
    loss = sum((M // m) * n for m, n in zip(periods, counts))
    for population in [M // 2, M // 3] if a == 3 else [M // 2]:
        density = Fraction(population - loss, population)
        print(
            f"period {M}, exceptions {loss}, covered {population - loss} of {population}, "
            f"{density}, {float(density):.9%}"
        )
        if population == M // 2:
            assert density > Fraction(9997, 10000)
        else:
            assert density > Fraction(9995, 10000)
    # Verify that the progression through -1 belongs only to the longest row.
    assert [all(m - 1 in S for m, S in row.items()) for row in boxes] == [
        True,
        False,
        False,
    ]


if __name__ == "__main__":
    check_prior()
    check_boxes(2)
    check_boxes(3)
    print("PASS exact preimage and CRT verification")
