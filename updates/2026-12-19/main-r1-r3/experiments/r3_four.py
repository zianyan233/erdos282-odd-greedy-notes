"""Exact small-prime verification for the geometric gaps in R3_FOUR.md."""
from math import isqrt
from fractions import Fraction
from collections import Counter


def primes(a, b):
    return [p for p in range(a, b+1) if p >= 2 and all(p % i for i in range(2,isqrt(p)+1))]


def good(t, triple):
    # 2^t * p^Z. Find the largest member below sqrt(2).
    A = 1 << t
    lows, highs = [], []
    for p in triple:
        w = 1
        while A*A >= 2*w*w:
            w *= p
        u = Fraction(A, w)
        assert u*u < 2 < p*p*u*u
        # The power just before u is smaller than 1/2 since p >= 3.
        assert 2*u < p
        if 1 <= 2*u and u <= 1:
            return False
        lows.append(u)
        highs.append(p*u)
    return min(highs) > 2 * max(lows)


def independent(t, triple):
    # Enumerate all powers relevant to the interval [1/2, 2 sqrt(2)].
    A = 1 << t
    ls = []
    for p in triple:
        # u with negative exponent of p has denominator p^i, i >= 1.
        # p^0 and all positive exponents are too large at the finite shifts t >= 5.
        assert A > 3
        w = 1
        while w <= 2*A:
            if A <= w:
                return False
            if A*A < 8*w*w:
                ls.append(Fraction(A,w))
            w *= p
    return not any(v*v < 2 < w*w and w < 2*v for v in ls for w in ls)


if __name__ == "__main__":
    for q, top, options, counts in [(5,64,(5,21,35,70),(4,6,4,1)),
                                     (7,2048,(10,13,18,24),(107,196,1,1))]:
        hits = Counter()
        for r in primes(q+1,top):
            triple = [3,q,r]
            covers = [t for t in options if good(t,triple)]
            assert covers and covers == [t for t in options if independent(t,triple)]
            hits[covers[0]] += 1
        assert tuple(hits[t] for t in options) == counts
        print("3,",q,", r <=",top, "first successful shift counts", [(t,hits[t]) for t in options])
    for t, triple in [(1,(5,7,11)),(2,(3,11,13)),(5,(3,5,67)),(10,(3,7,2053))]:
        assert good(t,triple)
    print("PASS all 320 finite four-prime cases by both tests and the four generic boundary examples")
