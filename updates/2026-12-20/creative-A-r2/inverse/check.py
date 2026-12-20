"""Exact finite checks of the quadratic identities and critical orbit separation."""
from fractions import Fraction
from math import gcd


def valuation(value, prime):
    def exponent(n):
        count = 0
        while n % prime == 0:
            n //= prime
            count += 1
        return count
    if not value:
        return float("inf")
    return exponent(value.numerator) - exponent(value.denominator)


def first_prime(n):
    return next(p for p in range(2, n + 1) if n % p == 0)


def replay(a, b, length):
    critical = []
    pairs = 0
    seen = 0
    initial = Fraction(a, b)
    total = Fraction()
    for _ in range(length):
        d = (b + a - 1) // a
        d += (d % 2 == 0)
        assert d >= 5 and (d - 2) * a < b <= d * a and b % 2 == 1
        r = a * d - b
        if not r:
            break
        g = gcd(r, b * d)
        D = a * g
        assert gcd(a, r) == 1 and a > 1
        assert (2 * b + r)**2 == 4 * D * (b * d // g) + r**2
        total += Fraction(1, d)
        critical.append((first_prime(a), -Fraction(r, 2)))
        for i, (p, x) in enumerate(critical):
            for _, y in critical[i + 1:]:
                assert valuation(x, p) < valuation(y, p)
                pairs += 1
        critical = [(p, x * (x + r) / D) for p, x in critical]
        for i, (p, x) in enumerate(critical):
            assert valuation(x, p) < -valuation(2, p)
            for _, y in critical[i + 1:]:
                assert valuation(x, p) < valuation(y, p)
                pairs += 1
        assert len(set(x for _, x in critical)) == len(critical)
        a, b = r // g, b * d // g
        assert initial - total == Fraction(a, b)
        seen += 1
    return seen, pairs


if __name__ == "__main__":
    runs = [replay(a, b, 7) for b in range(7, 132, 2)
            for a in range(2, (b-1)//3 + 1) if gcd(a, b) == 1]
    print("Reduced starts", len(runs))
    print("Exact quadratic steps", sum(n for n, _ in runs))
    print("Distinct critical orbit comparisons", sum(n for _, n in runs))
    print("All checks passed. This finite replay does not prove termination.")
