#!/usr/bin/env python3
"""Finite arithmetic regressions for R2_GROWTH.md. No trajectory model."""
from fractions import Fraction as F
from itertools import product
from math import gcd, prod
from random import Random

from root_growth import crt, primes_to


def bootstrap():
    # y=a_j/H, z=a_{j+1}/H. At u=3 require z>eta and 3z<2y.
    count = 0
    for D in (F(2), F(3), F(4), F(22, 5), F(449, 100)):
        eta = (F(2, 9) + 1/D)/2
        rho = 2/(9*eta)
        assert rho < 1 and 2/eta < 9
        c, steps = F(1), 0
        while c >= 1/D:
            assert c/(5*eta) < rho*c == c/(3*3*eta/2)
            c *= rho
            steps += 1
        print(f'D={D}, eta={eta}, rho={rho}, finite descent steps={steps}')
        for u in range(3, 20, 2):
            for t in range(10, 61):
                y = F(t, 60)
                if y <= eta or (u == 3 and 2*y <= 3*eta):
                    continue
                assert 1/(u*y) < rho
                count += 1
    print('sample cofactor inequalities', count)


def improved_jump():
    primes = primes_to(1200)
    rng = Random(12345)
    pairs, checks = 0, 0
    for J in range(3, 526, 2):
        for k in range(1, min(6, J-2)+1):
            rules = []
            for h in range((k-1)//2+1):
                choices = [p for p in primes if (J-2*h) % p == 0]
                if len(choices) < k-2*h:
                    break
                rules.extend((h, l, p) for l, p in enumerate(choices[:k-2*h], 1))
            else:
                assert len(set(p for h, l, p in rules)) == len(rules)
                m = J-k
                aux = [p for h, l, p in rules]
                # This inequality checks every possible large crossing jump,
                # independently of the actual large-prime congruences.
                start = crt([l for h, l, p in rules], aux)
                for h in range((k-1)//2+1):
                    jump = J - 2*h
                    for l in range(1, jump-m+1):
                        assert gcd(start-l, jump) > 1
                        checks += 1
                # Include the full large-prime product on selected examples.
                if J <= 25 or J == 105:
                    large = rng.sample([p for p in primes if p > J], m)
                    z = crt([l for h, l, p in rules]+list(range(0, -m, -1)),
                            aux+large)
                    assert large[0] <= z < prod(aux)*prod(large)
                    for l, step in product(range(1, J+1), range(1, J+1, 2)):
                        if l <= step:
                            assert (gcd(z-l, step) > 1 or
                                    gcd(z-l+step, prod(large)) > 1)
                pairs += 1
                if k >= 3:
                    print('improved J,k,m,A', J, k, m, prod(aux))
    print('fixed-jump pairs and landing tests', pairs, checks)


def taper_test():
    # Integer-scaled weights check weighted signed (12) literally. Artificial
    # inputs include negative defects of arbitrarily large magnitude.
    rng = Random(282)
    cases = 0
    for m in range(2, 24):
        weights = [(1 << (m-1-r))-1 for r in range(m-1)]
        S = (1 << m)-1
        assert sum(weights) == S-m
        for L in (1, 2, 8):
            n = 97
            removed = {-1, *range(n-m+1, n+1), *rng.sample(range(n-m+1), 4)}
            w = [min(L, min(abs(i-j) for j in removed)) for i in range(n)]
            h = [rng.randrange(2**64) for _ in range(n)]
            defects = [rng.randrange(-2**63, 2) for _ in range(n)]
            for i in range(n):
                assert abs(w[i]-(w[i-1] if i else 0)) <= 1
            lhs = 0
            for i in range(n-m+1):
                value = S*h[i] - sum(h[i:i+m])
                value -= sum(c*defects[i+r] for r, c in enumerate(weights))
                lhs += w[i]*value
            rhs = ((S-m)*L + m*(m-1)//2)*sum(h)
            # w[i-r] has no right-edge loss since only valid starts contribute.
            rhs -= (S-m)*(L*sum(defects) - (L*n-sum(w)))
            assert lhs <= rhs
            cases += 1
    print('signed taper cases', cases)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    bootstrap()
    improved_jump()
    taper_test()
