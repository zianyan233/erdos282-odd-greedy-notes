#!/usr/bin/env python3
"""Finite certificates for the all-depth inverse factorization in R2_ADELIC.md.

This checks the congruences in the norm argument. Field theory, degree
induction, the local dynamical claims and the height bounds are on paper.
"""
from math import isqrt, prod

A = (8, 11, 16, 13, 16, 11, 8, 13)
PRIMES = (3, 19, 29, 37, 71, 89)
PRE, PERIOD = 29, 48


def critical(j, p, m):
    """(i mod 8, z_i mod p), i=j+1,...,j+m, z_{j+1}=f_j(-A_{j+1}/2)."""
    z = -A[(j+1) % 8]**2 * pow(4*A[j], -1, p) % p
    for i in range(j+1, j+1+m):
        yield i % 8, z
        z = z*(z + A[(i+1) % 8])*pow(A[i % 8], -1, p) % p


def value(kind, i, z):
    if kind == 0:
        return A[i-1]*(z + A[(i+1) % 8])
    return z*z-5*z+104 if kind == 1 else z*z+21*z+208


def test():
    # Every c in the norm test is reduced away from S.
    for p in PRIMES + (41,):
        assert all(p % i for i in range(2, isqrt(p)+1))
        assert prod(A) % p
    # The innermost discriminants and the two exceptional quadratic factors.
    for i in range(8):
        assert A[(i+1) % 8]**2 < 4*A[i]*A[(i+2) % 8]
    assert 5**2 - 4*104 == 21**2 - 4*208 == -391
    # Equality of polynomials of degree at most four checked at five points.
    for z in range(5):
        w = z*(z+8)
        assert (w*(w+11*13) + 16*8*13**2 ==
                value(1, 7, z)*value(2, 7, z))
    counts, witnesses = [0, 0, 0], {p: 0 for p in PRIMES}
    for j in range(8):
        orbits = {p: list(critical(j, p, PRE+PERIOD+1)) for p in PRIMES}
        for u in orbits.values():
            assert u[PRE] == u[PRE+PERIOD]
        for k in range(PRE+PERIOD):
            i = (j+1+k) % 8
            # Linear target after k>=1 more quadratics, or either exceptional
            # quadratic target at phase 7 after k>=0 more quadratics.
            kinds = ([0] if k else []) + ([1, 2] if i == 7 else [])
            for kind in kinds:
                wit = [p for p in PRIMES if
                       pow(value(kind, *orbits[p][k]), (p-1)//2, p) == p-1]
                if (kind, j, k) == (0, 7, 1):
                    assert not wit
                    continue
                assert wit, (kind, j, k)
                witnesses[wit[0]] += 1
                counts[kind] += 1
    print('critical orbit equality at offsets', PRE, PRE+PERIOD,
          'for all starting phases and primes', PRIMES)
    print('nonsquare norm tests (linear, first quadratic, second quadratic)',
          counts, 'first witnesses', witnesses)
    # Toy critical orbit. D at the last step is 1-12=-11.
    p = 41
    z0 = z = -pow(12, -1, p) % p
    rows = []
    for _ in range(2):
        t = 3*(z+1) % p
        rows.append((z, t))
        assert pow(t, 20, p) == p-1
        z = z*(z+1)*pow(3, -1, p) % p
    assert z == z0
    print('toy critical orbit and nonsquare norm factors mod 41', rows)


def dyadic_checks():
    for j in (1, 3):
        for u in range(1, 16, 2):
            w = u*(u+4)*pow(A[j], -1, 16) % 16
            assert w*(16*w + A[j+2]) % 8 == 3
    for x in (3, 11):
        assert (x*(x+16)*pow(13, -1, 16)+11) % 16 == 8
        assert (x*(x+8)*pow(11, -1, 16)+13) % 16 == 0
    print('dyadic return from m=2, e=4 and both forced residues checked')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    test()
    dyadic_checks()
