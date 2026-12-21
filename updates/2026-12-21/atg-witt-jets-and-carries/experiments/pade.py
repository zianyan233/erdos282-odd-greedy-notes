"""Exact finite Hermite-Padé tests for the scaled wave and two derivatives.

For the formal branch Z=2b G(1/(8b)), the three components are G, Z'/2,
and b Z''/2. The variable of these derivatives is b. Multiplicities give
the number of shifts of each series, including the constant series.
"""
from functools import lru_cache
from math import comb
from residues import WORDS

PRIME = (11, 5, 13, 23, 37)
DEGREES = (2, 4, 8, 12, 16, 24, 32)


@lru_cache(None)
def series(r, i, n):
    # Lane 1's recurrence for G_i^2=(1+8cz) G_{i+1}(8az^2/(1+8cz)).
    if not n:
        return (1,)
    a, c = WORDS[r][i], WORDS[r][(i+1) % 8]
    nxt = series(r, (i+1) % 8, n//2)
    g = [1]
    for k in range(1, n+1):
        s = 8*c if k == 1 else 0
        if k == 2:
            s += 8*a*nxt[1]
        for j in range(2, k//2+1):
            s += nxt[j]*(8*a)**j*(-8*c)**(k-2*j)*comb(k-j-2, k-2*j)
        s -= sum(g[j]*g[k-j] for j in range(1, k))
        assert s % 2 == 0
        g.append(s//2)
    return tuple(g)


def columns(r, multiplicities, extra=0):
    n = sum(multiplicities) + extra
    g = series(r, 0, n-1)
    fs = ([1]+[0]*(n-1), list(g), [(1-k)*v for k, v in enumerate(g)],
          [k*(k-1)*v for k, v in enumerate(g)])
    return [[0]*j+f[:n-j] for f, count in zip(fs, multiplicities) for j in range(count)]


def rank(cols, p):
    # Compute the rank of the transpose, clearing one pivot at a time.
    a = [[x % p for x in col] for col in cols]
    n, length = len(a), len(a[0])
    r = 0
    for i in range(length):
        pivot = next((j for j in range(r, n) if a[j][i]), None)
        if pivot is None:
            continue
        a[r], a[pivot] = a[pivot], a[r]
        inv = pow(a[r][i], -1, p)
        for j in range(r+1, n):
            if a[j][i]:
                f = a[j][i]*inv % p
                for k in range(i, length):
                    a[j][k] = (a[j][k]-f*a[r][k]) % p
        r += 1
    return r


@lru_cache(None)
def centered_series(r, i, n):
    # Independent recurrence in x=u^2 from Pade.coeff.
    if not n:
        return (1,)
    a, c, e = (WORDS[r][(i+j) % 8] for j in range(3))
    K = 16*(2*a*e - c*c)
    nxt = centered_series(r, (i+1) % 8, n//2)
    h = [1]
    for k in range(1, n+1):
        s = K if k == 1 else 0
        for j in range(1, k//2+1):
            s += nxt[j]*(64*a*a)**j*(-K)**(k-2*j)*comb(k-2, k-2*j)
        s -= sum(h[j]*h[k-j] for j in range(1, k))
        assert s % 2 == 0
        h.append(s//2)
    return tuple(h)


def even_center(r, n):
    # u = 1/(8b+4c), H(u) = (1-4cu)*G(u/(1-4cu)).
    # Compare every term of the coordinate change exactly over Z.
    g = series(r, 0, n)
    q = 4*WORDS[r][1]
    assert g[1] == q
    h = centered_series(r, 0, n//2)
    for k in range(2, n+1):
        v = sum(g[j]*comb(k-2, j-2)*q**(k-j) for j in range(2, k+1))
        assert v == (0 if k % 2 else h[k//2])


def check():
    print('Hermite-Padé d', DEGREES, 'matrix size 4d')
    for r, p in enumerate(PRIME):
        even_center(r, 4*max(DEGREES))
        for label, slope in [('balanced', 0), ('affine', 1)]:
            ranks = []
            for d in DEGREES:
                # With m=d/2, carry(1,1,3/4)=1. Use the three central rows.
                cols = columns(r, (d, d-slope, d, d+slope))
                aux = rank(cols, 1000000007)
                assert aux == 4*d-slope, (r, d, slope, aux)
                if slope:
                    more = columns(r, (d, d-1, d, d+1), extra=1)
                    assert rank(more, 1000000007) == 4*d
                ranks.append(rank(cols, p))
            result = 'rank 4d-1, rank 4d with extra row' if slope else 'rank 4d'
            print('cycle', r, label, result, 'mod 1000000007, ranks mod', p, ranks)


if __name__ == '__main__':
    assert __debug__
    check()
