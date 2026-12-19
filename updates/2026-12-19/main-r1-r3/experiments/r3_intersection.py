"""Exact arithmetic for the local witnesses in R3_INTERSECTION.md and R3_EXTRA.md."""

from math import gcd

# q, X, Q, P, O, M, u, h, v, d, z, w, two odd-prime discriminants
ROWS = [
    (19, 3**35, 19**13, 2**58, 3**30 * 19**2, 2, 7, 1, 5, 3, 5, 4, 6, 5),
    (31, 3**22, 31**7, 2**36, 3**18 * 31, 4, 11, 1, 1, 13, 6, 11, 5, 8),
    (13, 3**7644, 13**3274, 2**12118, 13**3275, 1, 1, 3, 9, 3, 6, 7, 1, 1),
]


def check(q, X, Q, P, O, M, u, h, v, d, z, w, disc_C, disc_R):
    V, C, R = 2 * Q, 3 * X, P // M
    a = [X, V, C, P, O, R]
    factors = [1, 1, 1, u, h, v]
    assert 64 * 2 * M <= P and R * M == P and R % 64 == 0
    assert (3 * X < 4 * Q < 4 * X) and gcd(u * h * v, 2 * q) == 1
    assert all(x % 2 == i % 2 for i, x in enumerate(a, 1))
    assert all((x % q == 0) == (x in (V, O)) for x in a)
    assert all((x % 3 == 0) == (x in (X, C) or (x == O and q != 13)) for x in a)
    margins = []
    for x, y, g in zip(a, a[1:] + a[:1], factors):
        assert gcd(x, g * y) == 1
        if q != 13:
            assert gcd(x, u * v) == gcd(y, u * v) == 1
        margins.append(2 * x - g * y)
    assert min(margins) > 0

    # Backward simple-root conditions at the two odd support primes.
    if q != 13:
        assert [x % 3 for x in (-v * R * V, -V * P, -u * P * R)] == [1] * 3
    else:
        r = 1094
        assert (r*r + 2*Q*R) % 3**9 == 0 and r % 3 == 2
        assert (R*R + 4*O*r) % 3**9 == 5193
        assert 5193 % 27 == 9 and -V*P % 3 == 1
    assert (M * z * z + u*h) % q == (w * w + 3) % q == 0
    assert (P * P + 12 * X * P * z) % q == disc_C
    assert ((v * X) ** 2 + 4 * v * R * X * w) % q == disc_R
    squares = {t * t % q for t in range(1, q)}
    assert {disc_C, disc_R} <= squares
    assert ((-2) % q in squares) == (M == 2)

    # The dyadic root at C must be fixed modulo 16 before lifting back to V.
    B = (2 * Q * d - 3 * X) * d
    assert d % 2 and (B * B + 3 * X * u * O) % 32 == 0
    assert (Q * Q + X * (2 * Q * d - 3 * X)) % 32 == 4
    assert -h * v * O * X % 8 == 1
    print(f"q={q}  smallest edge margin has {min(margins).bit_length()} bits  local lifts=PASS")


def check_fifteen():
    """Check every lifting residue of the three-level example."""
    X, Y, M, A = 19**483, 317**247, 2**2052, 19**241 * 317**124
    W = [M//2, X, M, Y, 2*X, Y, 2*M, A]
    G = [1, 1, 1, 1, 3, 1, 1, 15]
    for a, c, g in zip(W, W[1:] + W[:1], G):
        assert 2*a > g*c and gcd(a, g*c) == gcd(a, 15) == 1
    for p, row in [
        (19, [3, 18, 13, 3, 12, 2, 17, 2]),
        (317, [211, 3, 60, 182, 19, 159, 189, 200]),
    ]:
        assert all(p % j for j in range(2, p))
        for i, b in enumerate(row):
            j = (i + 1) % 8
            D = G[i] * W[j]
            assert 0 < b < p
            assert (b*(b + D) - G[i]*W[i]*row[j]) % p == 0
            if W[i] % p:
                assert (2*b + D) % p
            else:
                assert (b + D) % p == 0 and W[j] % p
    d = 13
    B = (2*X*d - 3*Y)*d*pow(3, -1, 32) % 32
    assert B % 2 and (B*B + Y*A) % 32 == 0
    assert (X*X + Y*(2*X*d - 3*Y)) % 32 == 4
    assert -X*Y % 8 == -15*A*X % 8 == 1
    print("p=19 q=317  three dyadic levels and cancellation 15  local lifts=PASS")


if __name__ == "__main__":
    for row in ROWS:
        check(*row)
    # Exclusion of O=Q in the second theorem.
    for z in (2, 5, 8):
        for scale in (1, 7, 13):
            test = z * (z**3 + 16 * scale) * pow(4, -1, 9) % 9
            assert (test in {t*t % 9 for t in range(9)}) == (scale == 13)
    print("modulo 9 exclusion=PASS")
    check_fifteen()
