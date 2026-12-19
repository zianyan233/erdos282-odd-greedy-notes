"""Local checks of the two identities in R3_PELL. No infinite start assumed."""
from fractions import Fraction

A = (8, 11, 16, 13, 16, 11, 8, 13)
C = sum(Fraction(x, y) for x, y in zip(A, A[1:] + A[:1]))
assert C == Fraction(2439, 286)
assert C.numerator == 3**2 * 271

def val(z, p):
    assert z
    count = 0
    while z % p == 0:
        count += 1
        z //= p
    return count

checks = 0
for i, a in enumerate(A):
    c = A[(i+1) % 8]
    M = A[i-1]
    for p in (3, 5, 7, 17, 31, 271):
        mod = p**20
        inv = [pow(y, -1, mod) for y in A]
        for h in (1, 2, 3):
            for delta in (True, False):
                # delta uses a p-divisible denominator, eta a p-divisible choice
                b = p**h if delta else a*p**h-c
                z = b % mod
                for r in range(1, max(9, p)+1):
                    for j in range(i, i+8):
                        prev = z
                        z = z * (z + A[(j+1) % 8]) * inv[j % 8] % mod
                    t = b if delta else -b-c
                    L = (z-t) % mod
                    assert ((2*prev+a)**2 - 4*M*L - (a*a+4*M*t)) % mod == 0
                    v = val(L, p)
                    if r == 1:
                        first = v
                        assert first >= 2*h
                        if p not in (3, 271):
                            assert first == 2*h
                    assert v == first + val(r, p)
                    checks += 1
print("PASS full return coefficient", C, "valuation and completed square checks", checks)

