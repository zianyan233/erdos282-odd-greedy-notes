"""Verify the residue tables of R3_WILDCARD.md by direct substitution."""

rows = (
    (13, 11, 1, (4, 7, 9, 3)),
    (13, 11, 5, (1, 10, 2, 6)),
    (13, 13, 3, (6, 8, 1, 5)),
    (13, 13, 7, (4, 1, 11, 10)),
    (53, 11, 1, (6, 7, 2, 3)),
    (53, 11, 5, (3, 10, 9, 6)),
    (53, 53, 3, (1, 14, 28, 45)),
    (53, 53, 7, (7, 29, 3, 37)),
)
for q, prime, phase, residues in rows:
    word = (8, 11, 16, q, 16, 11, 8, q) * 2
    assert word[phase] % prime == 0
    assert (residues[-1] + word[phase + 5]) % prime == 0
    assert all(0 < b < prime for b in residues)
    for i, (b, c) in enumerate(zip(residues, residues[1:]), phase + 1):
        a, e = word[i:i+2]
        assert a % prime
        assert (b*(b+e) - a*c) % prime == 0
        assert (2*b+e) % prime
print("PASS three-prime words, all eight residue paths and 24 simple roots")

for h in (1, 2):
    for k in range(1, 16, 2):
        for z in range(1, 16, 2):
            start = 2**h*k
            r = start*z % 16
            for j in range(2**h):
                index = start+j
                if j:
                    factor = index & -index
                    assert r % factor == 0 and factor <= 2
                    z = (r//factor) * pow(index//factor, -1, 16) % (16//factor)
                    assert z % 2
                value = r + z*z
                r = (value+4*value*value) % 16
            assert r % (4 if h==1 else 8) == 0
            if k % 4 == 1:
                assert r % (2**(2*h)) == 0
print("PASS dyadic subblock induction, all endpoint residues modulo 16")

# Exact arithmetic for the cancellation-15 period.
from math import gcd, isqrt

assert __debug__
p = 241
q = 23
for prime in (p, q):
    assert all(prime % t for t in range(2, isqrt(prime)+1))

M = 2**1433
X = p**181
Y = q**317
A = p**35 * q**256
word = [M//2, X, M, Y, 2*X, Y, 2*M, A] * 2
g = [1, 1, 1, 3, 1, 1, 1, 15] * 2

assert 587*M < 1000*X < 588*M
assert 1957*M < 1000*Y < 1958*M
assert 3953*M < 1000*A < 3954*M
for t in range(8):
    assert 0 < g[t]*word[t+1] < 2*word[t]
    assert gcd(word[t], g[t]*word[t+1]) == 1
    assert (word[t]+word[t+1]) % 2 == 1

paths = {
    p: {1: (143, 181, 138), 4: (11, 233, 240), 7: (115, 32)},
    q: {3: (1, 7), 5: (11, 9), 7: (19, 22, 17, 16)},
}
for prime, by_start in paths.items():
    assert set(by_start) == {i for i in range(8) if word[i]%prime == 0}
    for start, bs in by_start.items():
        end = start+len(bs)
        assert word[end] % prime == 0
        assert (bs[-1]+g[end]*word[end+1])%prime == 0
        assert all(0 < b < prime for b in bs)
        for i, (b,c) in enumerate(zip(bs, bs[1:]), start+1):
            assert (word[i]*g[i]) % prime
            assert (b*(b+g[i]*word[i+1])-word[i]*g[i]*c) % prime == 0
            assert (2*b+g[i]*word[i+1])%prime

assert (X%32,Y%32,A%32)==(17,23,17)
assert (-15*A*X)%8 == (-X*Y)%8 == 1
assert (-Y*A)%32 == 5**2
assert (2*X*11**2-Y*11)%16 == 5
assert ((3*X)**2+3*Y*(2*X*11-Y))%32 == 4
print("PASS cancellation 15, all eight exact size and reduction tests, six odd-prime paths and all dyadic lift conditions")
