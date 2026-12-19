"""Finite prerequisites for the two independent nonsquares in POWERS.md."""
from math import gcd

A = (8, 11, 16, 13, 16, 11, 8, 13)
assert __debug__


def step(i, x, m):
    return x*(x + A[(i+1) % 8])*pow(A[i % 8], -1, m) % m


def across(i, x, m, steps):
    for j in range(i, i+steps):
        x = step(j, x, m)
    return x


def jacobi(a, b):
    assert b % 2 and b > 0
    sign = 1
    a %= b
    while a:
        if a % 2 == 0:
            a //= 2
            if b % 8 in (3, 5):
                sign = -sign
        else:
            if a % 4 == b % 4 == 3:
                sign = -sign
            a, b = b % a, a
    return sign if b == 1 else 0


# A pair runs from an odd phase to the following odd phase.
even = {0: {5}}
odd = {}
for i in (1, 3, 5, 7):
    m = 2*A[(i+1) % 8]
    pairs = [(x, step(i, x, m)) for x in range(1, m, 2)
             if (step(i, x, m)+A[(i+2) % 8]) % m == m//2]
    odd[i] = {x % 8 for x, y in pairs}
    out = {y % 8 for x, y in pairs}
    assert odd[i] == {1, 7} and out == ({3} if i in (1, 5) else {5})
    even[(i+1) % 8] = out
assert {x % 8 for x in range(1, 16, 2) if (x+11) % 16 == 8} == {5}
print("A residues mod 8", even, odd)

# At 11, three unramified steps, then one exact division.
def after(i, x):
    t = across(i, x, 121, 3)
    assert (t+A[(i+4) % 8]) % 11 == 0
    return (t*(t+A[(i+4) % 8])//11) % 11


xs = {x for x in range(1,11) if (across(2,x,11,3)+8)%11 == 0}
ss = {s for s in range(1,11) if (across(6,s,11,3)+16)%11 == 0}
assert xs == {4,5} and ss == {1,3,6,8,10}
assert {after(6,10+11*j) for j in range(11)} == {7}
assert 7 not in xs
ys = {across(2,x,11,2) for x in xs}
zs = {step(6,s,11) for s in ss-{10}}
assert ys == {9} and zs == {6,10}
print("A residues mod 11 at phases 2, 4, 7", xs, ys, zs)

def M(z):
    return z*z-5*z+104


def L(z):
    return z*z+21*z+208


# Two polynomials of degree at most four agreeing at five distinct inputs.
for z in range(5):
    t = z*(z+8)
    assert M(z)*L(z) == t*(t+13*11)+13**2*8*16
assert all(M(z)%11 == 0 and L(z)%11 != 0 for z in zs)
assert M(-8)%13 == L(-8)%13 == 0
for z in odd[7]:
    assert sorted((gcd(M(z),8),gcd(L(z),8))) == [2,4]
assert gcd(M(-4),L(-4)) == 4*5*7
for p in (5,7):
    assert (-4)%p not in {across(7,x,p,8) for x in range(p)}
for x in range(1,89,2):
    if x%8 == 3 and x%11 in xs:
        assert jacobi(44,x) == -1
    if x%8 == 5 and x%11 in ys:
        assert jacobi(22,x) == jacobi(8,x) == -1
    if x%8 in (3,5):
        assert jacobi(2,x) == -1
print("A split identity, factors at 2,11,13, common prime exclusion, Jacobi signs PASS")

