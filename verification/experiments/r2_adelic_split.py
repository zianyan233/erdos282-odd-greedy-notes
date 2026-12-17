#!/usr/bin/env python3
"""Other inverse layers and balanced splitting, R2_ADELIC.md section 7."""
from math import isqrt, prod

A = (8, 11, 16, 13, 16, 11, 8, 13)
C = (19, 20, 29, 20, 19, 34, 25, 34)
D = (16, 19, 32, 29, 26, 23, 34, 29)


def prime(p):
    return p > 1 and all(p % i for i in range(2, isqrt(p)+1))


def g(a, b, sign, x):
    return x*x+(a+sign*b)*x+(1 if sign == -1 else 2)*a*b


def verify_split(name, W, extra):
    a, b, c = W[0], W[7], W[1]
    assert prime(b) and prime(c) and b != c
    assert a in (8, 16) and W[2] == 2*a and c == 3*a-b
    assert (a-b)**2-4*a*b == (a+b)**2-8*a*b < 0
    # Degree at most 4. Equality at 5 points proves the identity.
    for x in range(5):
        y = x*(x+a)
        assert g(a, b, -1, x)*g(a, b, 1, x) == y*(y+b*c)+2*a*a*b*b
    assert 6*b-a == 2*prod(extra)
    for p in extra:
        assert prime(p) and prod(W) % p != 0
        image = set(range(p))
        for i in (7, 0, 1, 2, 3, 4, 5, 6):
            image = {x*(x+W[(i+1) % 8])*pow(W[i], -1, p) % p for x in image}
        assert all((2*x+a) % p for x in image)
        print(name, 'phase 7 return modulo', p, 'image', sorted(image))
    print(name, 'split discriminant', (a-b)**2-4*a*b,
          'possible leading ratios', c*a//4, 'or', c, '/', a//4)


def orbit(W, j, p, n):
    z = -W[(j+1) % 8]**2*pow(4*W[j], -1, p) % p
    for t in range(j+1, j+1+n):
        yield t % 8, z
        z = z*(z+W[(t+1) % 8])*pow(W[t % 8], -1, p) % p


def check(name, W, primes, pre, period):
    assert all(prime(p) and prod(W) % p for p in primes)
    for j in range(8):
        assert W[(j+1) % 8]**2 < 4*W[j]*W[(j+2) % 8]
    count = [0, 0, 0]
    for j in range(8):
        orbits = {p: list(orbit(W, j, p, pre+period+1)) for p in primes}
        for u in orbits.values():
            assert u[pre] == u[pre+period]
        for k in range(pre+period):
            i = (j+1+k) % 8
            if k and not (W == D and j == 7 and k == 1):
                assert any(pow(W[i-1]*(v[k][1]+W[(i+1) % 8]), (p-1)//2, p) == p-1
                           for p, v in orbits.items())
                count[0] += 1
            if W == D and i == 7:
                for index, sign in enumerate((-1, 1), 1):
                    assert any(pow(g(W[0], W[7], sign, v[k][1]), (p-1)//2, p) == p-1
                               for p, v in orbits.items())
                    count[index] += 1
    print(name, 'nonsquare tests', count, 'equal critical states at', pre,
          pre+period, 'modulo', primes)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    verify_split('A', A, (5, 7))
    verify_split('D', D, (79,))
    check('C', C, (13, 163, 89, 61, 167, 181, 7), 74, 16)
    check('D', D, (53, 67, 151, 173, 71, 61, 31, 11), 61, 8)
