"""Check the fixed residue classes and all root paths of R3_FIVE.md."""
from math import gcd

a = [8*11, 7**2*17**2, 8*31, 7*17, 8*11, 7**2*17, 8*31**7, 7*17**2]
for i, term in enumerate(a):
    assert gcd(term, a[(i+1)%8]) == 1
    if i%2 == 0:
        assert term % 8 == 0
        assert a[(i+1)%8]*a[(i+3)%8] % 8 == 7
        for prime in (7, 17):
            assert (-term*a[(i+2)%8]) % prime in {n*n%prime for n in range(1,prime)}
for j,(p,x,y,z) in enumerate([(11,6,7,4),(31,6,5,30),(11,4,7,2),(31,11,16,30)]):
    A,B,C,Z,D = [a[(2*j+i)%8]%p for i in range(1,6)]
    assert Z == 0 and a[2*j] % p == 0
    assert (x*(x+B)-A*y)%p == (y*(y+C)-B*z)%p == (z*z+C*D)%p == 0
    assert (2*x+B)*(2*y+C)*(2*z)*x*y*A*B*C*D % p
    assert 30 % (p-1) == 0
    print('phase', 2*j, 'prime', p, 'residues', (A,B,C,D), 'derivatives',
          ((2*x+B)%p,(2*y+C)%p,2*z%p))
print("PASS independent choices in the five-prime construction")
