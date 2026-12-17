"""Exact rational bounds for constants in R2_ADELIC and polynomial checks.

No assertion here assumes a Vojta or ATG inequality. For Γ use π<22/7
and γ≤H_n−log n. The logarithm uses the positive atanh series plus a
geometric tail. Output decimals are only for display.
"""
from fractions import Fraction as F
from functools import cache
from math import gcd

@cache
def atanh_log(x):
    assert 1 <= x <= 2
    z = (x-1)/(x+1)
    n = 24
    lo = 2*sum(z**k/k for k in range(1,2*n,2))
    return lo, lo+2*z**(2*n+1)/((2*n+1)*(1-z**2))

@cache
def bounds(x):
    x = F(x)
    assert x >= 1
    k = 0
    while x > 2:
        x /= 2
        k += 1
    a,b = atanh_log(x)
    c,d = atanh_log(F(2))
    return a+k*c, b+k*d

def lo(x):
    return bounds(x)[0]
def hi(x):
    return bounds(x)[1]

def spectral():
    n, scale = 10000,10**13
    gamma = F(sum((scale+j-1)//j for j in range(1,n+1)),scale) - lo(n)
    G = gamma + hi(F(44,7))
    assert G < F(24156,10000)
    octave = 5*lo(2)/4 - (G-3*lo(2)/2+hi(F(3,2))/2)/2
    assert octave > F(76,1000)
    toy = (G-2*lo(2)-lo(F(3,2))/2+hi(F(5,4))/2)/2
    assert toy < F(47,100) < lo(3)/2
    A = 8,11,16,13,16,11,8,13
    c=1
    for i, floor in enumerate([1358,1306,1114,1179]):
        margin = (lo(c*A[i+1])-hi(c*A[i])/2) / (2**i)
        assert margin > F(floor,1000)
        c *= c*A[i]
    K = sum(lo(A[j])/(2**(j+1)) for j in range(4)) + lo(8)/16
    assert K/2-hi(2)/32 > F(1116,1000)
    assert (K-(hi(8)+hi(13**2*8*11)/2-lo(104))/128)/2 > F(112,100)
    assert hi(2)/4 < F(1358-1114,1000)
    def U(s):
        return G - lo(s*s/((s-1)*(3-s)))/2
    assert U(F(3,2))/2 < F(934,1000)
    pair = max((U(x)+2*U(y))/6+hi(2)/3
               for x,y in ((F(9,8),F(2)), (F(3,2),F(9,4))))
    assert pair < F(1068,1000)
    print("Certified lower margin > 0.076 on ratio 2 and > 0.045 on ratio 3.")
    print("Rational upper bounds rounded for display, Γ %.8f, pair %.8f, toy cost %.8f"
          % (float(G),float(pair),float(toy)))

def critical():
    # Reduced symbols for this check include cancellations. The full
    # characteristic-zero argument in the report works for every ceiling.
    symbols = [(a,g*c,g) for a in range(2,65) for c in range(2,2*a)
               for g in range(1,2*a,2) if g*c < 2*a and
               (a+c)%2 and gcd(a,g*c)==1]
    for a,r,g in symbols:
        z = -F(r*r,4*a*g)
        assert z.denominator%a == 0
        for e,s,h in ((8,11,1),(11,16,1),(16,13,1),(32,39,3),(31,18,3)):
            z = z*(z+s)/(e*h)
            assert z.denominator%a == 0
    print("Critical values with a dividing reduced denominator for", len(symbols),
          "symbols through a=64, and five further integral-coefficient divisions.")

def spacing():
    # Rational brackets for beta_0 and all near-boundary strict inequalities.
    a,b = F(1544727,10**6),F(1544728,10**6)
    assert 4*a*a-a-8 < 0 < 4*b*b-b-8
    assert a**3*(a-1)>2 and a**2*(a-1)>1
    assert 2*(1-1/a)>F(1,2) and 4>b**2+b
    assert 4*a>b**3
    print("Dyadic spacing threshold lies in",a,b)
    primes = [n for n in range(7,3001) if all(n%k for k in range(2,int(n**0.5)+1))]
    tests = 0
    for i,p in enumerate(primes):
        for q in primes[i+1:]:
            X = 3*p*(-pow(3*p,-1,q)%q)
            X += p*q*((1-X)*pow(p*q,-1,3)%3)
            X %= 3*p*q
            assert X%p==0 and (X+1)%q==0 and X%3==1
            Z = min(X,3*p*q-1-X)
            z = Z if Z<=p*q else 3*p*q-2-2*Z
            assert p <= z <= p*q
            H = p*p
            while 2*H < z:
                delta = q-2*(H//p)
                assert delta>0 and p*delta**2 >= (p-1)*q
                H *= p
                tests += 1
    print("Conditional arithmetic check of (G8) under z>2H, cases", tests)

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    spectral()
    critical()
    spacing()
