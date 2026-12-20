#!/usr/bin/env python3
"""Check the exact eliminations in SURFACES.md using symbolic polynomial arithmetic."""
from sympy import Poly, discriminant, expand, gcd, symbols, __version__


def main():
    print('SymPy', __version__)
    u,v,z,t,R = symbols('u v z t R')

    # The trace function is increasing from 2 sqrt(m) or zero up to 2+m/2.
    traces = [(m,T) for m in [-3,-2,-1,1,2,3] for T in range(1,5)
              if T*T>4*m and 2*T < 4+m]
    assert traces == [(-1,1)]
    print('possible (norm,trace)', traces)

    D1 = (z-R)**2 + 8*(2*z-R)
    coeff = Poly((u+v*R)**2-D1,R).rem(Poly(R**2-z**2-1,R))
    assert expand(coeff.nth(1)-2*(u*v+z+4))==0
    P1 = expand(coeff.nth(0).subs(z,-u*v-4))
    assert expand(P1 - ((v*v-1)**2*u*u+8*v**3*u+17*v*v+31)) == 0
    S1 = -v**6 + 3*v**4 + 45*v**2 -31
    assert expand(discriminant(P1,u)-4*S1)==0

    D2 = (1-R)**2 + 8*(2-R)*t*R
    raw = Poly((u+v*R)**2-D2,R)
    assert expand(raw.nth(1)-2*(u*v-8*t+1))==0
    P2 = expand((64*(raw.nth(0)*(1-t**2)+raw.nth(2))).subs(t,(u*v+1)/8))
    assert expand(P2-((u**2-1)*(63-2*u*v-u**2*v**2)+64*(v**2+u*v)))==0
    S2 = u**6-3*u**4-45*u**2+63
    assert expand(discriminant(P2,v)-256*S2)==0
    for polynomial,x in [(S1,v),(S2,u)]:
        assert gcd(polynomial,polynomial.diff(x))==1
        print('squarefree sextic',polynomial)
    for polynomial,x in [(P1,u),(P2,v)]:
        f=Poly(polynomial,x)
        assert gcd(gcd(f.nth(0),f.nth(1)),f.nth(2))==1

    p,a,b,c,n = 43,4,1,-1,13
    q = (2*a*n+b)%p
    assert (a*n*n+b*n+c)%p==0 and q==19
    roots = [r for r in range(p) if (r*r-q*q+a*a)%p==0]
    disc = [((a-q)**2+8*(2*a-q)*r)%p for r in roots]
    assert roots==[1,42] and disc==[8,12]
    assert set(disc).isdisjoint({j*j%p for j in range(p)})
    print('quadratic example at p = 43, second discriminants',disc,'both nonsquares')
    print('symbolic checks passed')


if __name__=='__main__':
    main()
