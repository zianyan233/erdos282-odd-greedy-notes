#!/usr/bin/env python3
"""Independent finite residue check for the full inverse branches used in REPORT.md."""
A = (8, 11, 16, 13, 16, 11, 8, 13)

def check():
    for t in (1,3,5,7):
        a,r,c = [A[j%8] for j in range(t,t+3)]
        good = []
        for b in range(1,r,2):
            y = (b*(b+r)*pow(a,-1,2*r))%(2*r)
            if (y+c)%(2*r) == r:
                assert y%2 and (2*b+r)%4 == 2 and (2*y+c)%2 == 1
                good.append(b)
        assert good == ([7,9] if r == 16 else [1,7])
        print(f'2 phase={t} modulus={r} regular={good}')
    for p,t,expected in [
        (11,2,[4,5]), (11,6,[1,3,6,8]),
        (13,0,[4,11]), (13,4,[6,9])]:
        good = []
        for x in range(p):
            y = x
            unit = 1
            for k in range(4):
                a,r = A[(t+k)%8],A[(t+k+1)%8]
                unit = unit*(2*y+r)%p
                if k == 3:
                    assert a == p
                    if (y+r)%p == 0 and unit != 0:
                        assert y != 0
                        good.append(x)
                else:
                    y = y*(y+r)*pow(a,-1,p)%p
        assert good == expected
        print(f'{p} phase={t} modulus={p} regular={good}')
    print('regular full-period branch counts 16, 8, 4')
    print('full-period precision multiplier', 2**10*11**2*13**2)

def lyapunov_check():
    from fractions import Fraction
    from math import gcd
    def w(p, e):
        if e == 0:
            return Fraction(1)
        return Fraction(5,2) if p == 3 and e == 1 else Fraction(5)
    cases = 0
    for p in (3,5,7,11,13,17,19,23,29,31,37,41,43,47):
        for B in range(13):
            for D in range(1,13):
                for G in (range(D,2*D+1) if B == D else [min(B,D)]):
                    E = B+D-G
                    loss = w(p,B)/(p**G*w(p,E))
                    assert loss <= (Fraction(2,5) if p**D == 3 else Fraction(1,5))
                    cases += 1
    print('sampled sharp-weight local valuation triples',cases)
    for t in (0,1,10,10**6,10**100):
        a,b = 250*t+8,750*t+25
        assert 3*a < b < 5*a and gcd(a,b) == 1
        g = gcd(5*a-b,5*b)
        assert g == 5 and 5*b//g == b and 5*a-b == 2*a-1
    print('same-denominator asymptotic equality family checked')

if __name__ == '__main__':
    check()
    lyapunov_check()
