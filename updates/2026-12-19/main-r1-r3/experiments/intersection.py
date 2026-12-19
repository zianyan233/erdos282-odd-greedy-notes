#!/usr/bin/env python3
"""Finite data and rigorous constants for INTERSECTION.md. No numerical floats."""
from fractions import Fraction as F
from math import comb

A = (8, 11, 16, 13, 16, 11, 8, 13)
C = (19, 20, 29, 20, 19, 34, 25, 34)
D = (16, 19, 32, 29, 26, 23, 34, 29)
WORDS = {'A': A, 'C': C, 'D': D}
# p, word, start, steps, (root, derivative, second derivative, kappa), critical images
BLOCKS = [
    (13, 'A', 0, 4, [(4,12,6,7), (11,1,6,7)], {}),
    (13, 'A', 4, 4, [(6,2,8,11), (9,11,8,11)], {}),
    (13, 'D', 5, 8, [(6,3,2,7), (12,10,2,7)], {9:7}),
    (29, 'C', 3, 8, [(14,20,13,7), (25,9,13,7)], {}),
    (29, 'D', 0, 4, [(14,14,20,7), (25,15,20,7)], {5:14}),
    (29, 'D', 4, 4, [(9,21,19,21), (26,8,19,21)], {}),
    (11, 'A', 0, 2, [(2,3,2,1), (9,8,2,1)], {}),
    (11, 'A', 2, 4, [(4,5,8,1), (5,6,8,1)], {}),
    (11, 'A', 6, 4, [(1,10,2,9), (3,3,8,4), (6,8,8,4), (8,1,2,9)], {10:7}),
]


def jet(p, w, s, length, x, modulus):
    """Compute P, P', P'' modulo modulus. Divide final divisor by p on active blocks."""
    y, d, e = x, 1, 0
    for k in range(length):
        a, c = w[(s+k)%8], w[(s+k+1)%8]
        if a % p == 0:
            assert k == length-1
            a //= p
        inv = pow(a, -1, modulus)
        pre = (y+c) % modulus
        y, d, e = (v*inv % modulus for v in
                   (y*(y+c), d*(2*y+c), 2*d*d + e*(2*y+c)))
    return y, d, e, pre


def odd_blocks():
    all_roots = {}
    for p, name, s, steps, expected, bad in BLOCKS:
        w = WORDS[name]
        assert w[(s+steps-1)%8] % p == 0
        roots, critical = [], {}
        for x in range(p):
            y, d, e, last = jet(p, w, s, steps, x, p)
            if last:
                continue
            assert not y
            if d:
                roots.append((x, d, e, -e*pow(d, -2, p)%p))
            else:
                lifts = [jet(p, w, s, steps, x+t*p, p*p)[0] for t in range(p)]
                assert all(v%p == 0 for v in lifts)
                images = {v//p for v in lifts}
                assert len(images) == 1
                critical[x] = images.pop()
        assert roots == expected and critical == bad
        for x, _, _, kappa in roots:
            assert kappa
            partner = (-x-w[(s+1)%8])%p
            assert [z for z, _, _, k in roots if k == kappa] == sorted([x,partner])
        assert all((k+j)%p for *_, k in roots for *_, j in roots)
        all_roots[p, name, s] = set(critical) | {x for x, *_ in roots}
        print('regular', p, name, s, roots, 'critical', critical)
    for p, name, s, steps, _, bad in BLOCKS:
        if bad:
            assert not set(bad.values()) & all_roots[p, name, (s+steps)%8]
    for p, name, expected in [(13,'C',{0:1,2:8}), (29,'A',{0:1,7:18})]:
        def ret(x):
            return jet(p, WORDS[name], 0, 8, x, p)[:2]
        residues = {ret(ret(x)[0])[0] for x in range(p)}
        assert {x:ret(x)[1] for x in residues} == expected
        assert all(ret(x)[0] == x for x in residues)
        print('passive two-period image and derivatives', p, name, expected)


def dyadic_blocks():
    assert [x for x in range(16) if x%2 and (x+11)%16 == 8] == [13]
    for s in range(1,8,2):
        a, b, c = A[s], A[(s+1)%8], A[(s+2)%8]
        j = b.bit_length()-2
        assert b == 2**(j+1)
        m = 2**(j+8)
        def poly(t):
            u = (1+2*t)*(1+2*t+b)*pow(a,-1,m)%m
            val = (u*(u+c)-b)%m
            assert val%4 == 0
            return val//4
        roots = [x for x in range(2**j) if poly(x)%2**j == 0]
        assert roots == ([3,4] if j == 3 else [0,3])
        assert ((-1-b//2-roots[0])%2**j) == roots[1]
        print('dyadic', s, 'precision', j, 'roots', roots, 'relative coefficient',
              -(2+c)*pow(a,-1,4)%4)


def moment(q, r):
    return F(q*sum(comb(2*r, j) for j in range(2*r+1) if (j-r)%q == 0), 4**r)


def log_small(x):
    assert 1 <= x <= 2
    t = (x-1)/(x+1)
    n = 30
    lower = 2*sum(t**(2*j+1)/(2*j+1) for j in range(n))
    upper = lower + 2*t**(2*n+1)/((2*n+1)*(1-t*t))
    return lower, upper


def log_bounds(x):
    x = F(x)
    assert x >= 1
    e = 0
    while x > 2:
        x /= 2
        e += 1
    return tuple(a+e*b for a,b in zip(log_small(x), log_small(F(2))))


def dec(x, up=False, places=11):
    factor = 10**places
    n = (x.numerator*factor+int(up)*(x.denominator-1))//x.denominator
    return f'{n//factor}.{n%factor:0{places}d}'


def constants():
    l2 = log_bounds(2)
    rel = {}
    for p, r, branching, cost in [
        (3, 2, F(2), moment(3,2)),
        (13, 33, F(2), moment(13,33)),
        (29, 164, F(2), moment(29,164))
    ]:
        lp = log_bounds(p)
        rel[p] = log_bounds(branching/cost)[0]/(6*r)
        delta_lower = rel[p]/lp[1]
        alpha_upper = l2[1]/lp[0]
        gamma_upper = (alpha_upper-delta_lower)/(1-delta_lower)
        assert gamma_upper < {3:F('0.61409'),13:F('0.269604'),29:F('0.205743')}[p]
        if p == 13:
            assert delta_lower > F('0.0008691')
        print('p',p,'r',r,'delta >',dec(delta_lower),'gamma <',dec(gamma_upper,True))
    rel[11] = log_bounds(8/moment(11,13)**2)[0]/156
    rel[2] = log_bounds(16/(moment(8,5)**2*moment(4,5)**2))[0]/300
    for p in (2,11):
        print('p',p,'delta >',dec(rel[p]/log_bounds(p)[1]))
    eta_lower = 10*rel[2]+2*rel[11]+2*rel[13]
    assert eta_lower > F('0.06065')
    print('joint eta >',dec(eta_lower))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    odd_blocks()
    dyadic_blocks()
    constants()
