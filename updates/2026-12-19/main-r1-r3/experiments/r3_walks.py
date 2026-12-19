"""Exact residue checks for branching words. Infinite lifts are proved in R3_WALKS.md."""
from math import gcd
from r3_intersection import check as check_six_edges

# t = 2 or 1/2 is encoded by the sign of the increment of the dyadic exponent.
# p, increment, x, z, w, v
ROWS = [
    (11, 1, 3, 3, 4, 1),
    (11, -1, 3, 4, 7, 3),
    (13, 1, 3, 8, 5, 3),
    (13, 1, 5, 5, 7, 10),
    (13, -1, 3, 5, 10, 2),
    (13, -1, 5, 8, 7, 10),
]
EXPS = (1, 5, 2, 0, 3, 1, 4, 2, 5, 3, 0, 4)


def verify_rows():
    for p, sign, x, z, w, v in ROWS:
        t = pow(2, sign, p)
        s, r = (1, t) if p == 11 else (t, 1)
        assert (z*z + r) % p == 0
        assert (w*(w+s)-s*x*z) % p == 0
        assert (v*(v+x)-w) % p == 0
        assert z*w*v*(2*z)*(2*w+s)*(2*v+x) % p
        assert (w+s)*(v+x) % p
    assert {(p,sign,x) for p,sign,x,*_ in ROWS} == {
        (p,sign,x) for sign in (-1,1) for p, x in ((11,3),(13,3),(13,5))}
    for r in (1, 2, pow(2, -1, 17)):
        assert -r % 17 in {i*i % 17 for i in range(1,17)}
    for k in range(60):
        assert (pow(17,EXPS[k % 12],13)*11 - (3 if k % 2 else 5)*pow(2,k,13)) % 13 == 0
        assert (pow(17,(3-k) % 10,11)*13 - 3*pow(2,k,11)) % 11 == 0
    assert pow(17,6,13) == pow(11,12,13) == pow(17,10,11) == pow(13,10,11) == 1
    assert (11*13+1) % 8 == 0
    print("PASS root paths in both directions at 11, 13 and 17, exponent classes, dyadic test")


def options(k, step, is_x):
    # Find distinct letters with strict two-sided ratio < 3/2, by integer comparisons.
    p, q = 1 << k, 1 << (k + step)
    a, b, n, m, f = ((EXPS[k % 12], 1, 6, 12, 11) if is_x
                      else ((3-k) % 10, 1, 10, 10, 13))
    if not a:
        a = n
    start = 17**a
    mult = 17**n
    init = f**b
    res = []
    while 2*start*init < 3*min(p,q):
        u = init*start
        while 3*u <= 2*max(p,q):
            u *= mult
        if 2*u < 3*min(p,q):
            assert 3*u > 2*max(p,q) and 2*u < 3*min(p,q)
            assert gcd(u, p*q) == 1 and u % 17 == 0 and u % f == 0
            if is_x:
                assert u % 8 == 3 and (u-(3 if k % 2 else 5)*p) % 13 == 0
            else:
                assert u % 8 == 5 and (u-3*p) % 11 == 0
            res.append(u)
        init *= f**m
    assert len(res) == len(set(res)) and len(res) >= 2
    return len(res)


def test_walks():
    for k in (32768,32769,32770):
        print("level", k, "choices for X up, X down, Y", options(k,1,True),
              options(k,-1,True), options(k,0,False))


def test_three_primes():
    X, Q, P = 3**2155, 19**804, 2**3418
    pairs = [(2150,2),(1965,71),(1882,102),(1697,171),
             (1429,271),(1161,371),(976,440),(893,471)]
    for i, j in pairs:
        O = 3**i*19**j
        assert O % 32 == 1
        assert P < 4*O and 7*O < 2*P
        check_six_edges(19, X, Q, P, O, 2, 7, 1, 5, 5, 5, 4,
                        (P*P+12*X*P*5) % 19, ((5*X)**2+20*(P//2)*X*4) % 19)
    print("PASS eight compatible middle terms at 2,3,19 with one set of interface residues")


if __name__ == "__main__":
    verify_rows()
    test_walks()
    test_three_primes()
