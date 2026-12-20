"""Finite checks for the local precision and probability identities in REPORT.md."""
from collections import Counter
from fractions import Fraction
from math import gcd, prod

PRIMES = (2, 3, 5, 7, 11)


def val(x, p):
    assert x
    e = 0
    while x % p == 0:
        x //= p
        e += 1
    return e


def modunit(x, p, modulus):
    """Residue of a p-integral Fraction."""
    assert x.denominator % p
    return x.numerator * pow(x.denominator, -1, modulus) % modulus


def check_permutation(alpha, beta, p):
    assert modunit(alpha, p, p) != 0
    assert modunit(beta, p, p) == 0
    n = p * p
    x = modunit(alpha, p, n)
    y = modunit(beta, p, n)
    assert len({(x * u + y * u * u) % n for u in range(n)}) == n


def step(a, b):
    c = (a-b) % (2*a)
    if c == 0:
        return 0, 0, 0, 0, 0
    d = (b + c) // a
    g = gcd(c, d*d)
    assert d % 2 and g == gcd(c, b*d)
    return c, d, g, c//g, b*d//g


def local_numbers(p, a, b, c, g):
    e, s, t, w = (val(x, p) for x in (a, b, b+c, 2*b+c))
    q = max(0, t-s)
    k = max(0, w-t)
    assert k*q == 0 and w-t == k-q and q >= e
    if p == 2:
        assert q == e
    return e, s, w, q, k, val(g, p)


def check_local():
    counts = Counter()
    sampled = Counter()
    for a in range(2, 27):
        for b in range(2*a + 1, 1400, 2):
            if gcd(a, b) != 1:
                continue
            c, d, g, aa, bb = step(a, b)
            if g > 1:
                counts["cancelled steps"] += 1
            for p in PRIMES:
                e, s, w, q, k, gamma = local_numbers(p, a, b, c, g)
                if s > gamma:
                    assert val(c, p) == val(d, p) == gamma
                    assert val(bb, p) == s and e == q == k == 0
                    counts["frozen instances"] += 1
                for h in (1, 2, 3, 5):
                    m = max(0, e + (p == 2) - h)
                    H = max(h, q+1, k+1)
                    assert H >= h+m
                    hp = H+k-q
                    case = "ordinary"
                    if q >= h:
                        case = "reset"
                        assert hp == 1
                        if p != 2:
                            rho = q-max(e, h)
                            assert rho >= 0 and gamma == s
                            assert val(bb, p) == s+q-e >= rho
                    if k >= h:
                        case = "critical"
                        assert hp == 2*k+1
                    counts[case] += 1
                    assert hp-h+e <= 2*k + m + (p != 2 and q >= h)
                    for T in (1, 2, 6):
                        assert hp-h+min(q, T) <= 2*k + T*(q >= h)
                    key = (p, case, g > 1)
                    if sampled[key] < 16:
                        sampled[key] += 1
                        # Relative secant, equation (1).
                        alpha = Fraction((2*b+c)*p**H, (b+c)*p**hp)
                        beta = Fraction(b*p**(2*H), (b+c)*p**hp)
                        check_permutation(alpha, beta, p)
                        # Absolute secant, equation (7).
                        ha = max(h, e+gamma+1)
                        refined = max(ha, w+1)
                        out = refined + w - e - gamma
                        alpha = Fraction((2*b+c)*p**refined, a*g*p**out)
                        beta = Fraction(p**(2*refined), a*g*p**out)
                        check_permutation(alpha, beta, p)
    assert all(sampled[p, case, False] for p in PRIMES
               for case in ("ordinary", "reset", "critical"))
    print("local arithmetic", dict(sorted(counts.items())))
    print("relative and absolute permutations checked", sum(sampled.values())*2)


def check_reset_tail():
    # Conditional on a reset, enumerate the next four digits after the
    # guaranteed zeros. The last bin includes all higher valuations.
    tests = 0
    for p in PRIMES[1:]:
        for s, e, h in ((0, 2, 1), (0, 1, 1), (0, 1, 3), (0, 0, 2), (2, 0, 1)):
            a = 2*p**e if e > 0 else 2*p**(s+1)+2
            c = p**s
            base = max(e, h)
            counts = Counter()
            for j in range(p**4):
                # d chosen odd and uniform modulo p^4 up to a fixed factor.
                d = (2*j+1)*p**(s+base-e)
                b = a*d-c
                assert b > 0 and b % 2 and gcd(a, b) == 1
                C, D, G, aa, bb = step(a, b)
                assert (C, D) == (c, d)
                q = val(b+c, p)-s
                assert q >= h
                rho = q-base
                assert val(bb, p) >= rho
                counts[min(4, rho)] += 1
            assert [sum(counts[j] for j in range(t, 5)) for t in range(5)] == [
                p**(4-t) for t in range(5)]
            tests += 1
    print("geometric reset laws checked", tests)


def omega(p, L, b):
    if b == 0:
        return Fraction(1)
    eta = 1-Fraction(1, p**(L+1))
    return eta**(b-1) + (1-eta)*sum(
        eta**(j-1)*Fraction(1, p**(b-j)) for j in range(1, b))


def check_prefixes():
    # One exact three-step word for a0=225. C0=256 is one of 120
    # equally likely residue classes, and then d0 is Haar odd.
    # C1=15 requires B1 mod 512. The next gcd g1=1 is equivalent to
    # d1 being prime to 15. C2=14 uses B2 mod 30, and k2 (at 2) = 2
    # uses B2 mod 4. Thus d0 mod (1024*15) suffices for the entire test.
    a = 225
    assert sum(gcd(c, 2*a) == 1 for c in range(2*a)) == 120
    period = 1024 * 15
    successful = 0
    for d in range(5, 5+period, 2):
        b = a*d - 256
        c, _, g, aa, bb = step(a, b)
        assert c == 256 and g == 1
        cc, _, gg, aaa, bbb = step(aa, bb)
        if cc != 15 or gg != 1:
            continue
        ccc, _, ggg, _, _ = step(aaa, bbb)
        if ccc != 14 or val(2*bbb+ccc, 2) != 2:
            continue
        successful += 1
        trace = ((a,b,c,g), (aa,bb,cc,gg), (aaa,bbb,ccc,ggg))
        for p in (2, 3, 5):
            data = [local_numbers(p, *row) for row in trace]
            deficit = sum(x[0] - 2*x[4] for x in data)
            if p == 2:
                assert deficit == 2
            else:
                assert deficit == 3 and max(x[5] for x in data) == 0
                assert sum(int(x[3] > 0) for x in data) >= 2
    exact = Fraction(successful, 120*(period//2))
    adaptive_bound = Fraction(2,3) * Fraction(4,5)
    word_bound = omega(3, 0, 3) * omega(5, 0, 3) / 4
    assert exact == Fraction(1, 57600) < word_bound < adaptive_bound < 1
    print("three-step word mass", exact, "word bound", word_bound,
          "adaptive bound", adaptive_bound)


def check_joint():
    # A genuinely joint, non-vacuous adaptive and word test on one step.
    # Choose a0=2^3*3*5=120. For each C unit mod 240, d is an independent
    # Haar odd input. v_p(a0)=1 at p=3,5, so both begin with a reset.
    # The event that B1 is a unit at both primes costs (2/3)*(4/5).
    # At 2 the three requested bits cost 1/8 for a prescribed dyadic C.
    a = 120
    classes = [c for c in range(1, 2*a) if gcd(c, 2*a) == 1]
    count = Counter()
    for c in classes:
        for d in range(5, 5+30, 2):
            b = a*d-c
            C, D, G, aa, bb = step(a, b)
            assert C == c and D == d
            if bb % 3 and bb % 5:
                count[C % 16] += 1
    expected = prod(Fraction(p-1, p) for p in (3, 5))
    assert len(count) == 8 and expected == Fraction(8, 15)
    assert all(Fraction(n, 15*len(classes)) == expected/8 for n in count.values())
    print("joint reset avoidance and three forced bits", expected/8)


def check_transfer():
    # Theorem 3 local example. At depth n+1 the count of starts in the two
    # allowed classes mapping to any fixed residue mod 5^n is exactly two.
    for n in range(1, 7):
        modulus = 5**n
        m = 5 * modulus
        images = Counter()
        for b in range(m):
            y = b*(b+5)*pow(4, -1, m) % m
            if y % 5 != 1:
                continue
            assert b % 5 in (2, 3)
            images[(y*(y+4)//5) % modulus] += 1
        assert len(images) == modulus and set(images.values()) == {2}
    print("two-phase local transfer checked through modulus", m)


if __name__ == "__main__":
    check_local()
    check_reset_tail()
    check_prefixes()
    check_joint()
    check_transfer()
