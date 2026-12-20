"""Exact branch search and replayable witnesses for odd greedy block heights."""
from fractions import Fraction as F
from math import gcd, isqrt, prod
from functools import lru_cache


def ceiling_bound(h, count):
    for _ in range(count):
        h = h + h*h/2
    return h


def best(depth):
    # h = inverse upper bound of the current remainder. u is the sum so far.
    score, winners, visited = F(0), [], 0

    def search(h, u, prefix):
        nonlocal score, winners, visited
        visited += 1
        n = depth - len(prefix)
        if not n:
            ratio = 1 / (1+h*u)
            if ratio > score:
                score, winners = ratio, []
            if ratio == score:
                winners.append(prefix)
            return
        if h/(1+h*u)/ceiling_bound(h,n) < score:
            return
        d = (int(h) + 1) | 1
        while True:
            # All subsequent digits e >= d give x'/x <= 2/d and
            # 1/x' >= H. Majorize every future multiplier by 2/(2+1/x').
            H = F(d*(d-2), 2)
            upper = min(F(2,d),1/(1+u*H))*H/ceiling_bound(H, n-1)
            if upper < score:
                return
            newh = max(H, h*d/(d-h))
            search(newh, u+F(1,d), prefix+(d,))
            d += 2

    # First generate a feasible lower bound independently, by repeatedly
    # choosing the branch with greatest possible next remainder.
    h, u = F(2), F(0)
    for _ in range(depth):
        start = (int(h)+1)|1
        h,d = min((max(F(d*(d-2),2), h*d/(d-h)),d) for d in (start,start+2))
        u += F(1,d)
    score = 1/(1+h*u)
    search(F(2), F(0), ())
    return score, winners, visited


def word(depth):
    if depth == 1:
        return (5,)
    out = [3,9]
    while len(out) < depth:
        d = out[-1]
        out.append((d*d-2*d+7)//2)
    return tuple(out)


def replay(x, ds):
    prev = F(1)
    assert 0 < x < F(1,2) and x.denominator % 2
    for d in ds:
        assert d % 2 and (d-2)*x < 1 < d*x
        y = x - F(1,d)
        assert y/x < prev
        yield x,d,y
        prev = y/x
        x = y


def independent(depth, champion):
    # Direct intersection of every original open greedy interval.
    # Each positive branch has ratio <2/d. Its descendants have smaller
    # total ratio, so a word at least as good as the stated champion must
    # pass this elementary product test on every prefix.
    tied = []
    visits = 0

    def rec(word, s, upper, budget):
        nonlocal visits
        visits += 1
        if len(word) == depth:
            ratio = 1 - s/upper
            assert ratio <= champion
            if ratio == champion:
                tied.append(word)
            return
        d = 3
        while budget*2/d > champion:
            new_upper = min(upper,s+F(1,d-2))
            new_s = s+F(1,d)
            if new_s < new_upper:
                rec(word + (d,),new_s,new_upper,budget*2/d)
            d += 2

    rec((),F(0),F(1,2),F(1))
    print(f"independent interval intersections for k={depth}", visits, tied)
    return tied


def cylinders():
    print("k | fixed block optimum or reciprocal bit length | tied words | search nodes")
    for k in range(1,11):
        ds = word(k)
        d = ds[-1]
        s = sum(F(1,e) for e in ds)
        upper = s + F(2,d*(d-2))
        rate, winners, visited = best(k)
        assert rate == 1-s/upper
        assert winners == ([ds, (5,9)] if k == 2 else [ds])
        if k in (2,3):
            assert independent(k,rate) == winners
        # Upper endpoint is a rational with odd denominator. Perturb
        # all labels at once, preserving a common denominator.
        n = (prod(ds)*upper.denominator)**2 * 101
        x = upper-F(1,n)
        states = list(replay(x,ds))
        for a,_,b in states:
            assert a.denominator == b.denominator == n
        assert F(99,100)*rate < states[-1][-1]/x < rate
        r = str(rate) if k <= 5 else f"floor(1/r) has {(1//rate).bit_length()} bits"
        print(k, r, len(winners), visited, sep=" | ")


def prime(n):
    return n > 2 and n % 2 and all(n%k for k in range(3,isqrt(n)+1,2))


def primes_after(h):
    p = (h+1)|1
    while not prime(p):
        p += 2
    return p


def prime_test():
    print("distinct prime examples | min r/a | exact fresh steps")
    for first,n in ((17,4),(101,4),(997,3),(10007,3)):
        assert prime(first)
        ds = [first]
        while len(ds)<n:
            ds.append(primes_after(ds[-1]**2//2))
        last = ds[-1]**2//2+1
        total = sum(F(1,d) for d in ds) + F(1,last)
        B = 3**(last.bit_length()+12)
        x = F(int(total*B),B)
        vals = []
        for a,d,b in replay(x,ds):
            assert gcd(a.denominator,d)==1
            assert b.denominator == a.denominator*d
            vals.append(F(b.numerator,a.numerator))
        assert min(vals)> F(2) - F(7,first)
        print(ds, f"{float(min(vals)):.10f}", len(vals), sep=" | ")


def local_factor(q,powers):
    # q=ord_p(den(sum)). powers[e] is Q(p^e).
    return max(F(1),powers[q]/min(powers[:q]),max(powers[:q])/powers[q])


def local_test():
    checked = 0
    for p in (3,5,7,11,31):
        for q in range(1,6):
            for raw in ([1,3,2,5,9,4,7],[1,1,1,1,1,1,1],[1,3,7,2,9,13,11]):
                Q = list(map(F,raw))
                target = local_factor(q,Q)
                got = []
                for e in range(7):
                    for f in ([max(e,q)] if e != q else range(q+1)):
                        # Choose x=m/p^e with target output denominator p^f.
                        m = 1 if e != q else 1+p**(q-f)
                        if e==q and f==0:
                            m = 1+p**q
                        x = F(m,p**e)
                        assert x.denominator == p**e
                        assert (x-F(1,p**q)).denominator == p**f
                        got.append(Q[f]/Q[e])
                        checked += 1
                assert max(got) == target
    print("prime local ratios checked",checked)


@lru_cache(None)
def powers(n):
    data = []
    p = 3
    while p*p <= n:
        u = 1
        while n % p == 0:
            n //= p
            u *= p
        if u > 1:
            data.append(u)
        p += 2
    if n > 1:
        data.append(n)
    return data


def accounting():
    count = 0
    cutoffs = (2,3,5,7,9,11)
    for b in range(5,302,2):
        for a in range(2, b//2+1):
            if gcd(a,b) != 1:
                continue
            d = ((b+a-1)//a)|1
            r = a*d-b
            g = gcd(r,b*d)
            e = b*d//g
            for L in cutoffs:
                def W(n):
                    return prod(min(z,L) for z in powers(n))
                assert W(b)*W(d) <= g*W(e)
                if d >= L*L:
                    h = d//max(powers(d))
                    assert W(d) >= L*min(h,L)
                if L<=5 or d>=L:
                    assert L*(r//g)*W(b) < 2*a*W(e)
                count += 1
    print("truncated-weight step checks", count)


if __name__ == '__main__':
    cylinders()
    prime_test()
    local_test()
    accounting()
