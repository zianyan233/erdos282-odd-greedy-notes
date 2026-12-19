"""Independent finite checks of the local comparisons in R2_GLOBAL.md.

Outside S these tests concern polynomial iteration modulo prime powers.
The seeds need not and do not survive the full test in characteristic zero.
"""

from collections import Counter
from math import isqrt


A = (8, 11, 16, 13, 16, 11, 8, 13)
L = len(A)
S = (2, 11, 13)
N = 12
K = 3


def check_local(p):
    """Test regularity in the first period, with lookahead to the next 11."""
    length = 12 if p == 11 else 8
    power = {2: 15, 11: 4, 13: 3}[p]
    total, regular = 0, 0
    for x in range(p**power):
        b, m = x, p**power
        loss, bad = 0, False
        for i in range(length):
            a, c = A[i % L], A[(i + 1) % L]
            if b % p == 0:
                break
            if i < L:
                if p == 2:
                    u = (2*b + c) % 4
                    assert (u == 2) if i % 2 else (u % 2 == 1)
                    loss -= i % 2
                else:
                    bad |= (2*b + c) % p == 0
            raw = b*(b + c)
            while a % p == 0:
                if raw % p:
                    break
                raw //= p
                m //= p
                a //= p
                if i < L:
                    loss += 1
            if a % p == 0:
                break
            b = raw * pow(a, -1, m) % m
        else:
            if b % p == 0:
                continue
            total += 1
            assert loss == (10 if p == 2 else 2)
            regular += not bad
    assert 0 < total == regular
    print(f'p={p} regular first periods {regular} / {total} with initial precision {power}')


def iterate(x, h, steps, m):
    den = [pow(a, -1, m) for a in A]
    x %= m
    values = [x]
    for t in range(h, h+steps):
        x = x*(x + A[(t+1) % L])*den[t % L] % m
        values.append(x)
    return values


def first_repeat(b, q):
    seen = {}
    for i, x in enumerate(b):
        key = i % L, x % q
        if key in seen:
            first = seen[key]
            return first, (i-first)//L
        seen[key] = i
    return None


def prime_stream(u):
    for n in range(2, u+1):
        if n not in S and all(n % k for k in range(2, isqrt(n)+1)):
            yield n


def check_portraits():
    stats = Counter()
    example = None
    for p in prime_stream(401):
        m = p**K
        critical = []
        for h in range(L):
            c = -A[(h+1) % L]*pow(2, -1, m) % m
            critical.append(iterate(c, h, L*N, m))
        for seed in (17, 51, 123, 1009, 23955, 121229, 24292165005, 11928032086596799197):
            b = iterate(seed, 0, L*N, m)
            small = first_repeat(b, p)
            tops, primes = set(), set()
            if small is None:
                continue
            s0, r0 = small
            critical_cycle = any((2*b[t]+A[(t+1)%L]) % p == 0
                                 for t in range(s0, s0+L*r0))
            for e in range(1, K+1):
                q = p**e
                cur = first_repeat(b, q)
                if cur is not None:
                    s, r = cur
                    assert r % r0 == 0 and s >= s0
                    assert (r == r0) if critical_cycle else (s == s0)
                    stats['cycle_cases'] += 1
                for r in range(1, N):
                    if any((a[L*r] - a[0]) % q == 0 for a in critical):
                        continue
                    for i in range(L*(N-r)):
                        if (b[i+L*r] + b[i] + A[(i+1) % L]) % q:
                            continue
                        assert (b[i+L*r] - b[i]) % q
                        assert (b[i+1+L*r] - b[i+1]) % q == 0
                        if any((b[i+1+L*t] - b[i+1]) % q == 0
                               for t in range(1, r) if r % t == 0):
                            continue
                        assert cur == (i+1, r)
                        stats['retained_powers'] += 1
                        if s0 < i+1:
                            stats['earlier_prime_entry'] += 1
                            if example is None:
                                example = seed, p, e, small, cur
                        if r != r0:
                            stats['shorter_prime_period'] += 1
                        if 2*r > N-1-i//L:
                            tops.add((i,r))
                        if r >= 2 and all(r % t for t in range(2, isqrt(r)+1)):
                            primes.add((i,r))
                            if p > N and r0 == 1:
                                assert s0 == i+1
                                lam = 1
                                for t in range(s0,s0+L):
                                    lam *= (2*b[t]+A[(t+1)%L])*pow(A[t%L], -1,p)
                                assert pow(lam,r,p) == 1 and lam % p != 1
                                stats['affine_order'] += 1
                        if p > N and r > 1:
                            assert all(x % p for x in b)
            assert len(tops) <= 1
            assert len(primes) <= 1
    assert stats['retained_powers'] > 0 and example is not None
    print('modular polynomial orbits', dict(sorted(stats.items())))
    if example:
        print('distinct preperiods (seed,p,e,prime,power)', example)


def mobius(n):
    if n == 1:
        return 1
    return -sum(mobius(d) for d in range(1, n) if n % d == 0)


def profile(xs, p, precision, loss):
    """Check the forward closure and the finite Möbius formula at each exponent."""
    n = len(xs) - 1
    count = n*(n+1)//2
    pairs = [(i, j) for i in range(n) for j in range(i+1, n+1)]
    terms = []
    mu = [0]+[mobius(k) for k in range(1, n+1)]
    for k in range(1, count+1):
        row = []
        for d in range(1, n+1):
            t = d
            while t <= n and sum(t-u+1 for u in range(d,t+1,d)) < k:
                t += 1
            if t <= n:
                row.extend((mu[d//s], n-t, n-t+s) for s in range(1,d+1) if d % s == 0)
        terms.append(row)
    merged = 0
    for e in range(1, precision+1):
        a = [x % (p**e) for x in xs]
        merges = 0
        while True:
            edge = next(((i+1,j+1) for i,j in pairs
                         if j < n and a[i] == a[j] and a[i+1] != a[j+1]), None)
            if edge is None:
                break
            u,v = edge
            a = [a[u] if z == a[v] else z for z in a]
            merges += 1
        assert merges <= n
        merged += merges
        eq = [(i,j) for i,j in pairs if a[i] == a[j]]
        assert all((xs[i]-xs[j]) % p**max(0,e-merges*loss) == 0 for i,j in eq)
        for k,row in enumerate(terms,1):
            assert sum(c for c,i,j in row if a[i] == a[j]) == int(len(eq) >= k)
    return merged


def check_profile():
    seed = 11928032086596799197
    examples = 0
    merges = 0
    for p, loss in ((2,14),(11,2),(13,2)):
        m = p**(24+4*loss)
        b = seed % m
        xs = [b % (p**24)]
        for i in range(4*L):
            den = A[i%L]
            b = b*(b+A[(i+1)%L])
            while den % p == 0:
                assert b % p == 0
                den //= p
                b //= p
                m //= p
            b = b*pow(den,-1,m) % m
            if (i+1) % L == 0:
                xs.append(b % (p**24))
        assert m == p**24
        merges += profile(xs,p,24,loss)
        examples += 1
    for p in prime_stream(127):
        xs = iterate(seed,0,L*N,p**K)[::L]
        assert profile(xs,p,K,0) == 0
        examples += 1
    assert merges > 0
    print(f'finite Mobius profiles {examples}, forward congruence merges {merges}')


if __name__ == '__main__':
    for prime in S:
        check_local(prime)
    check_portraits()
    check_profile()
