#!/usr/bin/env python3
"""Exact integer search on reduced fresh odd-greedy states. No infinite-orbit tests."""
from collections import Counter
from functools import lru_cache
from math import gcd
from random import Random

PRIMES = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
HORIZONS = (1, 2, 3, 5, 8, 12)

def step(a, b):
    assert 0 < 2*a < b and b%2 and gcd(a, b) == 1
    d = (b//a) | 1
    d += 2 * (d*a < b)
    r = a*d-b
    assert 0 <= r < 2*a and d%2 == 1
    g = gcd(r, b*d)
    c, e = r//g, b*d//g
    assert e%2 and gcd(c, e) == 1 and e > d*c
    if c:
        # Audit of Phi = a / 2^omega(b), avoiding factorization of large b.
        removed = gcd(b,g)
        while (h := gcd(removed, e)) != 1:
            removed //= h
        num_lost = arith(removed)[3]
        if g == 1:
            assert gcd(b, d) == 1 and e == b*d
        else:
            assert g >= 3 and g >= 9**num_lost and (c << num_lost) < a
    return c, e

def val(n, p):
    assert n > 0
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k

@lru_cache(None)
def arith(a):
    n, radical, phi, tau, w = a, 1, a, 1, 0
    p = 2
    while p*p <= n:
        if n % p == 0:
            k = 0
            while n % p == 0:
                n //= p
                k += 1
            radical *= p
            phi -= phi//p
            tau *= k+1
            w += 1
        p += 1 if p == 2 else 2
    if n > 1:
        radical *= n
        phi -= phi//n
        tau *= 2
        w += 1
    return radical, phi, tau, w

def cf_pair(b, a):
    x, y = b, a
    digits = []
    while y:
        q, r = divmod(x, y)
        digits.append(q)
        x, y = y, r
    m, n, p, r = 1, 0, 0, 1
    for q in digits[1:]:
        m, n, p, r = m*q+n, m, p*q+r, p
    x, y = b, a
    clen = 0
    while y:
        if y == 1:
            clen += 1
            break
        q = 2*((x+y)//(2*y))
        x, y = y, abs(x-q*y)
        assert x > y
        clen += 1
    return digits[1:], m+r, clen

def features(a, b):
    d = (b//a) | 1
    d += 2*(d*a < b)
    r = d*a-b
    rad, phi, tau, w = arith(a)
    v = val(a, 2)
    cf, tr, even_len = cf_pair(b, a)
    sb = bin(b)[2:]
    n1 = sb.count('1')
    n0 = len(sb)-n1
    changes = (b^(b>>1)).bit_count()-1
    inv = pow(a, -1, b)
    y = inv if 2*inv < b else inv-b
    assert (a*y-1)%b == 0
    tiny = sum(b%p == 0 for p in PRIMES)
    losses = sum(val(b, p) for p in PRIMES)
    tip = (r & -r).bit_length() if r else 0
    return dict(
        a=a, v2=v, oddpart=a>>v, rad=rad, phi=phi, tau=tau, omega=w,
        numerator_ones=a.bit_count(), modular_inverse=pow(b,-1,a),
        centered_inverse=min(pow(b,-1,a), a-pow(b,-1,a)),
        ordinary_CF_len=len(cf), even_CF_len=even_len,
        SB_trace=tr, SB_tail_sum=sum(cf), SB_tail_max=max(cf,default=0),
        CF_l2=sum(t*t for t in cf), CF_area=abs(sum(cf[::2])-sum(cf[1::2])),
        modular_trace=abs(a+y), gap=r, gap_v2plus=tip,
        gcd_digit=gcd(d,b), bt_depth=val(b*b-a*a,2),
        small_support=tiny, small_loss=losses,
        small_discount=a<<(len(PRIMES)-tiny),
        b_bits=len(sb), b_ones=n1, b_zeros=n0, b_transitions=changes,
        b_imbalance=abs(n1-n0), b_pair_count=n1*(n1-1)+n0*(n0-1),
        b_run_penalty=abs(2*changes-len(sb)+1),
        log_defect=a*b.bit_length().bit_length(),
        bit_complement=a*max(1, len(sb)-n1), parity_pair=a*r
    )

def origins():
    for b in range(5, 202, 2):
        for a in range(2, b//2+1):
            if gcd(a,b) == 1:
                yield a,b
    rng = Random(282)
    for bits in (38, 127):
        for _ in range(256):
            a, b = rng.randrange(2, 10001), rng.getrandbits(bits) | (1<<(bits-1)) | 1
            if gcd(a,b) == 1:
                yield a,b
    yield 8,30179984397

def main():
    names = tuple(features(2, 5))
    K = HORIZONS
    samples = Counter()
    fixed_fail, adaptive_fail = Counter(), Counter()
    examples = {}
    starts = edges = capped = 0
    for a0,b0 in origins():
        starts += 1
        a,b = a0,b0
        data = []
        limit = 135000 if b0 == 30179984397 else (32000 if b0 <= 201 else 4096)
        while a and b.bit_length() <= limit:
            data.append(tuple(features(a,b).values()))
            a,b = step(a,b)
            edges += 1
        if a:
            capped += 1
        for i,current in enumerate(data):
            minima = [None] * len(names)
            for h in range(1, min(max(K)+1, len(data)-i)):
                new = data[i+h]
                if h not in K:
                    minima = [min(m,t) for m,t in zip(minima,new)]
                    continue
                samples[h] += 1
                for j, (name, x, y) in enumerate(zip(names,current,new)):
                    m = minima[j] = y if minima[j] is None else min(minima[j], y)
                    if y >= x:
                        fixed_fail[h,name] += 1
                    if m >= x:
                        adaptive_fail[h,name] += 1
                        examples.setdefault((h,name), (a0,b0,i,x,m))
    print('origin count', starts, 'stepped live states', edges, 'origins stopped by size cap', capped)
    print('horizons', *K, 'eligible path counts', *(samples[h] for h in K))
    print('candidate | failures fixed / failures adaptive at each horizon')
    for name in names:
        print(name, *(f'{fixed_fail[h,name]}/{adaptive_fail[h,name]}' for h in K))
    for h in K:
        print('adaptive survivors', h, [s for s in names if not adaptive_fail[h,s]])
    print('adaptive horizon 8 failure examples (a0,b0,index,initial,min_next_8)')
    for name in ('a','oddpart','rad','ordinary_CF_len','even_CF_len','SB_trace','modular_trace',
                 'small_discount','b_imbalance','b_run_penalty','parity_pair'):
        print(name, examples.get((8,name)))
    assert all(adaptive_fail[h,name] for h in K for name in names)

if __name__ == '__main__':
    main()
