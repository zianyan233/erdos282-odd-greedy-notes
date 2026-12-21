"""Local certificates for every survivor through 45, including the first cancellation.

Run with -B, optionally adding --scan to recompute the full graph at 45.
Each rotation of each listed cycle is checked as an entire labelled window.
The graph gives an upper bound. Prime-by-prime ball certificates and CRT
give finite prefixes of arbitrary length for the reverse inclusion.
"""
from math import gcd, prod
import sys

from probe_ceilings import opts, refinements
from ceiling42 import CYCLES


def edges(w):
    qs = (1, 3) if w == (26, 43) else (1,) * len(w)
    return tuple(zip(w, w[1:] + w[:1], qs))


WORDS = CYCLES + [
    (26, 43),
    (16, 19, 32, 21, 34, 43, 24, 29),
    (18, 29, 32, 43, 24, 29, 36, 43),
    (16, 17, 32, 31, 34, 41, 44, 31),
    (22, 37, 22, 43, 44, 37, 44, 43),
    (22, 37, 32, 43, 44, 37, 44, 43),
]
# Each pair gives the phase-zero center and the number of known digits.
# For 26,43 the additional prime 3 is handled by an invariant ideal.
SEEDS = [
    {2:(13,13), 11:(108,3), 13:(271,3)},
    {2:(13,4), 5:(68,5), 17:(1378,3), 19:(417,3), 29:(185,2)},
    {2:(637,12), 13:(71,2), 17:(111,2), 19:(20,2), 23:(1,1), 29:(141,3)},
    {2:(23,6), 3:(10,6), 5:(54,5), 23:(2161,3), 37:(77,2)},
    {2:(5,12), 3:(202,7), 5:(21,2), 7:(12,2), 37:(3828,3)},
    {2:(3,2), 13:(113,2), 43:(123,2)},
    {2:(189,11), 3:(1,1), 7:(3,1), 17:(18,2), 19:(303,2), 29:(45,2), 43:(65,2)},
    {2:(445,12), 3:(7,4), 29:(6063,3), 43:(14171,3)},
    {2:(95,11), 11:(8,1), 17:(2268,3), 31:(5457,3), 41:(51,2)},
    {2:(1,4), 11:(21369,5), 37:(13193,3), 43:(16,3)},
    {2:(725,12), 11:(216,4), 37:(450,3), 43:(18296,3)},
]


def val(p, n):
    assert p > 1 and n > 0
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def balls(seq, p, seed):
    """Track the image of a p-adic ball under x -> x(x+gc)/(ag)."""
    x, k = seed
    trace = []
    for a, c, g in seq:
        q, s = val(p, a*g), val(p, 2*x+g*c)
        assert 0 < x < p**k and x % p and k > q and val(p, x+g*c) == q
        trace.append((a*g, g*c, x, k, q, s))
        k += min(s, k) - q
        x = x * ((x+g*c) // p**q) * pow(a*g // p**q, -1, p**k) % p**k
    assert x % p and (x-seed[0]) % p**min(k, seed[1]) == 0
    # An expanding return needs equality of image balls at every step.
    if k < seed[1]:
        assert all(s < h for _, _, _, h, _, s in trace)
    return trace, (x, k)


def solve(seq, p, seed, turns):
    trace, (_, out) = balls(seq, p, seed)
    y, h = seed
    if out < h:
        for _ in range(turns):
            for A, C, x, k, q, s in reversed(trace):
                assert h >= k+s-q
                for ell in range(k, h+q-s):
                    base = p**(ell+s)
                    err = x*(x+C) - A*y
                    assert err % base == 0
                    digit = -(err // base) * pow((2*x+C) // p**s, -1, p) % p
                    x += digit * p**ell
                assert (x*(x+C)-A*y) % p**(h+q) == 0
                y, h = x, h+q-s
    # Extra initial digits can be chosen freely. Keep enough for a
    # conservative independent forward replay ignoring all gains.
    K = seed[1] + turns * sum(q for _, _, _, _, q, _ in trace)
    assert K >= h
    return y, p**K


def prefix(seq, seeds, turns):
    residues = [solve(seq, p, seed, turns) for p, seed in seeds.items()]
    if any(g != 1 for _, _, g in seq):
        # Both a's are 3-adic units. If 3 divides x, then 3 divides
        # x(x+gc)/(ag), including when g=3.
        assert all(a % 3 and g in (1, 3) for a, c, g in seq)
        residues.append((0, 3**(turns+1)))
    M = prod(m for _, m in residues)
    b = sum(x * (M // m) * pow(M // m, -1, m) for x, m in residues) % M
    b += M * 128 * seq[0][0]**3
    assert b % 2 and gcd(b, seq[0][0]) == 1
    # Replay by explicit divisions, without growing the integer orbit.
    # After each division the surviving modulus still includes every prime.
    x, m = b % M, M
    for a, c, g in seq * turns:
        assert m % (a*g) == 0 and gcd(x, 2*a) == 1 and (x+g*c) % a == 0
        assert (x * (x+g*c)) % (a*g) == 0
        m //= a*g
        x = x * (x+g*c) // (a*g) % m
        assert m % 2 == 0 and x % 2 == 1 and gcd(x, c) == 1
    return b


def certify():
    assert len(WORDS) == len(SEEDS)
    for w, seeds in zip(WORDS, SEEDS):
        seq = edges(w)
        assert all(e in opts(e[0], max(w)) for e in seq)
        assert set(seeds) == {p for p in range(2, max(w)+1) if prod(w) % p == 0
                              and all(p % d for d in range(2, p))}
        print(w, "cancellations", tuple(g for _, _, g in seq))
        for p, seed in seeds.items():
            _, out = balls(seq, p, seed)
            print("   p =", p, seed, "->", out)
        b = prefix(seq, seeds, 512 // len(w))
        print("   512 steps replayed,", b.bit_length(), "initial bits")


def scan():
    """Check every labelled edge at 45 with the original modulus schedule."""
    for length, rows in enumerate(refinements(45, 28), 1):
        print(f"{length:2} {len(rows):6}", flush=True)
    expected = {(edges(w)*16)[i:i+28] for w in WORDS for i in range(len(w))}
    assert set(rows) == expected and len(rows) == 82
    assert len({w[:-1] for w in rows}) == len({w[1:] for w in rows}) == len(rows)
    # Each smaller alphabet embeds in this one. Conversely every retained
    # rotation lifts to arbitrary lengths by the local certificates.
    for B in range(36, 46):
        kept = [r for r, w in enumerate(WORDS) if max(w) <= B]
        print(f"B={B}, {sum(len(WORDS[r]) for r in kept)} rotations, word indices {kept}")


if __name__ == "__main__":
    assert sys.argv[1:] in ([], ["--scan"])
    certify()
    if sys.argv[1:]:
        scan()
