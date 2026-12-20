"""Local obstructions, and finite prefix construction at the first new ceiling.

Use one regular branch per odd-prime block, except at 23 on OTHER,
where a critical residue maps into itself. Lift the dyadic balls backwards.
Only residues are iterated. No full forward denominator is ever computed.
"""

from math import gcd, prod

from certificate import fail

CORE = (8, 11, 16, 13, 16, 11, 8, 13)
NEW = (19, 20, 29, 20, 19, 34, 25, 34)
OTHER = (16, 19, 32, 29, 26, 23, 34, 29)


def factors(w):
    return [
        p
        for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
        if any(a % p == 0 for a in w)
    ]


def edges(w, cancel=False):
    return [
        (a, c, 3 if cancel and (a, c) == (32, 13) else 1)
        for a, c in zip(w, w[1:] + w[:1])
    ]


def block(w, p, j):
    """Start just after the last p-division and end at the p-division j."""
    i = j
    while w[(i - 1) % len(w)] % p:
        i -= 1
    return i, [(w[k % len(w)], w[(k + 1) % len(w)]) for k in range(i, j + 1)]


def equation(steps, x, y, m):
    """Value and derivative of the cleared last step with output y."""
    b = x
    derivative = 1
    for a, c in steps[:-1]:
        inv = pow(a, -1, m)
        derivative = derivative * (2 * b + c) * inv % m
        b = b * (b + c) * inv % m
        assert b.bit_length() < 8000
    a, c = steps[-1]
    return (b * (b + c) - a * y) % m, derivative * (2 * b + c) % m


def roots(steps, p):
    good = []
    for x in range(1, p):
        value, slope = equation(steps, x, 0, p)
        if not value:
            good.append((x, slope))
    assert len(good) <= 500
    return good


def solve(w, p, n):
    """Lift a single backward branch covering n full cycles, through step 0."""
    N = n * len(w)
    j = next(j for j in range(N, N + len(w)) if w[j % len(w)] % p == 0)
    y, m = 1, p
    while True:
        i, steps = block(w, p, j)
        a = steps[-1][0]
        target = m
        while a % p == 0:
            a //= p
            target *= p
        assert 0 < target.bit_length() < 3900
        # A simple root lifts uniquely. Newton steps double the precision.
        x = next(x for x, d in roots(steps, p) if d)
        mod = p
        while mod < target:
            mod = min(mod * mod, target)
            v, d = equation(steps, x, y, mod)
            x = (x - v * pow(d, -1, mod)) % mod
        assert equation(steps, x, y, mod)[0] == 0
        if i <= 0:
            for a, c in steps[:-i]:
                x = x * (x + c) * pow(a, -1, mod) % mod
            return x, mod
        y, m = x, mod
        j = i - 1


def v2(x):
    assert x > 0
    return (x & -x).bit_length() - 1


def balls(w):
    """Each ball maps onto the next ball. The final image covers the first."""
    b, k = {CORE: (13, 13), NEW: (13, 5), OTHER: (637, 12)}[w]
    x0, k0 = b, k
    trace = []
    for a, c, _ in edges(w):
        s, q = v2(2 * b + c), v2(a)
        assert b % 2 and v2(b + c) == q and s < k and k + s > q
        trace.append((a, c, b, k, s, q))
        k += s - q
        b = (b * ((b + c) >> q) * pow(a >> q, -1, 1 << k)) % (1 << k)
    assert k <= k0 and (b - x0) % (1 << k) == 0
    return trace


def solve_two(w, n):
    trace = balls(w)
    y, h = trace[0][2:4]
    for _ in range(n):
        for a, c, x, k, s, q in reversed(trace):
            # For l >= k, adding 2^l to x changes x*(x+c) by an odd
            # multiple of 2^(l+s). Recover one further digit per iteration.
            need = h + q - s
            assert k <= need < 3000
            for ell in range(k, need):
                x += ((x * (x + c) - a * y) >> (ell + s) & 1) << ell
            assert (x * (x + c) - a * y) % (1 << (h + q)) == 0
            y, h = x, need
    return y, 1 << h


def critical_23(n):
    # On OTHER the block starts at phase 6. Every x congruent to 19 mod 23
    # has output congruent to 19 mod 23. Check all next digits directly.
    _, steps = block(OTHER, 23, 5)
    assert all(equation(steps, 19 + 23 * k, 19, 529)[0] == 0 for k in range(23))
    mod = 23 ** (n + 2)
    x = 19
    for a, c in steps[:2]:
        x = x * (x + c) * pow(a, -1, mod) % mod
    return x, mod


def prefix(w, n):
    assert 1 <= n <= 64 and w in (CORE, NEW, OTHER)
    remainders = [solve_two(w, n)]
    for p in factors(w)[1:]:
        remainders.append(critical_23(n) if w == OTHER and p == 23 else solve(w, p, n))
    M = prod(m for _, m in remainders)
    assert M.bit_length() < 3800
    b = sum(x * (M // m) * pow(M // m, -1, m) for x, m in remainders) % M
    b += M * 128 * w[0] ** 3
    assert b.bit_length() < 8000 and b % 2 and gcd(b, w[0]) == 1
    # Check all divisions with their loss of precision.
    for _, mod in remainders:
        x = b % mod
        for a, c, _ in edges(w) * n:
            loss = gcd(a, mod)
            assert gcd(loss, x) == 1 and (x + c) % loss == 0
            if mod % 2 == 0:
                assert x % 2 and v2(2 * x + c) < v2(mod)
                mod <<= v2(2 * x + c)
            mod //= loss
            x = x * ((x + c) // loss) * pow(a // loss, -1, mod) % mod
            if mod % 2 == 0:
                assert x % 2
    print(
        f"word starting at {w[0]}, {len(w) * n} steps checked with a {b.bit_length()}-bit initial denominator"
    )


if __name__ == "__main__":
    for w, m in [
        ((17, 28, 23, 28), 23),
        ((17, 32, 23, 28, 17, 28, 23, 32), 7),
        ((8, 11, 16, 13, 22, 23, 16, 17, 32, 13), 16384),
        ((16, 17, 32, 23, 28, 17, 28, 23), 2401),
    ]:
        seq = edges(w, True)
        death = next(k for k in range(1, 32) if fail(m, (seq * 8)[:k]))
        print(w, "dies mod", m, "by step", death)
    for w in (CORE, NEW, OTHER):
        print(w)
        for p in factors(w):
            if p == 2:
                continue
            for j, a in enumerate(w):
                if a % p:
                    continue
                i, steps = block(w, p, j)
                hits = roots(steps, p)
                regular = [x for x, d in hits if d]
                print("prime", p, "start", i % len(w), "regular residues", regular)
                if w != OTHER or p != 23:
                    assert regular
        assert all(gcd(a, c) == 1 and c < 2 * a for a, c, _ in edges(w))
        print(
            "dyadic balls (center, precision)",
            [(b, k) for a, c, b, k, s, q in balls(w)],
        )
        for n in (1, 8, 32, 64):
            prefix(w, n)
