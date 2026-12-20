"""Stream necessary local residues of an ordinary eight-cycle denominator.

Only an infinite chain is under consideration. All denominators are units
at 2, 11 and 13 since each divides every later denominator and each of
these primes divides some later symbol. The code keeps no deep lift list.
A one-sided bit filter may add candidates but cannot discard a match.
"""

from math import gcd
from time import monotonic

from local import CORE, edges

WORD = tuple((a, c) for a, c, _ in edges(CORE))


def local_blocks(p):
    """Admissible inputs and normalized slopes at each p-division."""
    blocks = {11: (WORD[:2], WORD[2:6], WORD[6:] + WORD[:2]), 13: (WORD[:4], WORD[4:])}[
        p
    ]

    def image(x, steps):
        b, d = x, 1
        for a, c in steps:
            if b % p == 0:
                return None
            inv = 1 if a == p else pow(a, -1, p * p)
            d = d * (2 * b + c) * inv % p
            b = b * (b + c) * inv % (p * p)
            if a == p:
                if b % p:
                    return None
                return (b // p, d)
        raise AssertionError

    valid = [
        {x: val[1] for x in range(1, p) if (val := image(x, block)) is not None}
        for block in blocks
    ]
    for j, block in enumerate(blocks):
        nxt = j + 1 if j + 1 < len(blocks) else len(blocks) - 2
        for x in tuple(valid[j]):
            # A singular input can only be discarded by a full extra digit.
            if valid[j][x] == 0:
                assert all(
                    image(x + p * k, block)[0] not in valid[nxt] for k in range(p)
                )
                del valid[j][x]
    return blocks, valid


def residues(p, depth):
    """Depth-first exhaustive lifting. At depth d, x is known modulo p^d.

    Changing x by t*p^d adds slope*t modulo p to the output after
    d blocks. This follows by the exact quadratic difference identity
    at each step. Every division by p loses precisely one input digit.
    """
    assert (p == 11 and 1 <= depth <= 16) or (p == 13 and 1 <= depth <= 23)
    blocks, valid = local_blocks(p)
    pattern = (
        [0] + [1 + (i - 1) % 2 for i in range(1, depth)]
        if p == 11
        else [i % 2 for i in range(depth)]
    )
    powers = [p**j for j in range(depth + 1)]
    # Fixed modulus at each node. Precision falls by one at each division.
    paths = []
    prefix = []
    for d, j in enumerate(pattern):
        m = powers[d + 1]
        paths.append(tuple((c, 0 if a == p else pow(a, -1, m)) for a, c in prefix))
        prefix.extend(blocks[j])
    invs = [0] + [pow(x, -1, p) for x in range(1, p)]

    def visit(d, x, slope):
        m = powers[d + 1]
        b = x
        for c, inv in paths[d]:
            if inv:
                b = b * (b + c) * inv % m
            else:
                b = (b * (b + c) // p) % m
        assert b.bit_length() < 8000 and slope
        y = b % p
        for r, der in valid[pattern[d]].items():
            child = x + ((r - y) * invs[slope] % p) * powers[d]
            if d + 1 == depth:
                yield child
            else:
                yield from visit(d + 1, child, slope * der % p)

    yield from visit(0, 0, 1)


def twos(k):
    """Conservative oddness test on each residue modulo 2^k."""
    assert 4 <= k <= 20
    for x in range(1, 1 << k, 2):
        b, h = x, k
        for a, c in WORD * 4:
            q = (a & -a).bit_length() - 1
            if (b + c) % (1 << min(q, h)):
                break
            s = 2 * b + c
            t = min((s & -s).bit_length() - 1, h)
            if h <= q:
                yield x
                break
            h += t - q
            b = b * ((b + c) >> q) * pow(a >> q, -1, 1 << h) % (1 << h)
            if b % 2 == 0:
                break
        else:
            yield x


def first_failure(b, steps=96):
    """Return the first failure of divisibility or future unit conditions."""
    assert 0 < b and b.bit_length() < 8000 and 0 < steps <= 96
    result = steps + 1
    for p in (2, 11, 13):
        mod = p ** (4 * steps + 1)
        x = b % mod
        for step in range(steps):
            a, c = WORD[step % 8]
            loss = gcd(a, mod)
            if not x % p or (x + c) % loss:
                result = min(result, step + 1)
                break
            mod //= loss
            x = x * ((x + c) // loss) * pow(a // loss, -1, mod) % mod
            assert x.bit_length() < 8000
    return result


def search():
    """Exclude b below 2^112 by exact CRT and a one-sided bit filter.

    Write the CRT sum as C11 - T modulo P. C11 is the contribution at
    11. T is minus the other two contributions. All possible matches
    have C11 in [T,T+X) modulo P, meeting at most two consecutive bins
    of width X, plus bin zero if the interval wraps modulo P.
    """
    start = monotonic()
    bits = 112
    X = 1 << bits
    A, B, C = 2**20, 11**16, 13**22
    P = A * B * C
    assert 0 < X < P
    ia = pow(B * C, -1, A)
    ib = pow(A * C, -1, B)
    ic = pow(A * B, -1, C)
    # No branch data are retained here. All five tables are bit maps.
    divisors = (536870909, 504613427, 479001599, 453184337, 420000001)
    tables = [bytearray((m + 7) // 8) for m in divisors]

    def marked(key):
        for tab, d in zip(tables, divisors):
            j = key % d
            if not tab[j >> 3] >> (j & 7) & 1:
                return False
        return True

    count = 0
    for b in residues(11, 16):
        key = ((b * ib % B) * (A * C)) >> bits
        for tab, d in zip(tables, divisors):
            j = key % d
            tab[j >> 3] |= 1 << (j & 7)
        count += 1
        if not count % (1 << 20):
            print(
                "11, inserted", count, "elapsed", round(monotonic() - start), flush=True
            )
    assert count == 2**23
    offsets = [(-b * ia % A) * B * C for b in twos(20)]
    assert len(offsets) == 64
    groups = {}
    hits = 0

    def record(key, target):
        nonlocal hits
        if marked(key):
            hits += 1
            if hits > 500:
                raise ArithmeticError("shortlist exceeded 500")
            groups.setdefault(key, []).append(target)

    top = tables[0]
    m = divisors[0]
    count = 0
    for b in residues(13, 22):
        part = (-b * ic % C) * A * B
        for offset in offsets:
            y = part + offset
            if y >= P:
                y -= P
            key = y >> bits
            # Inline the first bit probe before calling the full filter.
            j = key % m
            if top[j >> 3] >> (j & 7) & 1:
                record(key, y)
            j = (j + 1) % m
            if top[j >> 3] >> (j & 7) & 1:
                record(key + 1, y)
            if y + X > P:
                record(0, y)
        count += 1
        if not count % (1 << 19):
            print(
                "13, scanned",
                count,
                "shortlist",
                hits,
                "elapsed",
                round(monotonic() - start),
                flush=True,
            )
    assert count == 2**22
    count = 0
    exact = 0
    aggregate = 0
    largest = 0
    # Regenerate for exact comparison. Filter collisions only cost work.
    for x in residues(11, 16):
        c = (x * ib % B) * A * C
        for y in groups.get(c >> bits, ()):
            b = (c - y) % P
            if 0 < b < X:
                failure = first_failure(b)
                if failure > 96:
                    raise ArithmeticError(f"surviving b={b}")
                largest = max(largest, failure)
                aggregate += b
                exact += 1
        count += 1
        if not count % (1 << 20):
            print(
                "11, replayed", count, "elapsed", round(monotonic() - start), flush=True
            )
    assert count == 2**23
    print("exact candidates", exact, "sum", aggregate, "last failure", largest)
    print("Excluded all positive b < 2^112 for the infinite eight-cycle.")


if __name__ == "__main__":
    search()
