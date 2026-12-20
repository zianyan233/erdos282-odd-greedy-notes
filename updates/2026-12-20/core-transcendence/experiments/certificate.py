"""Generate the rank certificate for ceiling 33, or probe adjacent ceilings.
No full denominator or tree of lifts is built. All sets are residue masks.
Default regenerates the six Lean tables. Use --check for read-only comparison
or a numerical ceiling for exploration through window length 25.
Requires NetworkX. Lean checks the untrusted output independently.
"""

from collections import Counter, defaultdict
from functools import cache
from io import StringIO
from math import gcd
from pathlib import Path

import networkx as nx


def opts(a, top):
    return [
        (a, c, g)
        for c in range(2, min(2 * a, top + 1))
        if (a + c) % 2
        for g in range(1, (2 * a - 1) // c + 1, 2)
        if gcd(a, g * c) == 1
    ]


@cache
def root(g):
    return next(k for k in range(1, g + 1) if k * k % g == 0)


@cache
def prec(m, e):
    a, c, g = e
    h = root(g)
    vals = []
    for k in range(m % 2 == 0, m, 2 if m % 2 == 0 else 1):
        x = (a * h * k - g * c) % m
        y = (a * (h * h // g) * k - c * h) * k % m
        if gcd(y, gcd(2 * c, m)) == 1:
            vals.append((x, y))
    assert len(vals) <= 500
    return vals


@cache
def adv(m, e, mask):
    y = 0
    if m >= 500:
        a, c, g = e
        h = root(g)
        for k in range(m % 2 == 0, m, 2 if m % 2 == 0 else 1):
            x = (a * h * k - g * c) % m
            if (mask >> x) & 1:
                z = (a * (h * h // g) * k - c * h) * k % m
                if gcd(z, gcd(2 * c, m)) == 1:
                    y |= 1 << z
        return y
    for x, z in prec(m, e):
        if mask >> x & 1:
            y |= 1 << z
    return y


def fail(m, w):
    r = (1 << m) - 1
    for e in w:
        r = adv(m, e, r)
        if not r:
            return True
    return False


def find(w, ms):
    return next((m for m in ms if fail(m, w)), 0)


def check2(w):
    (a, c, g), (_, e, f) = w
    H = root(g) ** 2 // g
    return not any((a * H * k * k + f * e) % (2 * c) == 0 for k in range(1, 2 * c, 2))


def make(B, lim=80):
    ms = [
        4,
        3,
        5,
        7,
        8,
        9,
        11,
        13,
        16,
        17,
        19,
        23,
        25,
        27,
        29,
        31,
        32,
        37,
        41,
        43,
        47,
        49,
        64,
    ]
    R = [(e,) for a in range(2, B + 1) for e in opts(a, B)]
    for i in range(2, lim + 1):
        if i == 12:
            ms += [81, 121, 125, 128, 169]
        if i == 15:
            ms += [243, 256, 289, 343, 361, 512, 529, 625, 729, 841, 961, 1024]

        nxt = defaultdict(list)
        for x in R:
            nxt[x[:-1], x[-1][0]].append(x[-1])
        G = nx.DiGraph()
        G.add_nodes_from(R)
        F = {}
        for x in R:
            for e in nxt[x[1:], x[-1][1]]:
                y = x + (e,)
                m = 1 if i == 2 and check2(y) else find(y, ms)
                # One killing rotation per exceptional cycle suffices.
                if (
                    not m
                    and i == 10
                    and tuple(a for a, c, g in y)
                    == (13, 22, 23, 16, 17, 32, 13, 8, 11, 16)
                ) and fail(16384, y):
                    m = 16384
                if not m and i == 21 and x[0][:2] == (23, 16) and fail(2401, y):
                    m = 2401
                if m:
                    F[y] = m
                else:
                    G.add_edge(x, y[1:])
        cc = {
            x: j for j, t in enumerate(nx.strongly_connected_components(G)) for x in t
        }
        S = [x + (z[-1],) for x in R for z in G[x] if cc[x] == cc[z]]
        F = {w: m for w, m in F.items() if cc[w[:-1]] <= cc[w[1:]]}
        print(i, len(R), len(S), len(F), Counter(F.values()), flush=True)
        yield R, S, cc, F
        R = S
        if len(R) == 8 or len(R) > 40000:
            break


def encode(w):
    k = w[-1][1]
    for a, c, g in reversed(w):
        k = 4096 * k + 64 * g + a
    return k


def interval(rows):
    spans = {}
    for i, x in enumerate(rows):
        key = x[:-1], x[-1][0]
        spans.setdefault(key, i)
        assert spans[key] % 65536 + spans[key] // 65536 == i
        spans[key] += 65536
    return spans


def tables(R, S, cc, F):
    indices = {y: i for i, y in enumerate(S)}
    rg = interval(R)
    sg = interval(S)
    rows = []
    links = [0] * len(R)
    for x in R:
        dest = rg.get((x[1:], x[-1][1]), 0)
        off = len(links) - (dest % 65536)
        sp = sg.get((x, x[-1][1]), 0)
        rows.append((off << 40) + (cc[x] << 24) + sp)
        for j in range(dest // 65536):
            z = R[dest % 65536 + j]
            y = x + (z[-1],)
            assert x[1:] == z[:-1]
            links.append(0 if cc[x] > cc[z] else F[y] if y in F else indices[y])
    return rows, links


def packed(data, width=None):
    if width is None:
        width = max(1, max(data).bit_length())

    def pack(arr):
        tot = 0
        for v in reversed(arr):
            assert 0 <= v < 1 << width
            tot = (tot << width) + v
        return hex(tot)

    def rec(l, r):
        if r - l == 1:
            return pack(data[l * 128 : r * 128])
        i = (l + r) // 2
        return (
            "(if i < "
            + str(128 * i)
            + " then\n  "
            + rec(l, i)
            + " else\n  "
            + rec(i, r)
            + ")"
        )

    return (
        "(fun i => packed "
        + str(width)
        + " "
        + rec(0, (len(data) + 127) // 128)
        + " (i%128))"
    )


def graph(R):
    rg = interval(R)
    return (
        "⟨"
        + str(len(R))
        + ", "
        + packed([encode(x) * 2**24 + rg.get((x[1:], x[-1][1]), 0) for x in R])
        + "⟩"
    )


def start(R):
    spans = interval(R)
    lookup = [0] * (64 * 34)
    for i, ((a, c, g),) in enumerate(R):
        lookup[64 * a + c] += i << (10 * g)
    return packed([spans.get(((), a), 0) for a in range(34)]), packed(lookup)


def summarize(survivors):
    """Check entire windows, including all cancellation factors."""
    cycles = Counter()
    for window in survivors:
        if len(window) < 16 or window[8:] != window[:-8]:
            print("The surviving windows are not all eight-periodic.")
            return
        period = tuple((a, g) for a, c, g in window[:8])
        cycles[min(period[i:] + period[:i] for i in range(8))] += 1
    for period, count in sorted(cycles.items()):
        print(
            count,
            "windows",
            tuple(a for a, g in period),
            "cancellations",
            tuple(g for a, g in period),
        )


def write(layers, *, check=False):
    files = Path(__file__).resolve().parents[1] / "proofs"
    assert len(layers) == 21 and len(layers[-1][1]) == 8
    summarize(layers[-1][1])
    prev = "Graph"
    for j, (lo, hi) in enumerate(
        [(1, 2), (3, 4), (5, 7), (8, 9), (10, 14), (15, 21)], 1
    ):
        unit = f"Certificate{j}"
        with StringIO() as f:

            def emit(*args):
                print(*args, file=f)

            emit("import " + prev)
            emit("""/-! Generated by experiments/certificate.py. The kernel checks each layer. -/
namespace OddGreedy.Sieve
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false""")
            for i in range(lo, hi + 1):
                R, S, cc, F = layers[i - 1]
                if i == 1:
                    emit("def G1 : Graph :=", graph(R))
                    s, l = start(R)
                    emit("def starts : ℕ → ℕ :=", s)
                    emit("def lookup : ℕ → ℕ :=", l)
                    emit(
                        "theorem initial : beginCheck G1 starts lookup = true := by decide +kernel"
                    )
                rows, links = tables(R, S, cc, F)
                emit(f"def G{i + 1} : Graph :=", graph(S))
                emit(f"def P{i} : Plan := ⟨" + packed(rows) + "," + packed(links) + "⟩")
                chunk = 384
                args = f"G{i} G{i + 1} P{i} {i - 1}"
                if len(R) <= chunk:
                    emit(f"theorem layer{i} : valid {args} = true := by decide +kernel")
                    continue
                join = ""
                for k in range(0, len(R), chunk):
                    sub = f"chunk{i}_{k}"
                    ln = min(len(R) - k, chunk)
                    emit(
                        f"theorem {sub} : chunk (check {args}) {k} {ln} = true := by decide +kernel"
                    )
                    join = f"(join {join} {sub})" if join else sub
                emit(f"theorem layer{i} : valid {args} = true := assemble {join}")
            if hi == len(layers):
                emit(f"theorem last : finalCheck G{hi + 1} = true := by decide +kernel")
                emit(
                    "theorem collapse : Collapse := by\n  intro u v d q t\n  have h1 := t.beginFits initial"
                )
                for k in range(1, hi + 1):
                    emit(f"  have h{k + 1} := t.refineFits h{k} layer{k}")
                emit(f"  exact t.finish h{hi + 1} last")
            emit("end OddGreedy.Sieve")
            path = files / (unit + ".lean")
            if check:
                assert path.read_text() == f.getvalue(), path
                print(unit, "matches")
            else:
                path.write_text(f.getvalue())
        prev = unit


if __name__ == "__main__":
    import sys

    if len(sys.argv) == 1 or sys.argv[1:] == ["--check"]:
        write(list(make(33, 22)), check=len(sys.argv) > 1)
    else:
        B = int(sys.argv[1])
        assert 16 <= B <= 36
        for R, S, cc, F in make(B, 25):
            pass
        summarize(S)
