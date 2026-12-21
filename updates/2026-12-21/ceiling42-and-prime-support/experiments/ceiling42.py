"""Generate or check the 21 refinements for the five cycles through 42.

The generator and the SCC algorithm are untrusted. Each edge either drops
rank, carries a modulus that kills its window, or names a checked successor.
Run with python3 -B so that importing the reference leaves it unchanged.
"""
from collections import defaultdict
from io import StringIO
from pathlib import Path
import sys

import networkx as nx

ROOT = Path(__file__).resolve().parents[1]
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT / "ref-core-odd" / "experiments"))
from certificate import check2, fail, find, graph, interval, opts, packed, tables

CYCLES = [
    (8, 11, 16, 13, 16, 11, 8, 13),
    (19, 20, 29, 20, 19, 34, 25, 34),
    (16, 19, 32, 29, 26, 23, 34, 29),
    (23, 24, 25, 36, 23, 30, 37, 30),
    (24, 35, 36, 37, 40, 27, 32, 37),
]
BOUND = 42
# A single rotation breaks this exceptional cycle. Higher prime powers
# are cheaper on the shorter lists after the low-modulus refinements.
DYADIC = (13, 22, 23, 16, 17, 32, 13, 8, 11, 16)
ADD = {
    2: [3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31,
        32, 37, 41, 43, 47, 49, 64, 81, 121, 125, 128, 169],
    14: [243, 256],
    15: [289, 343, 361, 512],
    16: [529, 625, 729, 841, 961, 1024],
    21: [2401],
}


def ranks(g):
    parts = sorted(nx.strongly_connected_components(g), key=min)
    dag = nx.condensation(g, scc=parts)
    order = reversed(list(nx.lexicographical_topological_sort(dag)))
    return {x: r for r, j in enumerate(order) for x in parts[j]}


def refine():
    rows = [(e,) for a in range(2, BOUND + 1) for e in opts(a, BOUND)]
    moduli = []
    for length in range(2, 23):
        moduli.extend(ADD.get(length, []))
        nxt = defaultdict(list)
        for x in rows:
            nxt[x[:-1], x[-1][0]].append(x[-1])
        g = nx.DiGraph()
        g.add_nodes_from(rows)
        dead = {}
        for x in rows:
            for e in nxt[x[1:], x[-1][1]]:
                w = x + (e,)
                m = 1 if length == 2 and check2(w) else find(w, moduli)
                if not m and length == 10 and tuple(a for a, c, q in w) == DYADIC:
                    if fail(16384, w):
                        m = 16384
                if m:
                    dead[w] = m
                else:
                    g.add_edge(x, w[1:])
        rank = ranks(g)
        out = [x + (y[-1],) for x in rows for y in g[x] if rank[x] == rank[y]]
        dead = {w: m for w, m in dead.items() if rank[w[:-1]] <= rank[w[1:]]}
        assert max(len(rows), len(out)) < 65536
        print(f"length {length:2}   {len(rows):5} -> {len(out):5}   "
              f"{len(dead):4} residue exclusions", flush=True)
        yield rows, out, rank, dead
        rows = out


def initial(rows):
    spans = interval(rows)
    lookup = [0] * (64 * (BOUND + 1))
    assert len(rows) == 1081 < 2048
    for i, ((a, c, q),) in enumerate(rows):
        lookup[64 * a + c] |= i << (11 * (q // 2))
    return packed([spans.get(((), a), 0) for a in range(BOUND + 1)]), packed(lookup)


def terminal(rows):
    tags = {}
    for r, w in enumerate(CYCLES):
        for i in range(8):
            tags[tuple((w[j % 8], w[(j + 1) % 8], 1) for j in range(i, i + 22))] = 8*r + i
    labels = [tags[x] for x in rows]
    assert sorted(labels) == list(range(40))
    return packed(labels)


def layer(emit, i, rows, out, rank, dead):
    if i == 1:
        emit("def G1 : Graph :=", graph(rows))
        starts, lookup = initial(rows)
        emit("def starts : ℕ → ℕ :=", starts)
        emit("def lookup : ℕ → ℕ :=", lookup)
        emit("theorem initial : beginCheck G1 starts lookup = true := by decide +kernel")
    plan, links = tables(rows, out, rank, dead)
    emit(f"def G{i+1} : Graph :=", graph(out))
    emit(f"def P{i} : Plan := ⟨" + packed(plan) + "," + packed(links) + "⟩")
    args = f"G{i} G{i+1} P{i} {i-1}"
    # Cap the number of active residue images per proof, especially on
    # layers with expensive prime squares. The end cases still fit in
    # a single kernel computation.
    size = 256 if i <= 2 else (16 if i == 15 else 128)
    if len(rows) <= size:
        emit(f"theorem layer{i} : valid {args} = true := by decide +kernel")
        return
    acc = ""
    merged = ""
    for k in range(0, len(rows), size):
        sub = f"chunk{i}_{k}"
        n = min(len(rows) - k, size)
        emit(f"theorem {sub} : Segment (check {args}) {k} {n} := ⟨by decide +kernel⟩")
        acc = f"(Segment.append {acc} {sub})" if acc else sub
        # Bound the number of simultaneous kernel tasks in the large files.
        # Synchronous joins let earlier chunks finish before the next group.
        if (k//size + 1) % 12 == 0:
            start = k - 11*size
            group = f"batch{i}_{start}"
            emit("set_option Elab.async false in")
            emit(f"theorem {group} : Segment (check {args}) {start} {k+n-start} := {acc}")
            merged = f"(Segment.append {merged} {group})" if merged else group
            acc = ""
    proof = f"(Segment.append {merged} {acc})" if merged and acc else merged or acc
    emit(f"theorem layer{i} : valid {args} = true := Segment.complete {proof}")


def write(check):
    layers = refine()
    prev = "Segments42"
    for j, (lo, hi) in enumerate([(1, 2), (3, 4), (5, 5), (6, 6), (7, 7),
                                  (8, 9), (10, 12), (13, 21)], 1):
        unit = f"Refine42_{j}"
        with StringIO() as f:
            def emit(*args):
                print(*args, file=f)

            emit("import " + prev)
            emit("""/-! Generated by experiments/ceiling42.py. Each layer is checked by the kernel. -/
namespace OddGreedy.Box42
open Sieve
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async true""")
            for i in range(lo, hi + 1):
                data = next(layers)
                layer(emit, i, *data)
            if hi == 21:
                emit("def tags : ℕ → ℕ :=", terminal(data[1]))
                emit("theorem last : terminal G22 tags = true := by decide +kernel")
                emit("""theorem Trace.exact_cycle {u v d q : ℕ → ℕ} (t : Trace u v d q) :
    ∃ s r, r < 5 ∧ ∀ i, u (s+i) = cycle r i ∧ q (s+i) = 1 := by
  have h1 := t.beginFits initial""")
                for k in range(1, hi + 1):
                    emit(f"  have h{k+1} := t.refineFits (n := {k-1}) h{k} layer{k}")
                emit(f"  exact t.finish h{hi+1} last")
            emit("end OddGreedy.Box42")
            path = ROOT / "proofs" / (unit + ".lean")
            if check:
                assert path.read_text() == f.getvalue(), path
                print(unit, "matches")
            elif not path.exists() or path.read_text() != f.getvalue():
                path.write_text(f.getvalue())
        prev = unit
    assert next(layers, None) is None


if __name__ == "__main__":
    assert sys.argv[1:] in ([], ["--check"])
    write(bool(sys.argv[1:]))
