import sys
import time
from collections import defaultdict
from itertools import islice
from functools import cache
from math import gcd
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
        if (mask >> x) & 1:
            y |= 1 << z
    return y

def fail(m, w):
    r = (1 << m) - 1
    for e in w:
        r = adv(m, e, r)
        if not r:
            return True
    return False

def check2(w):
    (a, c, g), (_, e, f) = w
    H = root(g) ** 2 // g
    return not any((a * H * k * k + f * e) % (2 * c) == 0 for k in range(1, 2 * c, 2))

def refinements(B, max_len=28):
    """Yield each full set of surviving labelled windows, starting at length one."""
    ms = [4, 3, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32, 37, 41, 43, 47, 49, 53, 59, 61, 64]
    R = [(e,) for a in range(2, B + 1) for e in opts(a, B)]
    yield R
    for i in range(2, max_len + 1):
        if i == 10:
            ms += [81, 121, 125, 128, 169]
        if i == 14:
            ms += [243, 256, 289, 343, 361, 512, 529, 625, 729, 841, 961, 1024]
        if i == 18:
            ms += [1331, 1369, 1681, 1849, 2048, 2187, 2197, 2209, 2401, 3125, 4096, 8192, 16384]
        nxt = defaultdict(list)
        for x in R:
            nxt[x[:-1], x[-1][0]].append(x[-1])
        G = nx.DiGraph()
        G.add_nodes_from(R)
        for x in R:
            for e in nxt[x[1:], x[-1][1]]:
                y = x + (e,)
                if i == 2 and check2(y):
                    continue
                if any(fail(m, y) for m in ms):
                    continue
                G.add_edge(x, y[1:])
        cc = {x: j for j, t in enumerate(nx.strongly_connected_components(G)) for x in t}
        S = [x + (z[-1],) for x in R for z in G[x] if cc[x] == cc[z]]
        R = S
        yield R


def probe(B, max_len=28, cap=100000):
    t0 = time.time()
    windows = refinements(B, max_len)
    R = next(windows)
    print(f"=== B = {B} | initial |R1| = {len(R)} ===", flush=True)
    for i, S in enumerate(windows, 2):
        print(f"  step {i:2d}: |R|={len(R):5d} -> |S|={len(S):5d} ({time.time()-t0:.2f}s)", flush=True)
        R = S
        if len(R) > cap:
            print("  CAP EXCEEDED, stopping before cycle enumeration")
            return
    G = nx.DiGraph((x[:-1], x[1:]) for x in R)
    print(f"  Final |R| = {len(R)}, edges in de Bruijn = {G.number_of_edges()}, nodes = {G.number_of_nodes()}")
    cycles = list(islice(nx.simple_cycles(G), 21))
    print("  Simple cycles count:", len(cycles) if len(cycles) <= 20 else "more than 20")
    for cyc in cycles[:20]:
        labels = tuple((v[0][0], v[0][2]) for v in cyc)
        syms, gs = zip(*min(labels[k:] + labels[:k] for k in range(len(labels))))
        print(f"    len={len(cyc)} max={max(syms)} syms={syms} gs={gs}")


if __name__ == "__main__":
    for b in [int(x) for x in sys.argv[1:]]:
        probe(b)
        adv.cache_clear()
        prec.cache_clear()
