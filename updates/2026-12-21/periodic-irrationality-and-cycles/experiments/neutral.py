"""Check the finite residue transitions used for the eventual isometries.

Only one turn is evaluated for each input. A state (m,x) stands for
all integers congruent to x modulo m. Run with timeout 10s.
"""
from itertools import product
from math import gcd
from residues import WORDS


def turn(r, p, phase, m, x):
    w = WORDS[r]
    states = {}
    for k in range(phase, phase + 8):
        assert 0 < x < m < 2**32 and x % p != 0
        states[k % 8] = (m, x)
        a, c = w[k % 8], w[(k + 1) % 8]
        m *= gcd(m, 2*x + c)
        d = gcd(m, a)
        assert x*(x+c) % d == 0
        m //= d
        x = x*(x+c)//d * pow(a//d, -1, m) % m
    return m, x, states


def images(f, depth):
    s = set(f)
    for i in range(1, depth + 1):
        s = {f[u] for u in s}
        print('image', i, sorted(s))
    assert {f[u] for u in s} == s
    return s


def binary():
    print('cycle 1, p=2, starting at phase 0 modulo 32')
    f = {}
    for x in range(1, 32, 2):
        m, y, path = turn(1, 2, 0, 32, x)
        assert m % 32 == 0
        f[x] = y % 32
        if x == 13:
            assert all(n % 8 == 0 for n, _ in path.values())
            assert [path[k][1] % 8 for k in range(8)] == [5, 7, 5, 1, 1, 1, 5, 3]
    assert images(f, 2) == {13}


def odd(p, phase, first, depth):
    print(f'cycle 2, p={p}, phase {phase}, first digit {first}')
    f, inputs = {}, {}
    crit = 1 if p == 23 else 7
    for u in range(p):
        m, y, path = turn(2, p, phase, p*p, first+p*u)
        assert m % (p*p) == 0 and y % p == first
        f[u] = y // p % p
        assert path[crit][0] % (p*p) == 0
        inputs[u] = path[crit][1] % (p*p)
        if p == 23:
            assert f[u] == (2*u*u-u+3) % 23
            assert path[6][1] % 23 == 19
        else:
            assert f[u] == (2*u*u+4*u+13) % 17
    print('second-digit map', [f[u] for u in range(p)])
    s = images(f, depth)
    assert all(f[f[f[u]]] == u for u in s)
    c = WORDS[2][(crit+1) % 8]
    for u, v in product(s, repeat=2):
        assert gcd(inputs[u] + inputs[v] + c, p*p) == p
    print('critical inputs modulo p^2', sorted(inputs[u] for u in s))
    print('exact chord valuation 1 for all', len(s)**2, 'ordered pairs')


if __name__ == '__main__':
    binary()
    odd(23, 0, 1, 4)
    odd(17, 7, 9, 6)
