"""Independent small searches, finite critical tests and sampled output algebra."""
from fractions import Fraction as Q
from math import gcd
from random import Random
import re
import subprocess
import sys


def valuation(n, p):
    assert n > 0
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def primes(n):
    return [p for p in range(3, n+1, 2) if all(p % d for d in range(2, p))]


def critical(word, p, i, reps):
    # Direct modular evaluations. No early rejection of zero classes.
    l = len(word)
    a, g = word[i]
    m = p ** (1 + reps*sum(valuation(a*g, p) for a, g in word))
    while m > 10**9:
        m //= p
    x = (-g * word[(i+1) % l][0] * pow(2, -1, m)) % m
    for j in range(i, i+l*reps):
        a, g = word[j % l]
        c = word[(j+1) % l][0]
        if a % p == 0 and x % p == 0:
            return False
        div = p**valuation(a*g, p)
        if m <= div:
            return True
        u, rem = divmod(x*(x+g*c), div)
        if rem:
            return False
        m //= div
        x = (u * pow(a*g//div, -1, m)) % m
    return word[i][0] % p != 0 or x % p != 0


def first(word, p, i):
    # Only used when p divides a numerator and no cancellation.
    x = -word[i][1] * word[(i+1) % len(word)][0] * pow(2, -1, p) % p
    for j in range(i, i+len(word)):
        a, g = word[j % len(word)]
        c = word[(j+1) % len(word)][0]
        if a % p == 0:
            return x != 0 and (x+g*c) % p == 0
        x = x * (x+g*c) * pow(a*g, -1, p) % p
    raise AssertionError


def reference(l, b):
    P = primes(b)
    edges = {a: [(c,g) for c in range(2, b+1)
                 for g in range(1, (2*a-1)//c+1, 2)
                 if (a+c)%2 and gcd(a, g*c) == 1
                 and all(valuation(g,p)%2 == 0 for p in P if c%p == 0)]
             for a in range(2,b+1)}

    def walk(a, work):
        if len(work) == l:
            if a != work[0][0]:
                return
            for j in range(l):
                x,g = work[j]
                y,h = work[(j+1)%l]
                z = work[(j+2)%l][0]
                if not any((x*d*d + g*h*z) % (2*y) == 0 for d in range(1,2*y,2)):
                    return
            if work == min(work[j:] + work[:j] for j in range(l)):
                yield work
            return
        for c,g in edges[a]:
            if c >= (work[0][0] if work else a):
                yield from walk(c, work+[(a,g)])

    counts = [0,0,0]
    for a in edges:
        for word in walk(a, []):
            counts[0] += 1
            active = [p for p in P if any(x*g % p == 0 for x,g in word)]
            if not all(any(g % p == 0 for _,g in word)
                       or any(first(word,p,j) for j in range(l)) for p in active):
                continue
            counts[1] += 1
            if all(any(critical(word,p,j,4) for j in range(l)) for p in active):
                counts[2] += 1
    return counts


def check_search(binary):
    for n,b in [(2,43),(4,32),(6,18)]:
        actual = subprocess.check_output([binary,str(n),str(b),str(b),str(b)], text=True)
        found = list(map(int,re.search(
            r'modulo rotation (\d+) first-hit (\d+) passed odd capture test (\d+)',actual).groups()))
        assert found == reference(n,b), (n,b,found)
        print('independent count matched',n,b,found)
    w = [(a,1) for a in (16,19,32,29,26,23,34,29)]
    for p, expected in [(17,True),(23,True),(29,False)]:
        assert any(critical(w,p,j,4) for j in range(8)) == expected
    print('local controls on both sides of the critical test passed')


# Dense coefficient lists in ascending order.
def trim(a):
    while len(a)>1 and a[-1]==0:
        a.pop()
    return a


def mul(x,y):
    z = [Q(0)]*(len(x)+len(y)-1)
    for i,a in enumerate(x):
        for j,b in enumerate(y):
            z[i+j] += a*b
    return trim(z)


def add(x,y):
    return trim([a+b for a,b in zip(x+[0]*max(0,len(y)-len(x)),
                                     y+[0]*max(0,len(x)-len(y)))])


def compose(p,x):
    v=[Q(0)]
    for a in reversed(p):
        v=add(mul(v,x),[a])
    return v


def block(gaps):
    z=[Q(0),Q(1)]
    for s,t in zip(gaps,gaps[1:]):
        z=compose([t,-Q(1),1/s],z)
    return z


def recover(z):
    n=len(z)-1
    s=-2*z[-2]/(n*z[-1])
    if n==2:
        return [s,z[0]]
    R=[Q(0),-Q(1),1/s]
    powers=[[Q(1)]]
    for _ in range(n//2):
        powers.append(mul(powers[-1],R))
    U=[Q(0)]*(n//2+1)
    for j in reversed(range(len(U))):
        u=z[2*j]/powers[j][-1] if len(z)>2*j else Q(0)
        U[j]=u
        z=add(z,[-u*a for a in powers[j]])
    assert z==[0]
    next_gap=2*U[-2]/((n//2)*U[-1])
    return [s]+recover(compose(U,[-next_gap,Q(1)]))


def reconstruction():
    rng=Random(282)
    tries=0
    for stride in range(1,6):
        for _ in range(24):
            gaps=[]
            for j in range(stride+1):
                a=rng.randrange(2,41)
                gaps.append(Q(rng.randrange(1,2*a),a))
            z=block(gaps)
            assert recover(z)==gaps
            at_zero=compose(z,[gaps[0],Q(1)])
            assert at_zero[:3]==[gaps[-1],1,sum(1/s for s in gaps[:-1])]
            tries+=1
    print('exact recovery and quadratic coefficient identities',tries,'blocks of strides 1-5')


if __name__=='__main__':
    check_search(sys.argv[1])
    reconstruction()
