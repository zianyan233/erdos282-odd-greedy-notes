"""Exact Hankel and simultaneous approximation checks, bounded to order 128.

Write z = 1/(8b), G_i(z) = Z_i/(2 b). Then
G_i(z)^2 = (1+8cz) G_{i+1}(8az^2/(1+8cz)).
All recurrences below use that equation coefficient by coefficient.
"""
from math import comb
from functools import lru_cache
from residues import WORDS, PRIMES

LIMIT=128

@lru_cache(None)
def series(r,i,n):
    assert 0<=n<=LIMIT
    a,c=WORDS[r][i], WORDS[r][(i+1)%8]
    if n==0: return (1,)
    nxt=series(r,(i+1)%8,n//2)
    g=[1]
    for k in range(1,n+1):
        s=8*c if k==1 else 0
        if k==2: s+=8*a*nxt[1]
        for j in range(2,k//2+1):
            s+=nxt[j]*(8*a)**j*(-8*c)**(k-2*j)*comb(k-j-2,k-2*j)
        s-=sum(g[j]*g[k-j] for j in range(1,k))
        assert s%2==0 and s.bit_length()<=2048
        g.append(s//2)
    return tuple(g)

def determinant(A):
    # Fraction-free elimination with row swaps.
    n=len(A)
    assert 1<=n<=32
    d=sign=1
    for i in range(n-1):
        k=next((j for j in range(i,n) if A[j][i]),None)
        if k is None:return 0
        if k!=i:
            A[i],A[k]=A[k],A[i]
            sign=-sign
        for j in range(i+1,n):
            for l in range(i+1,n):
                x=A[j][l]*A[i][i]-A[j][i]*A[i][l]
                assert x.bit_length()<=32768 and x%d==0
                A[j][l]=x//d
        d=A[i][i]
    return sign*A[-1][-1]

def rank(A,p):
    n=len(A)
    assert n<=128 and p<2**31
    r=0
    for i in range(n):
        k=next((j for j in range(r,n) if A[j][i]%p),None)
        if k is None:continue
        A[r],A[k]=A[k],A[r]
        inv=pow(A[r][i],-1,p)
        for j in range(r+1,n):
            f=A[j][i]*inv%p
            for l in range(i,n):A[j][l]=(A[j][l]-f*A[r][l])%p
        r+=1
    return r

def simultaneous(g,D,p):
    # Columns z^j G^m, 0 <= j <= D, m in {0,1,2,4,...,256}.
    n=10*(D+1)
    cols=[]
    v=[x%p for x in g[:n]]
    for m in (0,1,2,4,8,16,32,64,128,256):
        if m>1:
            v=[sum(v[j]*v[k-j] for j in range(k+1))%p for k in range(n)]
        for j in range(D+1):
            y=v if m else [1]+[0]*(n-1)
            cols.append([0]*j+y[:n-j])
    return rank(cols,p)

def check(r):
    g=series(r,0,LIMIT)
    P=PRIMES[r]
    print('cycle',r,'G coefficients',g[:6])
    values=[]
    for n in range(1,33):
        det=abs(determinant([list(g[i+2:i+2+n]) for i in range(n)]))
        if not det:print('zero Hankel',n);continue
        t=det
        val=[]
        for p in P:
            v=0
            while t%p==0:
                t//=p
                v+=1
            val.append(v)
        values.append((n,det.bit_length(),t.bit_length(),val))
    print('nonzero Hankel',len(values),'of 32; primes',P)
    print('order, bits, bits after removing symbol primes, valuations')
    for n in values:
        if n[0] in (1,2,4,8,16,24,32):print(*n)
    print('D, columns, ranks at two auxiliary primes and the symbol primes')
    for D in (1,2,3,5,8,11):
        print(D,10*(D+1),[simultaneous(g,D,p) for p in (1000000007,1000000009)+P])

if __name__=='__main__':
    for r in range(3):
        check(r)
