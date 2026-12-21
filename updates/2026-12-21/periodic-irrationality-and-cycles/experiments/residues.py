"""Bounded local computations. All classes over-approximate possible infinite inputs."""
from math import gcd
WORDS = ((8,11,16,13,16,11,8,13), (19,20,29,20,19,34,25,34), (16,19,32,29,26,23,34,29))
PRIMES = ((2,11,13), (2,5,17,19,29), (2,13,17,19,23,29))

def probe(w, p, m, x, length=128, phase=0, trace=False):
    assert 0 < m < 2**512 and 0 <= length <= 256
    for k in range(phase, phase+length):
        if m == 1:
            return True
        assert m.bit_length() <= 1024 and 0 <= x < m
        a,c = w[k%8],w[(k+1)%8]
        if x%p == 0 or (x+c)%gcd(a,m):
            return False
        M = m*gcd(m,2*x+c)
        d = gcd(a,M)
        if trace: print(k,m,x,M,d)
        if x*(x+c)%d:
            return False
        m = M//d
        x = x*(x+c)//d*pow(a//d,-1,m)%m
    return True

def lifts(w,p,depth,phase=0,length=128):
    assert 1 <= depth <= 40
    S = [0]
    m = 1
    for _ in range(depth):
        assert len(S) * p <= 2000000
        S = [x+i*m for x in S for i in range(p) if probe(w,p,m*p,x+i*m,length,phase)]
        m *= p
        yield m,S

def analyze():
    for r,w in enumerate(WORDS):
        print('cycle',r)
        for p in PRIMES[r]:
            print('prime',p)
            for j in range(8):
                if p==2 and r!=2: break
                c=w[(j+1)%8]
                for m,values in lifts(w,p,13 if p==2 else 2,j,16):
                    slopes={gcd(m,2*x+c) for x in values}
                    if p!=2:
                        if len(slopes)==1 and p not in slopes or m==p*p:
                            print(j,'mod',m,'#',len(values),'slope parts',sorted(slopes),'samples', sorted(values)[:6])
                            break
                    elif len(slopes)==1 and max(slopes)*2 < m:
                        print(j,'mod',m,'#',len(values),'slope parts',sorted(slopes),'samples',sorted(values)[:6])
                        break
            if p==2 and r==1:continue
            print('counts',[(m,len(S),min(S)) for m,S in lifts(w,p,{2:18,5:8,11:5,13:6,17:3,19:3,23:2,29:6}[p],length=64)])

if __name__=='__main__':
    analyze()
