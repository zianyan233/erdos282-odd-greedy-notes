# Arbitrary walks on four primes and arbitrary bounded sequences on three

A **local solution** of a numerator and cancellation word consists of coordinates \(b_i,d_i\) in the profinite integers satisfying
\[
             a_i d_i=b_i+g_i a_{i+1},\qquad b_i d_i=g_i b_{i+1}.
\]
We require odd \(b_i,d_i\) and \(b_i\) coprime to \(a_i\) at each index. We impose \(0<g_i a_{i+1}<2a_i\) on the ordinary positive symbols. All the words below have the stronger property that each finite prefix actually occurs on infinitely many ordinary proper rational inputs. No common ordinary input for the infinite word is asserted.

## 1. Four primes suffice for any walk

**Theorem.** Fix \(\lambda>\sqrt2\) and an arbitrary integer \(M\ge1\). There is \(K\) such that every sequence
\[
                  k_0,k_1,\ldots\ge K,\qquad k_{j+1}-k_j\in\{-1,1\}
\]
admits a local solution with all \(g_i=1\). Put \(P_j=2^{k_j}\). Its numerators can be chosen in blocks
\[
             P_j,\ X_j,\ P_{j+1},\ Y_j,\ P_{j+1},
\]
identifying the last term with the first of the next block. The supports of \(X_j,Y_j\) are exactly \(\{11,17\}\), \(\{13,17\}\) respectively, and
\[
                  \lambda^{-1}<a_{i+1}/a_i<\lambda .
\]
For every directed step there are at least \(M\) choices for **each** of the two odd entries, selectable independently at every occurrence. For a fixed initial \(P_0\) and a fixed walk, all finite lists of these choices are realized by ordinary starts \(P_0/b_0\).

In particular the local model allows unbounded growth on four fixed primes, the minimum possible by the [earlier uniform finite bound on three primes](repo-latest/docs/THREE_PRIMES.md). It permits any prescribed pauses in the growth by moving back and forth between adjacent levels. Restricting to two levels gives bounded words with at least \(M^{2n}\) different \(4n\)-edge prefixes for a fixed walk. One can prescribe a nonperiodic sequence of numerator choices. Every even center in these examples is dyadic.

### Sizes and residues

We can reduce \(\lambda\) to lie strictly between \(\sqrt2\) and 2. At a step \(P=2^k\) to \(P'=2^{k'}=tP,\ t=2\) or \(1/2\), require
\[
 \begin{array}{ll}
 X=17^a11^b,\quad b\equiv1\pmod{12},&
 X/P\equiv 3\ (k\ \mathrm{odd}),\ 5\ (k\ \mathrm{even})\pmod{13},\\
 Y=17^c13^d,\quad d\equiv1\pmod{10},&
 Y/P'\equiv3\pmod{11}.
 \end{array}
\]
All four exponents are positive. For \(k\bmod12=0,1,\ldots,11\) one can take respectively
\[
               a\bmod6=1,5,2,0,3,1,4,2,5,3,0,4 .
\]
Take \(c\equiv3-k'\bmod10\). The residues follow from the powers of 17 at the two primes. Also \(X\equiv3,\ Y\equiv5\bmod8\).

Take \(X\) in a fixed small open logarithmic neighborhood of \(\sqrt{PP'}\), and \(Y\) in one of \(P'\). Any radius smaller than \(\log(\lambda/\sqrt2)\) works. There are at least \(M\) such choices in each case, uniformly at all sufficiently large levels. Indeed the ratio of the two exponent-step logarithms is irrational by unique factorization. In the first exponent class one can choose a finite set of exponents giving a sufficiently fine net modulo the second step logarithm by irrational rotation. Take \(M\) disjoint translates of that net in the same class. At large targets each net gives a solution with positive second exponent. Unique factorization separates the \(M\) solutions. Only finitely many residue classes occur. This also proves the size assertions.

### Local inverse equations

Use an edge \(A\to C\) with output denominator \(b'\). Solve either
\[
                  b(b+C)=A b',\qquad A d^2-Cd=b',\quad b=Ad-C.
\]
At a prime dividing \(A\) and for a unit \(b'\), the second equation has a simple unit root modulo the prime, since \(C\) is a unit there. Lift it by solving for one new digit at a time. This restores \(b\equiv-C\) modulo the full prime part of \(A\). Whenever the first equation is used with \(A,b'\) units, both factors on its left are units.

At **17**, both sorts of odd term are divisible by 17. If a dyadic source \(D\) precedes an odd term which in turn precedes \(rD\), the residue required at \(D\) is a square root of \(-rD^2\). The three possibilities \(r=2,1/2,1\) all give nonzero squares, and the roots are simple. Use the second equation at each odd source.

At **2**, the source dyadics restore the negative of the following odd term modulo at least 8. For any intervening odd source \(A\) with following dyadic \(D\) and next odd source \(C\), complete the square
\[
                        (b+D/2)^2=D^2/4+A b'\equiv-AC\equiv1\pmod8 .
\]
Here \(K\ge3\), and the odd types alternate even through a reversal of direction. Every such unit has an odd square root by the usual successive lifts, changing the bit one below the current precision to correct the next bit of the square. The second equation at the preceding dyadic has odd derivative.

At **11 and 13**, between successive visits to an odd term divisible by the chosen prime, the four sources and the following numerator, in units of the first dyadic \(D\), reduce to
\[
                               1,\ x,\ s,\ 0,\ rs .
\]
At 11 the intervening odd term is \(Y_j\), \(D=P_{j+1},s=1,r=P_{j+2}/P_{j+1}\). At 13 it is \(X_j\), \(D=P_j,s=P_{j+1}/P_j,r=1\). The last zero source gives denominator \(-rsD\) modulo the prime. For the other three sources choose denominator residues \(vD,wD,szD\) in that order. The equations needed are
\[
             z^2=-r,\qquad w(w+s)=sxz,\qquad v(v+x)=w .
\]

| Prime | \(s\) | \(r\) | \(x\) | \(z\) | \(w\) | \(v\) |
|---:|---:|---:|---:|---:|---:|---:|
| 11 | 1 | 2 | 3 | 3 | 4 | 1 |
| 11 | 1 | \(1/2\) | 3 | 4 | 7 | 3 |
| 13 | 2 | 1 | 3 | 8 | 5 | 3 |
| 13 | 2 | 1 | 5 | 5 | 7 | 10 |
| 13 | \(1/2\) | 1 | 3 | 5 | 10 | 2 |
| 13 | \(1/2\) | 1 | 5 | 8 | 7 | 10 |

Every entry used as a denominator is a unit and \(2z,2w+s,2v+x\) are nonzero. Thus the indicated first-equation lifts work for any input at the far end with the prescribed residue. Solving at the preceding zero source restores its congruence. One uses a terminal subpath of the table at the beginning of the word if needed. Crucially, at 11 a row can be chosen using the *next* direction, and no previous row prescribes more digits there than the zero-source solve already restores.

### Infinite compatibility and finite ordinary starts

At each support prime the preceding lifts give solutions to arbitrarily long prefixes by starting sufficiently far in the future. The unit equations on finite prefixes cut out nested nonempty closed sets in a countable product of compact unit groups, so a single solution at that prime works forever. Outside these primes all the \(a_i\) are units. Start for instance with 1 at each such prime and use the forward equations. This proves the simultaneous profinite assertion.

Through a fixed horizon every \(b_i,d_i\) is a rational polynomial in \(b_0\). The finitely many unit conditions are open at each of the four primes. Chinese remaindering supplies arbitrarily large ordinary \(b_0>2P_0\) satisfying them. At the remaining primes integrality is automatic. Thus the rational coordinates are integers, and every \(a_i/b_i\) is reduced. Positivity follows by the recursion. The inequalities \(0<d_i-b_i/a_i<2\) make the odd \(d_i\) the greedy choice. Since \(b_0/a_0>2\), each new reciprocal \(b_{i+1}/a_{i+1}=(b_i/a_i)d_i/(d_i-b_i/a_i)\) exceeds \(d_i\). This gives distinct choices as required.

[The exact check](experiments/r3_walks.py) tests the table, all exponent classes, and finite sample levels \(32768,32769,32770\) at \(\lambda=3/2\). At these respective levels it finds 5, 6, 7 options for \(X\) going up, 4, 5, 6 going down, and 24, 27, 27 for a level term \(Y\).

## 2. Arbitrary bounded sequences already on three fixed primes

**Theorem.** For any \(M\ge2\) there is a single ceiling, depending on \(M\), and a single initial numerator such that every sequence on an alphabet of \(M\) letters is realized locally with that ceiling and support \(\{2,3,19\}\). One letter is read off every six steps. The cancellation sequence is periodic, independent of the letters. Every finite initial string is attained by ordinary rationals.

Use the [six-step construction](R3_INTERSECTION.md#sharpness-for-local-and-finite-tests) with \(q=19\), in the form
\[
 X \xrightarrow{1}2Q \xrightarrow{1}3X \xrightarrow{1}P
 \xrightarrow{7}O \xrightarrow{1}P/2 \xrightarrow{5}X .
\]
An explicit instance with eight choices uses
\[
            X=3^{2155},\quad Q=19^{804},\quad P=2^{3418}.
\]
Take \(O=3^i19^j\) with \((i,j)\) from
\[
 (2150,2),\ (1965,71),\ (1882,102),\ (1697,171),\
 (1429,271),\ (1161,371),\ (976,440),\ (893,471).
\]
They all satisfy \(O\equiv1\bmod32\) and \(P/4<O<2P/7\). The same residue parameters \(d=5,z=5,w=4\) work in all cases, as checked by [exact arithmetic](experiments/r3_walks.py). In particular the local proof permits **every switch of letters**. At 3 the middle terms must be multiples of 3, and the square tests between them are independent of \(O\). At 19 the required input residue at \(O\) is \(-P/2\bmod19\) and the other equations do not use its nonzero digits. At 2 only \(O\bmod32\) enters the tests. The solve at \(P\) restores \(b_P\equiv-7O\bmod64\) for the \(O\) of that block. The subsequent backward solve at \(3X\) needs this only modulo 32. At 5 and 7 the initial valuations 2 are preserved using the same cancellation word. Thus the compactness and finite realization proof there applies to an arbitrary sequence of letters.

For unbounded alphabet size, keep the residue classes of the three exponents of \(X,Q,P\) modulo \(72\) and increase them simultaneously so that \(Q/X,P/X\) approach their original values. Indeed there are arbitrarily large positive \(n\) for which both \(n\log3/\log19\) and \(n\log3/\log2\) approach integers. This follows by subdividing the unit square and subtracting two of the first sufficiently many multiples in the same box. Irrationality of the first ratio makes the differences unbounded as the boxes shrink. Add \(72n\) to the exponent of \(X\) and 72 times the two approximating integers to the other exponents. The strict size tests persist. All tests in the six-step construction stay unchanged, since the odd-unit orders modulo 32 divide 8, those modulo 19 divide 18, and the tests at 3 use only the residues modulo 3.

It remains to select \(M\) letters \(O\) at this new scale. Take both \(i,j\) positive multiples of 8, so \(O\equiv1\bmod32\). The open interval of allowed logarithms has length \(\log(8/7)>0\). The same disjoint-net argument as in §1 gives at least \(M\) choices at every sufficiently large scale. This proves the theorem. In particular a finite bound on the numerators need not force eventual periodicity in the local model, even on three fixed primes.

## 3. A restriction on ordinary starts despite all the branching

Let \(B\to\infty\) bound the **ordinary starting denominator**, and consider all the choices in §1 simultaneously. Fix \(k_0\) and a sequence \(L_j\to\infty\), with arbitrarily slow divergence allowed. Among initial denominators up to \(B\), at most \(B^{o(1)}\) can realize an infinite walk satisfying \(k_j\ge L_j\). This holds even allowing all positive exponents on the indicated prime supports with the ratio bounds, without restricting to the listed residue classes. It suffices to take the stipulated cap below 2, or to require that both ratios across each edge lie strictly below 2. The count also holds for finite starts surviving through the stopping rule below.

Write \(R=\log_2 B\). Stop each walk at the first whole block count \(n\) with
\[
                  S_n=\sum_{j<n}(k_j+k_{j+1}-2)>R .
\]
Here \(K\ge3\). Since the increments are positive, bounded by \(2(k_0+j)+1\) and bounded below by a sequence tending to infinity, \(n=o(R)\) uniformly and \(S_n=O(R)\).

For a given word through that point, record the residues modulo 4 of the input denominators at the odd sources, at most \(4^n\) possibilities. Compare two solutions \(b,\tilde b\) of this same data. The exact identity
\[
 a_i(b_{i+1}-\tilde b_{i+1})
       =(b_i-\tilde b_i)(b_i+\tilde b_i+a_{i+1})
\]
has last factor odd at every even source and of valuation exactly one at every odd source. At an odd source the two odd inputs agree modulo 4 and the next numerator is divisible by 4. Telescoping forces \(2^{S_n}\mid b_0-\tilde b_0\), so at most one start through \(B\) can give the data.

At fixed \(n\) there are at most \(2^n\) level walks. For a fixed walk there are at most \(C(k_j+2)^2\) choices in block \(j\). Each of its two odd entries lies in a log interval of bounded length with \(O(k_j+2)\) choices of one exponent and \(O(1)\) choices of the other. Since \(\sum_{j<n}(k_j+2)=O(R)\), the arithmetic-geometric mean inequality gives a log count for all the data of
\[
                      O\big(n+n\log(1+R/n)\big)=o(R).
\]
Summing over at most \(O(R)\) lengths proves the bound. The fixed lower envelope matters when taking the union of walks.

**Application to the extremal example.** The same \(B^{o(1)}\) conclusion holds simultaneously for all the [five-prime patterns](R3_EXTREMAL.md#2-a-five-prime-infinite-local-trajectory-and-ordinary-rational-prefixes) with fixed \(c,C>0\) such that \(c(i+1)\le a_i\le C(i+1)\). Allow arbitrary \(g_i\in\{1,3\}\) and arbitrary numerators of the indicated alternating supports. At 11 and 13 record the denominator residue at each even source. The secant factor \(b_i+\tilde b_i+g_i a_{i+1}\) is a unit there because the next odd numerator is divisible by both primes and the input denominators are units at both. This last fact follows from reduction at that next odd numerator and \(g_i b_{i+1}=b_i d_i\). At odd sources both input denominators equal \(-g_i a_{i+1}\) modulo the two primes, again making the factor a unit. The left side of the secant identity now has coefficient \(g_i a_i\). The combined modulus dividing the initial difference is at least \(\prod_{j<n}a_{2j+1}\) for \(2n\) steps. Taking \(n=\lceil 2\log B/\log\log B\rceil\) makes this greater than \(B\) for large \(B\). There are at most \(\exp(O(n\log\log(n+3)))=B^{o(1)}\) choices of the word and recorded residues, since each entry has a fixed finite support and exponents \(O(\log(n+2))\). This gives the claim.

These counts are consistent with an isolated ordinary survivor. No count of profinite choices, even for arbitrary prescribed nonperiodic words, yields such an integer by compactness.
