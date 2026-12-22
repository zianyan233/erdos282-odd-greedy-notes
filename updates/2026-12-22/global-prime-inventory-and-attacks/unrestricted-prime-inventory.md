# Unrestricted global prime-inventory obstruction

**Status: OPEN_PARTIAL.** Paper-level result; no Lean verification claimed; does not solve Erdős #282.

**I did not obtain an unconditional proof or disproof of Erdős #282.** In particular, I have not resolved the integer-realization obstruction for the surviving bounded words.

The strongest progress I obtained is a **global prime-inventory obstruction that does not require a finite rise cap**. It also gives a way of accounting for the possible exceptions to prime-only corridors: rather than bounding the number of composites separately on each climb, one can charge exceptions against a single missing prime-factor slot shared by an entire collection of climbs.

The obstruction still has an escape case, which I describe precisely below.

## The global obstruction

Use reduced remainders \(a_i/b_i\), choices \(n_i\), and cancellation factors \(g_i\), after stripping off the initial prefix where deletion matters. Thus
\[
b_i+g_i a_{i+1}=a_i n_i,\qquad
g_i b_{i+1}=b_i n_i,\qquad
0<g_i a_{i+1}<2a_i.
\]

For a cancellation-free interval \([u,v)\), define
\[
E(u,v)=\sum_{i=u}^{v-1}(a_{i+1}-a_i-3)_+,
\qquad
D(u,v)=\frac{a_v-a_u}{1+E(u,v)}.
\]
The denominator here charges for the **total excess of large rises**, rather than assuming that large rises never occur.

Define the cumulative record
\[
R_m=\max\bigl(\{0\}\cup
 \{D(u,v):0\le u<v\le m,\ g_i=1\ (u\le i<v)\}\bigr)
\]
and its cancellation-budget profile
\[
W(T)=\sup\{R_m:g_i<T\text{ for every }i<m\}.
\]

These quantities are defined on every hypothetical infinite trajectory, with no restriction on its numerator growth or cancellation pattern.

I obtain the unconditional necessary bound
\[
\boxed{\displaystyle
\liminf_{T\to\infty}\frac{W(T)}{T^{3/2}}\le 3.}
\tag{1}
\]

More importantly, the structure of the **positive-liminf case** is highly restricted. Here is the part that goes beyond counting composites on individual climbs.

Write \(\Omega_{>P}(n)\) for the number of prime factors of \(n\) exceeding \(P\), counted with multiplicity. If the liminf in (1) is positive, there is a constant \(\delta>0\) and arbitrarily large primes \(P=n_d\) such that, putting
\[
M=\min\{m:R_m\ge\delta P^3\},
\]
one has
\[
\boxed{\displaystyle
\sum_{d<i<M}\bigl(\Omega_{>P}(n_i)-1\bigr)_+\le1.}
\tag{2}
\]

There is a further accounting constraint: a nonzero contribution in (2) requires an earlier index \(j\) in that same range satisfying
\[
\boxed{\displaystyle 3^{v_3(n_j)}\ge n_j^{1/4}.}
\tag{3}
\]
There can be at most one index in the range with no prime factor exceeding \(P\).

In particular, consider **all** cancellation-free intervals in the prefix ending at \(M\) for which
\[
D(u,v)\ge20P^2.
\]
Throughout their middle thirds, measured in numerator gain, every choice is a prime exceeding \(P\), **with at most one common exceptional index across the entire collection of intervals**. This is not a separate allowance of one composite on each interval.

The mechanism behind this is that the denominator inventory at one common cut has almost exactly enough logarithmic capacity for one large prime per preceding choice.

## Derivation

I give the argument because the distinction between a bound at a common cut and a bound on separate intervals is essential.

### 1. A crossing inequality that permits arbitrary rises

First,
\[
R_{m+1}\le R_m+3,
\qquad\text{so}\qquad R_m\le3m.
\tag{4}
\]
Indeed, extending any eligible interval by a rise \(s\) increases its numerator gain by \(s\) and its excess by \((s-3)_+\). The resulting quotient is at most the old quotient plus three.

Suppose \(5\le p<q\) are distinct primes in the denominator throughout a cancellation-free interval. There is an absolute \(C\) such that
\[
D(u,v)\le3pq+Cp.
\tag{5}
\]

To see this, first take the portion on which \(3\mid b_i\). All numerators avoid multiples of \(3,p,q\). By CRT there is a forbidden triple
\[
r,\quad r+1,\quad r+2
\]
repeated with period \(3pq\), with the three respective entries divisible by \(3,p,q\).

A rise of size \(s\le3\) cannot cross such a triple. A larger rise can cross at most \((s-3)_+\) of these triples. Counting the triples between the two endpoint heights gives a gain bound of \(3pq(1+E)\).

The portion on which \(3\nmid b_i\) needs a different argument. There cannot be two consecutive rises by three while the three associated denominators remain units modulo three. Otherwise the three numerators have the same nonzero residue \(c\) modulo three. The first choice being a unit forces \(b_i\equiv c\) and \(n_i\equiv-1\), hence \(b_{i+1}\equiv-c\), forcing the next choice to be divisible by three.

Also, on a cancellation-free interval, if \(a_i\) is odd then
\[
b_i^2+a_i a_{i+2}
=a_{i+1}(a_i n_{i+1}-b_i)\equiv0\pmod4.
\]
Consequently \(a_{i+2}-a_i\equiv2\pmod4\). In a portion without excess rises and without a factor three in the denominator, an odd-to-odd numerator increase is therefore at most two: an increase of six would require the prohibited consecutive rises by three.

The odd numerators cannot cross an odd multiple of \(p\) under this restriction. The gain on each such portion is bounded by \(2p+O(1)\). Splitting at the excess rises and at the possible introduction of three proves (5).

Now suppose
\[
p^e\Vert b_s,\qquad q^f\Vert b_s,
\qquad T=\min(p^{e+1},q^{f+1}).
\]
The valuation ratchet implies that neither of these powers can be lowered before a cancellation of size at least \(T\). Splitting any interval contributing to \(W(T)\) at the cut \(s\), and applying (5) to its later portion, yields
\[
\boxed{\displaystyle W(T)\le R_s+3pq+Cp.}
\tag{6}
\]

This is the crossing inequality used in the rest of the argument. Its important feature is the appearance of \(R_s\), which is at most linear in the index even when the actual numerators have undergone extremely large rises.

### 2. The inventory has a logarithmic slot budget

Suppose now that the liminf in (1) is positive, allowing initially also the possibility that it is infinite. Fix \(c>0\) such that
\[
W(T)\ge cT^{3/2}
\]
for sufficiently large \(T\).

Since \(W(g_i)\le R_i\), we have
\[
g_i\ll(1+R_i)^{2/3}\ll(i+1)^{2/3}.
\tag{7}
\]

At cut \(s\), call a denominator prime power \(p^e\Vert b_s\), \(p\ge5\), active if
\[
p^{e+1}>K(1+s)^{2/3},
\]
where \(K\) is sufficiently large.

For two active powers with bases \(p<q\), (6) and (4) imply
\[
\min(p^{e+1},q^{f+1})^{3/2}\ll pq.
\]
The minimum cannot be \(q^{f+1}\) once the threshold is large: that would imply \(q^3\ll pq\). Hence
\[
\boxed{\displaystyle q\ge c_1p^{(3e+1)/2}.}
\tag{8}
\]

List the active bases in increasing order as \(p_1,\ldots,p_h\), and put \(x_k=\log p_k\). Then
\[
x_{k+1}\ge\frac{3e_k+1}{2}x_k-O(1).
\tag{9}
\]
In particular,
\[
x_{k+1}\ge x_k+e_kx_k-O(1).
\]
Telescoping shows that the total logarithmic mass of any sublist of active powers is at most twice its largest individual logarithmic mass, plus \(O(s+1)\). Here the number of active powers is \(O(s+1)\), by the geometric spacing in (9).

The inactive powers have total logarithmic mass
\[
O\bigl((s+1)^{1/3}\log(s+2)\bigr),
\]
since their bases are \(O((s+1)^{1/3})\).

On the other hand, writing \(L_i=\log n_i\), the greedy equations give
\[
L_i=\kappa 2^i+O(i+1),\qquad \kappa>0.
\tag{10}
\]
This follows from \(L_{i+1}=2L_i+O(i+1)\), using \(a_i\le2^i a_0\); positivity of the limiting normalized logarithm follows from \(n_{i+1}>n_i(n_i-2)/2\).

For a prime power dividing \(n_i\), either its full exponent survives in \(b_{i+1}\), or its contribution is covered by \(g_i\). Thus the active non-three factors of \(n_i\) obey the mass bound above. The factor at three contributes at most one additional individual prime-power mass.

Combining this with (7) and (10), every sufficiently late choice contains a prime power \(Q\) satisfying
\[
Q\ge n_i^{1/4}.
\tag{11}
\]
The base of \(Q\) is not yet asserted to be large.

### 3. Obtaining the prime clocks

Take the first index \(v\) with \(R_v\ge S\), and a witnessing interval \([u,v)\). Set \(G=a_v-a_u\), so that \(G\ge S(1+E)\).

Let \(m\) be the first index in this interval reaching half the gain. The remaining gain is at least
\[
G/2-3-E.
\]
Therefore every pair \(5\le p<q\) in \(b_m\) satisfies \(pq\gg S\), by (5).

Furthermore, (6) applies with \(R_m<S\). Thus the spacing (8) holds for the primes in \(b_m\) from the second smallest onward, with the second smallest at least a constant times \(\sqrt S\).

For clarity, the resulting count is
\[
h+\frac12\#\{k:e_k\ge2\}
\le m-\log_2\log S+O(1),
\tag{12}
\]
where here \(h\) counts the distinct non-three prime factors of \(b_m\).

Indeed, choose a fixed \(B\) large enough to absorb the additive constant in (9). The shifted logarithms then satisfy
\[
x_{k+1}-B\ge\frac{3e_k+1}{2}(x_k-B).
\]
Each new prime consumes a factor of at least two in this multiplicative budget. An exponent at least two consumes a factor of at least \(7/2\) instead of two. The initial shifted logarithm is \(\gg\log S\), and the final prime-power logarithm is \(O(2^m)\). This proves (12), including the last exponent by using the bound on the last prime power.

Conversely, by (7), all cancellations preceding \(v\) are \(O(S^{2/3})\). For every
\[
j\ge \left\lceil\log_2\log S\right\rceil+C_2,\qquad j<m,
\]
the prime power selected in (11) exceeds every such cancellation.

These selected powers persist to \(b_m\) and have distinct bases: a second occurrence of the same base with both powers exceeding the cancellation budget would itself require a cancellation exceeding that budget. At most one selected base is three.

This lower count leaves only \(O(1)\) unused slots in (12). Since all choices in \([u,m)\) are cancellation-free, each extra distinct prime factor there consumes an unused slot, and each proper prime power consumes the additional exponent budget.

Consequently all but \(O(1)\) choices in \([u,m)\) are prime. The interval has gain at least \(G/2\), whereas its total excess is at most \(G/S\). It follows that there are arbitrarily late indices \(d\) with
\[
n_d,n_{d+1},n_{d+2},n_{d+3}\text{ all prime},
\qquad a_{d+1}\ge a_d.
\]

Put \(P=n_d\) and \(Q=n_{d+1}\). The last inequality and cancellation-free transition give \(Q<P^2\). Applying (6) to \(P,Q\) at their common cut gives
\[
W(P^2)\le R_{d+2}+3PQ+CP
\le 3P^3+o(P^3).
\]
This proves (1), including the exclusion of an infinite liminf.

### 4. Counting the slots once, across the entire future prefix

This is where the stronger rigidity enters.

Fix one of these prime clocks \(P=n_d\), and let
\[
M=\min\{m:R_m\ge\delta P^3\}.
\]
Choose \(\delta>0\) sufficiently small, depending only on the fixed positive lower bound for \(W(T)/T^{3/2}\).

Throughout the prefix preceding \(M\), (7) gives
\[
g_i\le C_3\delta^{2/3}P^2.
\tag{13}
\]
In particular \(P\) cannot be lost from the denominator once introduced.

At any cut up to \(M\), (6) gives the spacing (8) for **all** denominator primes at least \(P\): their first-loss thresholds are at least \(P^2\), so the \(R_s\) term is absorbed by choosing \(\delta\) small.

Every prime greater than \(P\) that is introduced must therefore be at least \(c_1P^2\). By again choosing \(\delta\) small in (13), none of those primes can occur a second time in a choice, since the repeated occurrence would force a cancellation at least that large.

Also the exponent of \(P\) in the denominator remains exactly one. An increase to exponent two would force the next larger denominator prime \(Q=n_{d+1}\) to satisfy
\[
Q\ge c_1P^{7/2},
\]
whereas \(Q<P^2\).

For \(d+4\le j<M\), the power in (11) exceeds \(P^{4-o(1)}\), by (10). If its base were a non-three prime below \(P\), that power would persist alongside \(P\), and (6) would give
\[
cP^3\le \delta P^3+O(P^2),
\]
which is impossible for our choice of \(\delta\).

Thus every such choice introduces a prime greater than \(P\), except possibly when its large power in (11) is a power of three. There is at most one such exception by (13). This accounts for (3).

Finally, list all denominator primes at least \(P\) at cut \(M\) as
\[
P=p_1<p_2<\cdots<p_N,\qquad p_k^{e_k}\Vert b_M.
\]

The preceding argument gives
\[
N\ge M-d-1.
\tag{14}
\]

But the shifted-logarithm budget, now starting at the **exact clock \(P\)**, gives
\[
e_N(\log P-B)\prod_{k<N}\frac{3e_k+1}{2}
\le L_{M-1}.
\]
Using (10) and \(\log P=L_d\), this becomes
\[
\boxed{\displaystyle
2^{N-(M-d)}
e_N\prod_{k<N}\frac{3e_k+1}{4}
\le1+o(1).
}
\tag{15}
\]

There are only two possibilities:

- \(N=M-d\). Every exponent is one. There is at most one surplus distinct prime, because there is at most one choice missing its required large prime.
- \(N=M-d-1\). There is no surplus distinct prime. There can be at most one exponent equal to two, and none larger: two doubled exponents cost at least \((7/4)^2>2\) in (15).

The same reasoning applies at each preceding cut after the first four prime choices. Hence a missing slot must occur **before** any surplus is spent.

This proves (2).

To obtain the stated conclusion about the middle thirds of all the climbs, observe that at such an interior index the remaining effective gain is at least \(20P^2/3-O(1)\). A second non-three denominator prime below \(P\) would contradict (5). The preceding effective gain also forces three to have entered the denominator, by the \(3\nmid b_i\) part of the crossing argument. Since the interval is cancellation-free, its choices there cannot contain three, \(P\), or any smaller prime.

All their prime factors therefore exceed \(P\), and (2) applies simultaneously to all of them.

## Where the proof stops

The obstruction has two failures that I cannot close.

* **Insufficient effective gain.** The original algorithm does not presently force a positive lower bound on \(W(T)/T^{3/2}\). Deep cancellations or frequent sufficiently large rises can evade that lower bound. Bounded surviving numerator words also lie in this escape case.
* **Prime-only evolution.** Even in the positive-liminf case, the nearly exact logarithmic slot budget is arithmetically consistent with one prime per choice. The argument excludes surplus factorization, not those prime choices themselves.

In particular, I have no contradiction arising from a rational integer denominator realizing the first surviving eight-letter word. The new inventory accounting does not settle that issue.

**The exact original termination conjecture therefore remains unresolved in my analysis.**
