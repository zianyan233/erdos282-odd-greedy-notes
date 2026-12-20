# Block contraction and the cost of new primes

I obtain sharp rates for two classes of heights, an obstruction to adaptive stopping times of growing length, and a restriction on every hypothetical orbit with nearly minimal denominator support. **Termination in general remains open.** All statements here use the fresh tail with reduced \(0<x_i=a_i/b_i<1/2\), \(b_i\) odd. The reduction from the upstream distinct-choice convention is discussed in the [earlier report](../geometry/REPORT.md). Write
\[
 x_{i+1}=x_i-1/d_i,\qquad s_i=d_i-1/x_i,\qquad
 a_{i+1}=a_i s_i/g_i,\qquad b_{i+1}=b_i d_i/g_i.
\]
Here \(d_i\) is the least odd integer at least \(1/x_i\), and \(g_i\) is the full cancellation. Positive steps have \(0<s_i<2\), \(b_{i+1}\mid\operatorname{lcm}(b_i,d_i)\) and \(1/x_{i+1}>1/x_i+1/(2x_i^2)\). Thus \(\log d_i\gg 2^i\) on any infinite orbit. The zero remainder can be assigned height zero.

[HeightR2.lean](../proofs/HeightR2.lean) proves the simultaneous preservation of denominators and the equivalence for adaptive stopping in §1, as well as the integer inequalities for truncated prime powers in §4. The optimization of the real intervals, the prime construction, the limiting assertions and the applications to trajectories are paper arguments. [The build log](lean.log) lists the axiom dependencies. There is no assertion of a Lean proof of the original conjecture here.

## 1. Exact minimax for arbitrary denominator weights

Consider all heights \(H(a/b)=a/W(b)=x Q(b)\), with \(Q(b)=b/W(b)>0\), allowing any denominator weight. For each \(k\ge1\), let \(C_k\) be the infimum over heights of the supremum of \(H(x_k)/H(x_0)\). Then

* \(C_1=2/5\).
* For \(k\ge2\), form a word of length \(k\) beginning with \(3,9\) and append \((d^2-2d+7)/2\) from the previous last entry \(d\). Thus the word begins \(3,9,35,581,\ldots\). With \(d\) now its last entry and \(S\) the sum of its unit fractions,
  \[
  \boxed{ C_k=\frac{1}{1+\tfrac12 d(d-2) S}. }
  \]
  In particular \(C_2=1/15\), \(C_3=6/1645\), \(C_4=15/1197773\). At length two the word \((5,9)\) also gives the supremum. At all lengths \(k\ge3\) the extremal word is unique.
* Allow a stopping time \(1\le j\le k\) depending arbitrarily on the initial state. The corresponding infimum of the worst value of \((H(x_j)/H(x_0))^{1/j}\) is \(C_k^{1/k}\). All of these optima hold with multiplicative weights, attained by \(W(b)=b\). They tend to zero per step as \(k\to\infty\).

**Simultaneous preservation.** A fixed word with positive final remainder is an open interval of possible start values, defined by intersecting all its translated greedy intervals. For such a start \(x\), let \(u_j\) be all its partial sums, including zero. Choose an odd \(N\) divisible by every \(\operatorname{den}(x-u_j)^2\). Then every \(x-1/N-u_j\) has denominator exactly \(N\). Indeed the numerator on denominator \(N\) is \(-1\) modulo each prime of \(N\). Taking large such \(N\) preserves the whole word and approximates all unweighted ratios simultaneously. Consequently no choice of \(Q\) improves the minimax over the unweighted remainders. This argument also works for arbitrary positive real denominator weights. Lean's `OddBlock.sharp` checks the rational-weight equivalence for any finite family of target factors and cumulative subtractions on an open interval. To deduce the adaptive formula, note that
\[
 x_{j+1}/x_j<2x_j<x_j/x_{j-1}
\]
when \(j\ge1\). Hence the geometric means of the first \(j\) unweighted ratios decrease in \(j\). A path terminating early already succeeds by stopping at zero.

**Optimizing the real intervals.** Record a prefix by its sum \(S\) and inverse remaining upper bound \(h\), so its start is \(S+y\) with \(0<y<1/h\). Initially \((S,h)=(0,2)\). Appending any odd \(d>h\) replaces the pair by
\[
 \left(S+1/d,\ \max\{hd/(d-h),\ d(d-2)/2\}\right).
\]
The maximum enforces every earlier bound. Call a branch full when \(d-2\ge h\), so it uses \(d(d-2)/2\). At any full branch the new \(h\) belongs to \(3/2+2\mathbb Z\). At such an \(h\), repeatedly taking the least full digit \(h+7/2\) iterates the map \(G\) below. Define
\[
 F(t)=t+t^2/2,\qquad G(t)=(t+3/2)(t+7/2)/2,\qquad
 A(S,h)=h/(1+Sh).
\]
After \(m\) further digits, the ratio of final remainder to original start is at most \(A(S,h)/F^{\circ m}(h)\). In fact the current ratio is at most \(1/(1+Sh)\), and each next multiplier is at most \(t/F(t)\) at lower bound \(t\) for the current reciprocal. The bounds \(t\) iterate by \(F\). On a full branch the supremum after the specified \(m\) least full digits is at least \(A(S,h)/G^{\circ m}(h)\), by approaching the final upper endpoint and bounding the original start by \(S+1/h\).

For \(a\ge6\) and \(b-a\ge4\), we have
\[
 F(b)/b>G(a)/a>1.
\]
The difference of the iterates stays at least four, and the ratio \(F^{\circ m}(b)/G^{\circ m}(a)\) is increasing from \(b/a\). This yields three comparisons.

1. Among full branches from a given prefix take the least full digit \(d\ge5\). Any larger digit \(e\) gives \(b=e(e-2)/2\) in place of \(a=d(d-2)/2\). The difference is at least ten. The corresponding ratio of the two new \(A\)'s is at most \((e-2)/(d-2)<b/a\), since the new \(A\) is \((d-2)/(1+S(d-2))\). Thus the larger branch is inferior for every remaining length.
2. At a full state with \(h\ge 27/2\), compare the partial digit \(h+3/2\) to the least full digit \(h+7/2\). The partial branch gives \(b=h(h+3/2)/(3/2)\), with \(b-G(h)=(h+3/2)(h-21/2)/6\ge 15/2\). Its new \(A=h/(1+Sh)\) is smaller than the full branch's. Hence every optimal continuation here uses the least full branch forever.
3. From the initial state only digits 3 and 5 remain, giving \(h=6,15/2\) respectively. One step alone favors 5. For two or more steps, the comparison of full branches leaves precisely the following four possibilities.

| First two digits | \(h\) | \(A\) | \(A/h\) |
|---|---:|---:|---:|
| 3, 7 | 42 | 2 | \(1/21\) |
| 3, 9 | \(63/2\) | \(21/10\) | \(1/15\) |
| 5, 9 | 45 | 3 | \(1/15\) |
| 5, 11 | \(99/2\) | \(45/14\) | \(5/77\) |

The second row has the smallest \(h\) by more than four, is full, and maximizes \(A/h\). It wins strictly with any positive number of further digits. Its remaining choices follow comparison 2. The endpoints can be approached by rationals of odd denominator. This proves the formula.

**Evaluation at a given multiplicative weight.** There is also an exact test on each word of total \(u\) and start upper endpoint \(U\). For \(p^D\parallel\operatorname{den}(u)\), put \(Q_j=Q(p^j)\) and
\[
 M_p(D)=\max\left(1,\frac{Q_D}{\min_{0\le j<D}Q_j},
        \frac{\max_{0\le j<D}Q_j}{Q_D}\right).
\]
The supremum of the block ratio is \((1-u/U)\prod_p M_p(D)\). At \(p\) the input denominator exponent \(j<D\) forces output exponent \(D\), an input \(j>D\) keeps \(j\), and \(j=D\) permits every output exponent from zero through \(D\). These choices are simultaneous. Use denominator \(B=\ell^m\prod p^{j_p}\) with an auxiliary odd prime \(\ell\) outside the product and the denominator of \(u\). When \(j_p=D\), prescribe a unit numerator differing from the local integer \(Bu\) by valuation \(D-e\) for output exponent \(0<e\le D\), or congruent to it modulo \(p^D\) for \(e=0\). For \(e=D\) two different unit classes exist because \(p\) is odd. The other numerator conditions are only coprimality with \(B\). CRT has bounded modulus independent of \(m\), so these starts approach \(U\) from inside. This uses the reduced denominator of the whole sum, even if individual labels have many common primes.

## 2. Bounding the cost of a new prime changes the optimum

Fix \(\lambda>1\), and consider
\[
 \Phi(a,b)=\frac{a}{W(b)}R(a,b),\qquad
 W(bp)\le\lambda W(b)
\]
for all sufficiently large primes \(p\nmid b\). Assume \(R(a,b)\) lies between two fixed positive multiples of \((\log b)^t\) for some fixed real \(t\). This includes bounded positive corrections with a uniform lower bound, allowing arbitrary dependence on the state.

**Theorem.** On every sufficiently small fresh tail, the sharp per-step factor is \(2/\lambda\), even if the allowed horizon grows with the state according to
\[
 1\le K(a,b)\le\log_2\log b-\Delta(b),\qquad \Delta(b)\longrightarrow+\infty .
\]
That is, no smaller factor \(c\) permits some choice \(1\le j\le K\) with \(\Phi_j\le c^j\Phi_0\) on every such state. This also rules out a strictly better fixed-block rate for any finite block length. The restriction holds on the entire region \(0<x<1/2\) as well. The matching upper bound on the tail uses
\[
 W_\lambda(n)=\prod_{p^e\parallel n}\min(p^e,\lambda),\quad R=1 .
\]
Indeed \(W_\lambda(b) W_\lambda(d)\le gW_\lambda(b')\) by §4 and \(W_\lambda(d)\ge\min(d,\lambda)\), so the ratio is strictly below \(2/\lambda\) when \(d\ge\lambda\). For \(1<\lambda\le5\) this upper bound also holds throughout \(0<x<1/2\), since \(s<1\) on the digit 3.

**Construction.** Take \(d_0=D\) a large prime. To get a word of arbitrary length \(m\), choose further primes through \(d_m\) in the intervals
\[
 d_i^2/2<d_{i+1}\le(d_i^2/2)(1+1/(25\log^2(d_i^2/2))).
\]
This uses [Dusart's 2010 prime interval estimate, p. 2](https://arxiv.org/pdf/1002.0442#page=2). The left endpoint is half-integral. The last prime is auxiliary. Let \(B\) be the first power of 3 at least \(2D d_m\), and choose a numerator coprime to 3 so that \(x_0\) on denominator \(B\) is just below \(\sum_{i=0}^m1/d_i\), within \(2/B\). The first \(m\) digits are the prescribed ones. Indeed \(x_m\in(0,1/d_m)\), and backward substitution uses
\[
 1/(d_{i+1}-2)<2/(d_i(d_i-2)).
\]
Thus every preceding step is greedy and positive. All the primes are fresh, so \(g_i=1\) and \(b_i=B\prod_{j<i}d_j\).

Uniformly in the length, every prefix of this word satisfies
\[
 \prod_{i<j}(s_i/2)\ge1-O((\log D)^{-2}).
\]
To see this, \(x_{i+1}\ge(1-\epsilon_i)/d_{i+1}\) with \(\epsilon_i=d_{i+1}/(D d_m)\). Hence
\[
 s_i=\frac{d_i^2x_{i+1}}{1+d_i x_{i+1}}
 \ge\frac{2(1-\epsilon_i)}{1+1/(25\log^2(d_i^2/2))+2/d_i}.
\]
The errors sum as claimed since \(\sum\epsilon_i\le 2/D\) and \(\log(d_i/2)\ge2^i\log(D/2)\).

Fix \(D\) large, then let \(m\) grow. For every \(i\le m\), \(\log b_i\asymp_D2^m\), so \(\log_2\log b_i=m+O_D(1)\). The correction ratio \(R_i/R_0\) is bounded below independently of \(m\). There is an integer \(v_m\to\infty\) with \(K(a_i,b_i)\le m-v_m\) throughout the word. Apply any purported adaptive guarantee successively until reaching an index \(j\ge v_m\), still within the word. The guarantee gives \(\Phi_j/\Phi_0\le c^j\), whereas the construction gives \(\Phi_j/\Phi_0\gg_D(2/\lambda)^j\). This contradicts \(c<2/\lambda\). Each word has its own rational start.

**Rigidity at equality.** If \(R=1\) and \(W\) is multiplicative, a guarantee at exactly \(2/\lambda\) under the same horizon bound forces
\[
 W(P)\ge\lambda(1-O((\log P)^{-2}))\quad\text{for every large odd prime power }P.
\]
Use the same construction with \(D=P\) and base 5 for \(B\) if \(3\mid P\). The first factor in the product is now \(W(P)\) and all subsequent ones cost at most \(\lambda\). Compare with the guarantee at the very first selected stop. This lower bound is uniform even if the stopping time is very long.

## 3. What happens to the normalized height at equality

Suppose the conditions of rigidity hold and also \(W(P)\le\lambda\) for all sufficiently large prime powers. On any infinite trajectory
\[
 J_n=(\lambda/2)^n a_n/W(b_n)
\]
tends to zero except in the following joint case, when it tends to a positive finite limit.

* Eventually all \(g_i=1\) and all \(d_i\) are prime powers.
* \(\sum_i (2-s_i)<\infty\).

Here is a proof allowing many simultaneous cancellations. Write \(G_n=\prod_{i<n}g_i\). At each prime choose a source with largest exponent \(M\) among \(b_0,d_0,\ldots,d_{n-1}\), breaking ties arbitrarily. The final exponent \(E=v_p(b_n)\) is at most \(M\) by the LCM bound. In the factorization of \(G_nW(b_n)\), each other occurrence pays its entire power. The selected source pays \(p^{M-E} W(p^E)\). For \(P=p^M\) large this is at least \(\lambda(1-O((\log P)^{-2}))\), by rigidity when \(E\ge M/2\) and by the uniform positive lower bound for \(W\) on prime powers when \(E<M/2\).

Choose \(1<z<\lambda\) with \(z\min(z,3)>\lambda\). All selected sources can be charged at least \(z\) up to a fixed overall factor, since only finitely many selected powers below any fixed threshold occur at one horizon. Every other occurrence pays at least 3. All sufficiently late digits contain some full prime power larger than any fixed threshold, since bounded prime powers have bounded product. Thus each such digit containing two distinct primes pays at least \(z\min(z,3)>\lambda\). A prime power digit pays at least \(\lambda(1-O(1/\log^2 d_i))\), or its entire value if unselected. The small relative errors are summable. Consequently \(G_n W(b_n)/\lambda^n\) stays bounded below, and diverges if there are infinitely many digits with two distinct prime factors. If only finitely many such digits occur, infinitely many nontrivial cancellations still force this divergence. Each cancellation on a prime power uses a prime already occurring in some earlier source, so arbitrarily many prime power occurrences must be unselected, up to the finite earlier support.

Finally \(J_n=a_0\lambda^n\prod_{i<n}(s_i/2)/(G_nW(b_n))\). This proves the zero-limit assertions. In the remaining case each late prime power is fresh and all the ratios \(W(d_i)/\lambda\) have summable deviations from one. Both products then converge positively.

## 4. A cofactor constraint with no restrictions on rises or cancellations

Use \(W_L\) from §2 for any integer \(L\ge2\). At a prime put \(B,D,G,E\) equal to the full powers in \(b,d,g,b'\), with absent powers valued at 1. Since \(BD=GE\) and \(E\le\max(B,D)\),
\[
 \min(B,L)\min(D,L)\le G\min(E,L).
\]
For \(E\le L\) use the product identity. Otherwise \(G\ge\min(B,D)\). Multiplication and telescoping give
\[
 W_L(b_0)\prod_{i<n}W_L(d_i)\le G_n W_L(b_n).
\]
Let \(h_i\) denote the cofactor after removing the largest full prime power of \(d_i\). If \(d_i\ge L^2\), then \(W_L(d_i)\ge L\min(h_i,L)\). In fact either that largest power reaches \(L\), or no clipping occurs. Lean verifies this inequality and its product form in `OddTrunc.cofactor_budget` on every prefix of a tail satisfying the displayed hypotheses.

There are at most \(O(1+\log\log(2L))\) initial exceptions to \(d_i\ge L^2\). After discarding these, using \(W_L(b_n)\le L^{\omega(b_n)}\) gives
\[
 \boxed{\sum_{i<n}\log\min(h_i,L)
 \le (\omega(b_n)-n)\log L + \log G_n
       + O(\log L(1+\log\log(2L))).}
\]
The implied constant can depend on the start. In particular, take any subsequence with \(\omega(b_n)\le n+o(n)\), and choose \(L_n\to\infty\) sufficiently slowly. Since \(G_n a_n=a_0\prod s_i\),
\[
 \frac{1}{n}\left(\sum_{i<n}\log\min(h_i,L_n)
    + \log a_n+\sum_{i<n}\log(2/s_i)\right)\le\log2+o(1).
\]
Thus along this subsequence the fraction of labels having \(h_i\ge T\) is at most \(\log_T2+o(1)\) for every fixed \(T>1\). In particular at least \(1-\log_3 2-o(1)\) of the labels are prime powers. Almost all labels whose prime factors all exceed \(n\) are prime powers, in the sense that only \(o(n)\) such labels fail. The conclusion gives termination if denominator support has this subsequence bound and the fraction of non-prime-power labels exceeds \(\log_3 2\) by a fixed positive amount along it. For example if eventually no label is a prime power, the fixed cutoff \(L=3\) forces \(\omega(b_n)\ge(2-\log_3 2)n-O(1)\).

These restrictions do not give a universal lower bound on positive heights. Even an infinite sequence of fresh prime choices remains compatible with the cost inequalities. The construction in §2 realizes arbitrary finite horizons and supplies no common rational starting value.

## Reproduction and audit

Run from the workspace root.

~~~sh
python3 height2/check.py
f="$PWD/proofs/HeightR2.lean"
(cd $FORMAL_CONJECTURES_DIR && flock /tmp/math-sprint-lean-build.lock lake env lean "$f")
~~~

[The script](check.py) uses exact fractions and a bounded search of the entire infinite alphabet at lengths 1 through 10. To discard all digits at least \(d\) it bounds the first multiplier by \(2/d\), the subsequent reciprocal by \(d(d-2)/2\), and future ratios by the iterates of \(F\). At lengths 2 and 3 a separate search intersects all translated intervals directly, pruning only when \(\prod(2/d_i)\) precludes a tie. This checks the overlap at the first three digits independently of the optimal-word recurrence. At each length a perturbed start realizes one common denominator throughout and more than 99 percent of the supremum. Additional checks use four explicit prime words verified by trial division and 750 local weight ratios. The truncated-weight calculation is tested at six cutoffs on every positive fresh start with numerator at least two and odd denominator at most 301. [The log](check.log) records these runs.
