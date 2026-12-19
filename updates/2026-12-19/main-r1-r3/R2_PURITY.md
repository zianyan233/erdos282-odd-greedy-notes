# How often an entire choice survives, and what the numerators must do

Take any positive fresh tail of a hypothetical counterexample, with reduced remainders \(a_i/b_i\), odd choices \(d_i\) and cancellations \(g_i\). As in [the source argument](SOURCE.md),
\[
 a_id_i=b_i+g_i a_{i+1},\qquad b_id_i=g_i b_{i+1},\qquad
 0<g_i a_{i+1}<2a_i,\qquad a_i\ge2.
\]
The \(b_i,d_i,g_i\) are odd, \(\gcd(a_i,g_i a_{i+1})=1\), and adjacent numerators have opposite parity.

Write \(G_N=\prod_{i<N}g_i\). Call an index \(i<N\) **pure at \((N,Y)\)** if every prime of \(d_i\) exceeds \(Y\) and avoids \(G_N\). Let \(P_{N,Y}\) count these indices. Every pure choice has \(g_i=1\). Its entire factorization occurs in \(b_N\) with exactly the same exponents, and none of its primes divides \(b_0\) or another choice through the horizon. In fact a prime common to \(b_i,d_i\) divides \(g_i\) by the step equations and reduction. This also explains why cancellation one alone is weaker than purity.

## 1. A count determined by adjacent numerators

For \(Y\ge8\), let
\[
 L_i=\lfloor\log_3 g_i\rfloor,\qquad
 m_i=\max\{m\in\mathbb Z_{\ge0}: 3^m a_{i+1}<2a_i\}.
\]
Then
\[
 N-P_{N,Y}\le\pi(Y)+\sum_{i<N} L_i
             \le\pi(Y)+\sum_{i<N} m_i.                         \tag{1}
\]
Here \(\pi(Y)\) counts primes. Let \(T\) be the union of the primes through \(Y\) and the primes dividing \(G_N\). Each prime \(p\in T\) dividing a label occurs in at most \(1+v_p(G_N)\) labels by the source theorem. If \(p\le Y\) pay for one occurrence with \(\pi(Y)\), and for the rest with \(v_p(G_N)\lfloor\log_3p\rfloor\). If \(p>Y\), then \(v_p(G_N)\ge1\) and \(\lfloor\log_3p\rfloor\ge2\), enough for all occurrences. Distribute the valuations over the steps. At any step the sum of the integer costs is at most \(L_i\) by prime factorization. The strict step inequality gives \(L_i\le m_i\).

Put
\[
 \rho=\log_3 2,\quad c_0=1-\rho,\quad h_i=\log_3 a_i,\quad
 E=P_{N,Y}+\pi(Y)-c_0N+h_0-h_N .
\]
Separately rounding every step allows us to track a positive discrepancy
\[
 0<\delta_i=h_i+\rho-h_{i+1}-m_i\le1,\qquad
 \sum_{i<N}\delta_i\le\sum_{i<N}(h_i+\rho-h_{i+1}-L_i)\le E .   \tag{2}
\]
This bounds purity using only the numerators once \(N,Y\) are fixed. For instance \(\delta_i\ge\log_3(2a_i/(2a_i-1))\ge1/(2a_i\log3)\). Any positive limiting average of inverse numerators therefore gives a strict improvement at \(Y=N\). Exponential growth of the endpoint contributes an additional \(h_N/N\).

For \(1<\lambda<2\) let \(J_\lambda\) count pure steps with \(a_{i+1}>\lambda a_i\). On the other pure steps the summand involving \(L_i\) in (2) is at least \(\log_3(2/\lambda)\). In particular
\[
 P_{N,Y}\log_3(3\lambda/2)+J_\lambda\log_3(2/\lambda)
       \ \ge\ c_0N+h_N-h_0-\pi(Y).                             \tag{3}
\]
If for every \(\lambda>1\) the rises of ratio greater than \(\lambda\) have zero density, then \(P_{N,N}/N\to1\) by taking \(\lambda\downarrow1\). This includes bounded additive rises if \(a_i\to\infty\). Merely being unbounded does not imply that limit for \(a_i\).

## 2. An unrestricted consequence for the numerator sequence

Let \(e(t)=\exp(2\pi\mathrm i t)\). For every positive integer \(k\),
\[
 |e(k\rho)-1|\left|\sum_{i<N}e(k h_i)\right|
      \le 2+2\pi k E.                                         \tag{4}
\]
Indeed \(h_{i+1}=h_i+\rho-m_i-\delta_i\), so
\(\left|e(k h_{i+1})-e(k\rho)e(k h_i)\right|\le2\pi k\delta_i\).
Sum and bound the two endpoint terms. This proves a quantitative increase above \(c_0\) at every scale where a fixed frequency has a substantial average.

Suppose \(N\to\infty\) along **any subsequence** on which \(P_{N,N}/N\to c_0\). There is no restriction on rises. Since \(\pi(N)=o(N)\), (2) implies \(E=o(N)\), \(h_N=o(N)\), and \(a_i\) tends to infinity in density along these prefixes. Because \(2^k\ne3^m\) for \(k>0\) and integral \(m\), (4) forces every nonconstant normalized exponential sum to tend to zero. Thus \(\log_3 a_i\bmod1\) is equidistributed along the prefixes. Indeed the averages agree in the limit with uniform integration on trigonometric polynomials, hence on continuous periodic functions by uniform approximation, then on intervals by upper and lower continuous approximations.

More precisely, for every fixed \(r\), the empirical distribution on the torus of the blocks
\[
 (h_i,\ldots,h_{i+r})\bmod1
\]
tends to that of \((u,u+\rho,\ldots,u+r\rho)\bmod1\) for uniform \(u\). By (2) the sum of all the errors in a fixed window tends to zero in density, since each \(\delta_i\) enters at most \(r\) such sums. Uniform continuity gives the claim. In particular for each fixed lag \(r>0\) there is a fixed neighborhood of ratio 1 in which \(a_{i+r}/a_i\) lies only \(o(N)\) times, since \(r\rho\) has positive distance from the integers. Also (3) forces \(J_\lambda=c_0 N+o(N)\) for every fixed \(1<\lambda<2\). Almost every pure step then comes arbitrarily close in ratio to doubling.

[Rotation.lean](proofs/Rotation.lean) proves (1), (2), (4), the nonresonance and the normalized exponential sum limit. Its theorem **upstream_rotation** takes exactly the failure of eventual zero in the pinned recursion and uses the tail starting at index 8. The interval, block and ratio consequences above are paper deductions.

## 3. The cost of primes other than 3 near equality

There is an additional restriction hidden by summing full valuations. Define
\[
 q_{p,i}=\mathbf1_{p\mid b_i}+\mathbf1_{p\mid d_i}-\mathbf1_{p\mid b_{i+1}} .
\]
It is zero unless \(p\mid g_i\). In that case both inputs contain \(p\), and \(q_{p,i}\) is one if \(p\) remains and two if it disappears. In the latter case \(p^2\mid g_i\). These assertions follow from the step equations and coprimality with the output numerator. Hence \(q_{p,i}\le v_p(g_i)\).

Sum the indicator identity over \(i<N,\ p\in T\). The final denominator costs at most \(\pi(Y)\) for \(p\le Y\), and at most one per distinct larger prime of \(G_N\). Thus
\[
 N-P_{N,Y}\le\pi(Y)+\sum_{i<N}\sum_{p\mid g_i}
                    (q_{p,i}+\mathbf1_{p>Y}).
\]
For \(Y\ge25,\ p\ge5\) the summand costs at most \(v_p(g_i)\log_5p\), since a larger prime costs at most \(2v_p(g_i)\). With \(v_i=v_3(g_i)\) this gives
\[
 \sum_{i<N}\left(
 \log_3\frac{2a_i}{g_i a_{i+1}}+v_i-q_{3,i}
 +(1-\log_5 3)\log_3\frac{g_i}{3^{v_i}}\right)\le E.             \tag{5}
\]
All three terms are nonnegative. On the subsequences in §2, all except \(o(N)\) steps have \(g_i\in\{1,3,9\}\), and \(g_i=9\) must erase 3 completely except \(o(N)\) times. Even the sum of \(\log g_i\) on the exceptional steps is \(o(N)\), since \(q_{3,i}\le2\) and \(v_i\le3(v_i-2)\) for \(v_i\ge3\). If \(z\) steps have \(g_i=9\), then summing the first term of (5) gives
\[
 \#\{g_i=3\}=\rho N-2z+o(N),\qquad
 \#\{g_i=1\}=c_0 N+z+o(N).
\]
For any fixed positive lag \(r\), the ratio \(a_{i+r}/a_i\) has distance tending to zero in density from the finite set \(\{2^r3^{-j}:0\le j\le2r\}\). This follows by summing the first term of (5) over the window. These are necessary conditions for equality. They leave open a uniform improvement on \(c_0\) without restrictions.


## 4. A half-density theorem in Lean

Write \(D_i=(a_{i+1}-a_i-3)_+\), \(D=\sum_{i<N}D_i\). Then
\[
 3N+a_N\le6(P_{N,Y}+\pi(Y))+a_0+D.                             \tag{6}
\]
In fact \(6m_i+a_{i+1}\le a_i+3+D_i\). This is immediate for \(m_i=0\). For \(m=m_i\ge1\) the strict inequality in §1 and \(a_{i+1}\ge2\) give \(a_i-a_{i+1}>3^m-2\). This difference is odd, so it is at least \(3^m\), which is at least \(6m-3\) by induction. Sum and apply (1). This is **Prefix.variation_count** in [Rotation.lean](proofs/Rotation.lean). In particular if \(D=o(N)\), at least \(1/2-o(1)\) of the labels are pure at \(Y=N\).

## 5. A 90 percent theorem by a finite residue computation

Here the computation is [r2_purity.py](experiments/r2_purity.py) with two independent implementations of the local transition test. The proof combining it with all heights follows. This section makes no hypothesis of unboundedness or of an upper bound on \(g_i\) beyond the step equations.

**Theorem.** For every prefix and \(Y\ge8\), putting \(K=\#\{i<N:D_i>0\}\),
\[
 \boxed{27N+a_N\le 30(P_{N,Y}+\pi(Y))+a_0+114+D+114K .}        \tag{7}
\]
Thus \(D=o(N)\) implies \(\liminf P_{N,N}/N\ge9/10\), in particular for eventual rises of at most three. Also \(\sum_{i<N} L_i\le N/10+O(1)\) for eventual rises of at most three, irrespective of the prime cutoff.

**Finite domain.** Write \(a,b,c,y,g\) for the input numerator and denominator, output numerator and denominator, and cancellation. Use \(B=320,\ W=30\). For \(2\le a,c\le B\), enumerate every candidate with \(c\le a+3,\ a+c\) odd, \(g\) odd positive, \(gc<2a,\ \gcd(a,cg)=1\). For each modulus
\[
 M\in(256,81,125,49,121,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83)
\]
with prime base \(p\), retain all pairs of residues \(b,y\bmod M\) satisfying
\[
 \begin{aligned}
 b+gc &\equiv a\pmod{\gcd(2a,M)}, & agy&\equiv b(b+gc)\pmod M,\\
 p\mid2a&\ \Rightarrow\ p\nmid b,&
 p\mid2c&\ \Rightarrow\ p\nmid y.
 \end{aligned}
\]
These are necessary by oddness, reduction and elimination of \(d\). All true transitions occur among them. The conditions may admit extra transitions.

A box \(R\) is a tuple of nonempty residue sets, one for each modulus. A denominator belongs to the box if it meets every test. Let \(\Phi(a,b)\) be the maximum value \(v\) on a listed box at \(a\) containing \(b\), including the full box at value \(a\). Take \(\Phi(a,b)=a\) for \(a>B\). For each box \(R\) of value \(v\) at \(c\) and every candidate incoming step, the certificate verifies
\[
                   W\lfloor\log_3g\rfloor+v\ \le\ \Phi(a,b)+3    \tag{8}
\]
whenever \(y\in R\) and the transition is legal. If the left side is at most \(a+3\), the full box suffices. Otherwise, compute each local preimage by the congruences above. An empty component excludes the transition. For nonempty preimages check that their product box is listed at \(a\) with the required value or higher. Taking a maximizing box at \(c,y\) proves (8) with \(v=\Phi(c,y)\).

To construct the list, start from the full boxes and propagate necessary values backwards, queueing a box whenever its value increases. Construction solves the congruence in \(y\) by dividing out \(\gcd(ag,M)\). The check starts from the resulting list, enumerates incoming edges afresh, tabulates every possible \(y\) by \(agy\bmod M\), then scans all \(b\bmod M\). It checks all required inequalities independently of the queue. It also confirms the full boxes and the maxima. The output was

| Boxes at numerators 2 through 320 | Inequalities beyond the full-box bound | Nonempty preimages among these | Maximum \(\Phi\) in the finite range | Maximum \(\Phi-a\) |
|---:|---:|---:|---:|---:|
| 447,894 | 4,269,495 | 466,546 | 320 | 114 |

**All remaining heights.** Assume still \(c\le a+3\).

* When \(c>B\) and \(L=\lfloor\log_3g\rfloor=0\), (8) follows from \(\Phi(c,y)=c\le a+3\). If \(L\ge1\), then \(a-c>(3^L-2)c/2\ge Lc/2\ge WL\), which also suffices.
* For \(a>B,\ c\le B\), use the maximum over all boxes at \(c\), independently of the input and output denominators. The script checks all candidates through \(a=3^6\). For \(a>3^6\), write \(t=\lfloor\log_3a\rfloor\). Since \(g<a\), we have \(L\le t\). Now \(Wt+320\le3^t+3\le a+3\), first directly for \(t=6\), then by induction since \(2\cdot3^t\ge W\).

A jump with \(c>a+3\) has \(g=1\), so the same inequality holds at additional cost \(D_i+114\) because \(0\le\Phi(a,b)-a\le114\) globally. Sum (8) over the path. The intermediate potentials cancel, giving
\[
 30\sum_{i<N} L_i+a_N\le 3N+a_0+114+D+114K .
\]
Combine with (1) to prove (7). The full log cost is not being rounded just once. The argument needs the separate rounding in (1).

**Persistence beyond the horizon.** For a tail with rises at most three one may even take \(Y=\lfloor N\sqrt{\log N}\rfloor\). The prime number theorem gives \(\pi(Y)=o(N)\). At least \(0.9N-o(N)\) complete labels from this prefix are pure, and their product still divides every \(b_j\) for
\[
 N\le j\le\left\lfloor (Y^2-a_0)/3\right\rfloor .
\]
Indeed the labels are pairwise coprime, and loss of a single exponent \(e\ge1\) at \(p>Y\) would require \(g_t\ge p^{e+1}>Y^2\), whereas \(g_t<a_t\le a_0+3t\) up to that horizon. This last conclusion is divisibility. The exponents might increase after \(N\).

High density of pure choices permits occasional arbitrarily large cancellations. It gives no contradiction at the first loss of a prime of size comparable to the cube root of the height.

