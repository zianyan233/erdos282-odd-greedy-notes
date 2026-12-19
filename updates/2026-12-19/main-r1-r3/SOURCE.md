# Prime sources, smoothness and independent checks

## Lean results

[Source.lean](proofs/Source.lean) and [SourceGrowth.lean](proofs/SourceGrowth.lean) use a finite positive reduced prefix through the cut \(n\). Its fields are positivity, coprimality of each state and
\[
 a_i d_i=b_i+g_i a_{i+1},\qquad b_i d_i=g_i b_{i+1},\qquad g_i a_{i+1}<2a_i .
\]
No rise condition or oddness is used in these two files. Write \(G_n=\prod_{i<n}g_i\). All counts allow the sets of primes to depend on the trajectory and horizon.

* `Prefix.balance`, `Prefix.budget` and `Prefix.envelope` give the product law, \(G_n a_n\le 2^n a_0\) and the prime valuation bound equivalent to the required least common multiple constraint.
* `Prefix.sole_of_large_power` proves that if \(v_p(d_i)>v_p(G_n)\), then \(v_p(b_n)=v_p(d_i)\), and even the sum of the valuations of **all other sources**, including \(b_0\), equals \(v_p(G_n)\). The strict inequality alone, paired only with the product and upper envelope, would be insufficient for equality of the two valuations. The proof additionally uses reducedness to propagate the high power from its input through every step.
* `Prefix.unique_source` derives a witness from \((d_i)_S>(G_n)_S\). The two exclusions are `Sole.initial` and `Sole.unique`. More generally `Prefix.moving_count` shows that every set \(I\subseteq[0,n)\) satisfying \((d_i)_{W_i}>(G_n)_{W_i}\) for its individual supports has
\[
 |I|\le\left|\operatorname{supp}(b_n)\cap\bigcup_{i\in I}W_i\right|.
\]
* Starting at \(d_0\ge5\), `Prefix.label_growth` gives \(d_{i+1}\ge4\cdot2^{2^i}\) for \(i+1<n\). For \(r\in\mathbb N\), a label satisfying \(d_i\le(d_i)_{W_i}^r\) exceeds the support budget whenever \(i\ge t+1\) and \((n+a_0)r\le 2^t\). This gives `Prefix.one_cut` and `Prefix.block_count`.
* In `Prefix.tower_blocks` take \(T_0=1,\ T_{j+1}=2^{T_j}\) and \(c=2r+a_0+4\). The block \([c+T_j+1,c+T_{j+1}+1)\), truncated at any positive cut, costs at most the cardinality of a set containing the supports on that block. These bounds can be summed with a different set for each block. Define \(\log^*_2 n=\min\{j:n\le T_j\}\).
* The theorem `OddGreedy.Source.smoothness` quantifies over \(\theta>0\), the initial numerator and all finite reduced prefixes with that numerator and first label at least five. It gives, for any \(W_i\subseteq S\), the simultaneous estimate
\[
 \#\{i<n:\log(d_i)_{W_i}\ge\theta\log d_i\}
 \le C_{\theta,a_0}+\min\left\{|S|\log^*_2 n,\,
 \lfloor\log_2(n+a_0)\rfloor+|S\cap\operatorname{supp}(b_n)|\right\}.
\]
One may take \(C_{\theta,a_0}=2\lceil1/\theta\rceil+a_0+6\). This proves the checkpoint count uniformly in the prime sets. For \(S\) the primes at most \(Y\), the second term gives \(\pi(Y)+O_{\theta,a_0}(1+\log n)\) even when \(Y\) depends on the horizon.

## Audit of the paper arguments

These checks are separate from the Lean declarations above. They use the branch data and prior graph arguments in the supplied repository.

### [Residue trees](INTERSECTION.md)

I independently computed the first and second derivative data by carrying the triple \((x,d,e)\) through each quadratic with new numerator \(c\) and denominator \(a\). The updated triple is
\[
 a^{-1}\big(x(x+c),(2x+c)d,(2x+c)e+2d^2\big).
\]
At the last division by \(p\) I replaced \(a\) by \(a/p\) to differentiate the cleared map. In particular this divisor is 2 for the \(D\) block at 13. All regular roots and \(\kappa\) residues in §§1–3 agreed. The critical residues 9 at 13 and 5 at 29 for \(D\) map to 7 and 14 respectively on every lift. The phase-6 critical residue 10 at 11 for \(A\) maps to 7. Each fails the next block. Enumeration after two unselected periods gave fixed points 0 and 2 with derivatives 1 and 8 for \(C\) at 13, and fixed points 0 and 7 with derivatives 1 and 18 for \(A\) at 29.

I checked the following possible obstructions to the argument.

* The reduction of an inserted isometry must be affine as a polynomial. This is the definition used. Then the derivative of its normalized series has first divided differences divisible by \(p\), and substitution of a contracting branch gains a second power. Relative derivative differences on reflected branches therefore add at the preceding position. At 11 the two distinct curvature residues in phase 6 are 9 and 4. Their possible pair sums do not vanish modulo 11. At 2 the argument needs the two additional bits of precision in (10), since the reflected signs agree modulo 2. The factor \(2+c\) is odd, and the divided difference of \(u\) is divisible by 4. This yields the precision claimed.
* Conditioning the first letter and every letter just after an insertion leaves at most a fixed loss in prefix probabilities. A common suffix of length \(l\) in §1 leaves collision mass bounded by \(2^{-\max(0,m-l-2)}\) over the middle word. This uses one congruence class of its first digits, with no assumption of independent Fourier coefficients. The digit moment uses independence of the sampled words, conditional on the lower digits of every word. The carry is then determined. The same proof applies to multi-bit blocks when both children have unit difference.
* At the dyadic place, the initial substitution \(x=13+16z\) gives \((f_0(x)-1)/2=19+37z+16z^2\). The four successive root pairs are \((3,4),(3,4),(0,3),(0,3)\). There are \(4N-1\) two-branch decisions after the initial substitution and \(10N-2\) bits. The final partial block still has distinct children if at least one bit remains.
* Pulling back an exceptional quadratic on a shell of depth \(j\) changes the resolution from \(n\) to \(n-j+e\), while the central ball can be kept whole. The resulting depth loss is at most a fixed affine contraction per exceptional step. The number of such steps is bounded using the nondecreasing ranks with strict increase on every discarded edge in the supplied graph. One must split at **every** discarded edge in each pass. A ceiling applying only to the inputs may drop the final unbounded transition. The graph calculation remains an external finite certificate.
* The analytic exponents independently evaluate to \(\gamma_{13}\simeq0.26960333537\), \(\gamma_{29}\simeq0.20574201808\), and \(\eta\simeq0.06065656426\). The discrepancy estimate cannot alone exclude any fixed integer. Its normalized error is much larger than the mass contributed by one integer.

### [Prime bases](RAT_CHANGES.md)

The two-step square identity and nonzero discriminant check use only the reduced equations. I checked the height and degree hypotheses against [Beukers, Theorem 5.2.3 and Corollary 5.2.4](https://webspace.science.uu.nl/~beuke106/diophantine/LinearForms.pdf#page=2). The field generated by the logarithm arguments has degree at most two. Including the branch correction from the logarithm of \(-1\) costs one factor and a coefficient \(O(m B)\). The degree dependence is thereby bounded, and the dependence on the number of factors is as in the paper estimate. The generator construction uses a bounded-index lattice pigeonhole argument separately for each prime ideal. Balancing by a unit in the real case is essential for the final height bound. This remains an application of a classical theorem outside the Lean development.

In §2 the earlier powers are included only through the last \(D_j\le(1-1/i)M\). The margin \(M/i\) absorbs fixed constants along subsequences where \(M/T_i\) is bounded below. There is at most one oversized power at 3 in the entire finite prefix. Thus the extra mass lost at the cutoff is at most its last label mass, with smaller powers contributing a polynomial error. The stronger sparse-exception statement uses small total mass at 3 on fixed backward offsets and does not require the height theorem.

In §3 the ordering by \(W\) is compatible with increasing \(M\) by the pair inequalities, and each smaller base log is bounded by the next divided by \(\lambda\). For a vanishing central list, the lower bound from §2 places a central entry within the preceding logarithmic window. Both bracketing entries there must be simple. The lower bound \(\lambda^2>2\) on the ratio across an insertion contradicts their asymptotic ratio 2. In the nonvanishing case a later split cannot occur at time two, and when a later split does occur the final gap is closed precisely by \(4\lambda^2-\lambda-8>0\). The argument permits an isolated missing fraction at 3 for \(\beta<2\).

In §4 the two strict numerical inequalities excluding a repeated nonmaximum and an extra mass from the next time hold even at \(\lambda=29/20\). The second has only \((\lambda+5)(18/29)/2-2=1/580\) of slack. I checked the linear rows against the decreasing order of the masses. In the proposed prefix the previous base log, beginning at 1, must be at least \((49x_j+9y_j)/40\). The certificate tests an integer linear combination of the original rows. The optimization output alone does not decide feasibility.

For the square test in §5, the tail of the series is bounded by
\[
 2^e(2R)^{e+1}/\big(x(1-2R/x)\big)\le(4R)^{e+1}/x.
\]
Under (11) this is strictly below \(4^{-e}\), so exact equality with the truncated square root is necessary for a square value. The remaining polynomial is nonzero by squarefreeness. Dividing out the lowest power of the variable before taking a constant term handles a possible zero root. In the dyadic count, the indicator of a second or later use of a prime costs one unit of its cancellation valuation. For primes above \(\sqrt N\), this gives the claimed total of \(O(N/\log N)\) repeats.

For §6 I compared the height estimate with [Bérczes, Evertse and Győry, Theorem 2.2, (2.6)](https://arxiv.org/pdf/1301.7168#page=4). Over the rational numbers with just the infinite place in the set, the two exponents in (15) are correct. The fourth-degree case incurs the factor \(50\cdot4^4=12800\). The cleared polynomial identities are \(V_2(b_{i-2})=c_1^2 h_i\) and \(U_2(b_{i-2})=c_1^2 K_i\). In the short pair argument from (G8), the initial numerator only needs to be below the selected obstruction and below \(p^2/2\). This allows the comparison with primes near the height.

A quantitative refinement of (16) is \(O(\sqrt{i\log i})\). For primes not dividing the current cancellation, split the range above \(L_0=\sqrt{i\log i}\) into bands \([L,2L)\), ending at \(Y=C(i+1)\). In one band exclude \(2<q-p<cL^2/i\) for a sufficiently small constant \(c=c(C)>0\). A short obstruction below the current numerator would give positive \(k,l=O_C(i/L)\) with \(|kp-lq|\le2\), forcing \(k=l\) by \(|k-l|p\le2+l(q-p)<L\). Then \(q-p>2\) is impossible. Also \(a_{i+1}=o(L^2)\) uniformly and \(pq<2p^2\), so the same first-loss contradiction applies. Intervals of length at most \(cL^2/(2i)\) thus contain at most two such odd primes. This costs \(O_C(i/L+1)\) primes per band. Summing the log costs gives \(O_C(i\log i/L_0)\), and the Chebyshev estimate below \(L_0\) plus the cancellation cost \(O(\log i)\) complete the bound.

## Additional Lean results

[SourceFourier.lean](proofs/SourceFourier.lean) proves the permutation form of the digit Hölder estimate by the arithmetic and geometric mean inequality. It proves the multiplicity identity, grouping of complex phases after taking norms, and the Jensen and Cauchy–Schwarz transfer from the slope collision count and the conditional digit moments. In particular `OddGreedy.Fourier.balanced` gives
\[
 |\mathrm{average}|^{2r}\le4(m+1)(M/2)^m
\]
for balanced binary words under the two finite bounds in §1.2 of the intersection paper. The collision hypothesis matches `OddGreedy.Intersection.collision13` in [Intersection.lean](proofs/Intersection.lean). The analytic construction from the actual residue tree remains a paper argument.

[SourceSquares.lean](proofs/SourceSquares.lean) proves an unconditional three-class version of [the window theorem](RAT_CHANGES.md#5-independent-square-classes-in-every-late-window-with-no-rise-hypothesis). The declaration `OddGreedy.Source.Prefix.odd_late_triple` verifies all seven nonsquare conditions for \(K_{i+1},h_{i+1},h_{i+2}\) on every reduced positive odd prefix with \(d_0\ge5\), \(i+2<n\) and
\[
 i\ge 10+\left\lfloor\log_2\left(1+\lfloor\log_2 a_0\rfloor\right)\right\rfloor.
\]
Here the definitions `K` and `H` use the input step \(i\) as the zero-based argument. The result includes an explicit onset uniform in all other data. The longer, growing windows use the paper proof.

For the direct proof put \(x=b_i,\ r=g_i a_{i+1},\ A=a_i g_i,\ c=A r_{i+1}\) where \(r_j=g_j a_{j+1}\). Then \(K=K_{i+1}=x(x+r)\), \(H=h_{i+1}=K+c\), and \(A^2 K_{i+2}=K H\). The offsets from the squares \((2x+r)^2\) and \((2K+c)^2\) rule out squares among \(4K,4H,4KH\). In particular \(r^2\ne4c\) because \(a_i>1\) is coprime to \(r\) and divides \(c\). The next step supplies two more tests after cancelling \(A^2\).

For the two mixed products set \(t=2x+r\), \(D=A^2(h_{i+2}-K_{i+2})\), and take either \((X,s,C)=(K,r^2,c)\) or \((H,r^2-4c,-c)\). Then \(t^2=4X+s\) and \(A^2 X h_{i+2}=X(X^2+CX+D)\). With \(E=4C-s\),
\[
 256 X(X^2+CX+D)-((8X+E)t)^2
 =(256D-16Es-4E^2)X-E^2s.
\]
The residual has nonzero constant term smaller than \(X\) in magnitude, so it cannot vanish. It is smaller in magnitude than the adjacent square gap. The proof checks both comparisons using \(R=r^2+4c\) and \(R^3+20R^2+256D+1<x\). The explicit onset above makes the inequalities hold by the growth of the labels and the numerator budget.

## Normalized quartics and an unrestricted deficit bound

The following paper result combines [§6 of the prime-base argument](RAT_CHANGES.md#6-a-lower-bound-on-the-squarefree-kernel-at-subexponential-heights) with the source budget. It applies to **every** infinite fresh greedy tail. There is no bound on rises, cancellations or numerator growth. Write \(\operatorname{sf}(u)=\prod_{v_p(u)\ \mathrm{odd}}p\), \(x_+=\max(x,0)\), and
\[
 c=\frac{\log 2}{12800},\qquad
 F_{i,N}=\prod_{\substack{v_p(d_i)\ \mathrm{odd}\\p\nmid G_{N+1}}}p
 \qquad (2\le i\le N).
\]
Every prime in \(F_{i,N}\) is absent from \(b_0\) and all the other labels through \(N\). It occurs to the same odd exponent in \(b_{N+1}\) as in \(d_i\).

**Theorem.** For \(i\ge2\), each \(u\in\{d_i,b_i,h_i,K_i\}\) satisfies
\[
 \log\operatorname{sf}(u)\ge c i-2\log a_{i-2}-O(1). \tag{S1}
\]
Here \(q_j=a_jg_j\), \(h_i=q_{i-1}a_i d_i\), \(K_i=q_{i-1}b_i\). At every cut \(N\ge2\),
\[
 \sum_{i=2}^N\big(c i-2\log a_i-\log F_{i,N}\big)_+=O(N), \tag{S2}
\]
\[
 \log\operatorname{sf}(b_{N+1})
 \ \ge\ \sum_{i=2}^N (c i-2\log a_i)_+-O(N). \tag{S3}
\]
Constants may depend on the starting tail. In particular \(\log a_i=o(i)\) implies \(\log\operatorname{sf}(b_{N+1})\ge(c/2-o(1))N^2\).

For fixed \(A\ge1\) and \(\epsilon>0\), all but \(O_{A,\epsilon}(1+\log N)\) indices \(2\le i\le N\) satisfy
\[
 \log F_{i,\lceil A i\rceil}
 \ \ge\ (c-\epsilon)i-2\log a_i. \tag{S4}
\]
Thus any index with \(\log a_i\le(c/2-\delta)i\) outside this exceptional set contributes at least \(\exp((2\delta-\epsilon)i)\) in distinct primes of odd exponent, new at that index and surviving through step \(\lceil Ai\rceil\). The bound in (S4) may be vacuous at large numerator values.

**Proof.** Use \(r_j=g_j a_{j+1}<2a_j\). Set \(n=i-2\), \(a=a_n\), \(g=g_n\), \(r=r_n\), so \(b_n=a d_n-r\). In the cleared polynomials from [§5](RAT_CHANGES.md#5-independent-square-classes-in-every-late-window-with-no-rise-hypothesis), substitute \(X=a Z-r\), then divide by \(a^2\). With \(W(Z)=Z(aZ-r)\) the resulting quartics are
\[
 \begin{aligned}
 f_U(Z)&=U_2(aZ-r)/a^2=W(Z)\big(W(Z)+g r_{i-1}\big),\\
 f_V(Z)&=V_2(aZ-r)/a^2=f_U(Z)+g^2 q_{i-1}r_i.
 \end{aligned}
\]
In particular both are integral. The original polynomials divide the squarefree \(U_3\). Indeed \(T_j(X)=X(X+r_j)/q_j\) has critical value \(-r_j^2/(4q_j)\) of negative valuation at a prime dividing \(a_j>1\), by \((r_j,a_j)=1\). Subsequent maps preserve negativity there, so no critical point of the composition maps to zero. The affine change preserves simplicity. The normalization gives
\[
 g r_{i-1}<2r<4a,\qquad
 g^2q_{i-1}r_i<2g^2a_{i-1}r_{i-1}<4r^2<16a^2.
\]
Thus both largest absolute coefficients are at most \(16a^2\). At \(Z=d_n\) their values are \(g^2 K_i\) and \(g^2 h_i\) respectively.

Apply [Bérczes, Evertse and Győry, Theorem 2.2, formula (2.6)](https://arxiv.org/pdf/1301.7168#page=4) over \(\mathbb Q\), with only the infinite place, degree four and right side \(B y^2\), where \(B=\operatorname{sf}(f(d_n))\). For either quartic,
\[
 \log\log d_n\le 212\cdot4^4\log 16+
 12800\max\{\log B,\log\|f\|_\infty\}.
\]
Use \(\log\log d_n=i\log2+O(1)\) from the fresh growth law. For \(u=h_i,K_i\) the corresponding \(B\) equals \(\operatorname{sf}(u)\). For \(u=d_i,b_i\) it is at most \(8a^2\operatorname{sf}(u)\), since
\[
 q_{i-1}\le q_{i-1}a_i=a_{i-1}r_{i-1}<2a_{i-1}^2<8a^2 .
\]
Both arguments of the maximum are therefore at most \(2\log a+\log\operatorname{sf}(u)+\log 16\). This proves (S1).

For each prime \(p\), the number of positive source valuations among \(b_0,d_0,\ldots,d_N\) is at most \(1+v_p(G_{N+1})\). This follows by subtracting their largest valuation from their sum and using the envelope. When \(p\nmid G_{N+1}\) it proves the claimed uniqueness and persistence. When \(p\mid G_{N+1}\), the same count is at most \(2v_p(G_{N+1})\). Hence
\[
 \sum_{i=2}^N \log\frac{\operatorname{sf}(d_i)}{F_{i,N}}
 \le 2\log G_{N+1}\le 2(N+1)\log2+2\log a_0.
\]
Set \(s_j=\log a_j\). Summing \((s_j-s_{j+1})_+\) over \(0\le j<N\) costs at most \(s_0+N\log2\) by telescoping and \(s_{j+1}-s_j<\log2\). Thus \(\sum_{i=2}^N (s_{i-2}-s_i)_+\le 2(s_0+N\log2)\). Together with (S1) these two estimates give (S2).

The \(F_{i,N}\) are pairwise coprime divisors of \(\operatorname{sf}(b_{N+1})\). Summing their logs and using (S2) proves (S3). Finally on \(m<i\le2m\) take the common cut \(N'=\lceil 2Am\rceil\). A failure of (S4) costs more than \(\epsilon m\) in (S2) at \(N'\), because extending the cut only removes factors. Thus each dyadic block has \(O_{A,\epsilon}(1)\) failures, proving (S4). This uses the growing horizon \(\lceil Ai\rceil\) in (S4). The uniform cut in (S2) is a different statement. \(\square\)

## Audit of the periodic least-prime argument

I checked [§4 of the intersection paper](INTERSECTION.md#4-every-incoming-prime-on-a-periodic-word) against [Juul, Theorem 2.1](https://arxiv.org/pdf/1706.07458#page=5). In the notation there take the iterate parameter one, degree \(2^k\), field size \(p\), and constant field \(\mathbb F_p\). The theorem controls the discrepancy after dividing the image size by the fixed-point proportion. Multiplying back and bounding this proportion by one gives (12), with passage to the affine image harmless.

The rational critical images have strictly separated valuations at a prime of the earlier numerator. The cross-difference bound preserves distinctness after reduction in the indicated range. At the first critical image the later composition has simple preimages. The lift of the distinguished one is displaced to first order, yielding a single swap after adjoining \(\sqrt{s}\). Conjugation and surjective restriction give the full geometric tree group, hence the same arithmetic group and the stated constant field. Its order is a power of two, ensuring tameness at odd \(p\). Finally the first zero at \(i+1\) excludes repeats among earlier residues at the same phase, even on a finite prefix ending there. Periodicity puts all except \(O(k+1)\) of those residues in one image. These checks support the asymptotic lower bound on incoming primes and do not address the existence of a legal diagonal integer.
