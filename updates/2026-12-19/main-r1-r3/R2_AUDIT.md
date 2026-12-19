# Round 2 verification and the single-prime bound

The problem remains open. The formal theorems use the reduced step equations
\[
 a_i d_i=b_i+g_i a_{i+1},\qquad b_i d_i=g_i b_{i+1},
 \qquad g_i a_{i+1}<2a_i .
\]
Inputs and outputs are positive and reduced, choices and cancellations are odd, and adjacent numerators have opposite parity. Sections 1–2 assume the rise bound \(a_{i+1}\le a_i+3\). They put no lower bound on the jumps.

## 1. Aligning two forbidden multiples

**Finite theorem.** If a prime \(p>3\) divides every denominator from time zero through \(n\), then
\[
 a_n-a_0< K(p)=12(p+2)\operatorname{lcm}(1,\ldots,p-1).
\]
If \(p^k\mid b_0,\ k\ge1\), attaining this net gain requires \(p^{k+1}\mid g_j\) for some \(0\le j<n\). On an unbounded infinite trajectory with \(a_i\ge2\), at any cut \(n\) with \(p^k\mid b_n\),
\[
 p^{k+1}<a_n+K(p).
\]
For the last assertion apply the second one up to the first gain of \(K(p)\) from the chosen cut. Every input up to that crossing satisfies \(g_j<a_j<a_n+K(p)\).

The exact logarithm is \(\log 12+\psi(p-1)+\log(p+2)\). The [earlier proof](CROSSING.md#2-a-prime-cannot-persist-through-arbitrary-gain) used \(16\operatorname{lcm}(1,\ldots,6p+12)^3\) in Lean, and \(48\operatorname{lcm}(1,\ldots,6p+12)\) on paper. The improvement comes from choosing the crossing level to meet the next forbidden multiple exactly.

**Proof.** Put \(M=12\operatorname{lcm}(1,\ldots,p-1)\). Let \(s=1\) if \(p\equiv2\bmod3\), and \(s=2\) otherwise. Since \(p\nmid M\), among the \(p\) choices
\[
 x=M\big(\lfloor a_0/M\rfloor+2+j\big),\qquad 0\le j<p,
\]
there is one with \(p\mid x+s\). Then \(a_0+3p\le x\le a_0+K(p)\). Suppose the trajectory reaches \(x\), and stop at its first crossing. Let \(F=x+s-p\), and let \(i\) be the last index before the crossing with \(a_i<F\). Such an index exists. Neither \(F\) nor \(x+s\) can occur as a numerator by reducedness.

From step \(i\) through the crossing the inputs are below \(x\) and outputs exceed \(x-p\ge2x/3\). Hence cancellation is one. A descent followed by a rise would have heights \(y+u,y,y+v\) with \(0<u<t=x-y<p\) and \(v=1\) or \(3\). The first choice \(D\) then satisfies \(y\mid uD^2+v\). As \(t\mid x\), also \(t\mid y\). Consecutive numerators are coprime, so \((t,u)=1\) and \(tu\mid M/12\). Thus \(4tuv\mid x\), and
\[
 N=y/t\equiv -1\bmod 4uv,\qquad (uD)^2\equiv-uv\bmod N.
\]
This contradicts the Jacobi sign in [Crossing.lean](proofs/Crossing.lean), theorem `negative_symbol`. The last step rises, so all steps from \(i\) rise.

The crossing of \(F\) must be by three. For \(s=1\), \(F\) is even and \(F\equiv2\bmod3\), so the jump must be \(F-1\to F+2\). For \(s=2\), \(F\) is odd and \(F\equiv1\bmod3\), so it must be \(F-2\to F+1\). In each case the other possible endpoints share a factor 3. Both allowed landings are even, below \(x\) and congruent to \(s\bmod3\).

Successive rises at an even middle height are equal by the mod-4 step identity. Hence the next rise is also three, which forces \(3\mid b_{i+2}\) by the two-step computation in [Crossing.lean](proofs/Crossing.lean). This factor persists. A first subsequent jump by one must start at an odd height, so if another step follows it too must rise by one. This would meet a forbidden multiple of three. If the jump by one is last, it would land at \(x\), again a multiple of three. Thus every rise is by three. The first numerator at least \(x\) is therefore \(x+s\), impossible. This proves the finite bound. The [local valuation law](proofs/Source.lean) gives the stated cancellation requirement by induction. \(\square\)

The key formal statements are `Trace.short_gain`, `Trace.short_loss` and `log_shortGain` in [R2Gain.lean](proofs/R2Gain.lean), and `Orbit.power_limit` in [R2Upstream.lean](proofs/R2Upstream.lean).

## 2. The product bound on actual upstream denominators

Let \(U(x,n),V(x,n)\) be the absolute reduced numerator and positive denominator at index \(n\) of `Erdos282.greedyUnitFractionRem {n | Odd n} x`. Suppose \(x\in(0,1)\) is rational with odd denominator, the remainder is not eventually zero, the numerators are unbounded, and rises are at most three from a cut \(n\ge6\) onward. In addition to §1, [R2Upstream.lean](proofs/R2Upstream.lean), theorem `OddGreedy.Budget.upstream_bounds`, proves both of the following.

1. If \(64\le p<q\) are primes, \(U(x,n)<p,\ k\ge1\), and \(p^kq\mid V(x,n)\), then \(q>2p^k\).
2. Take any integer \(m\ge2\), any finite set \(S\) of primes \(p\ge14^m\), and any exponents \(e_p\le v_p(V(x,n))\). There are integers \(R,E\) and exponents \(0\le f_p\le e_p\) such that
   \[
    \prod_{p\in S}p^{e_p}=R E\prod_{p\in S}p^{f_p},
    \quad R^{2m-1}\le U(x,n)^m,\quad E\in\{1\}\cup S,
   \]
   and \(q>2p^{f_p}\) whenever \(p<q\) in \(S\) both have positive remaining exponent. The exponent \(m/(2m-1)\) tends to \(1/2\). There is no hypothesis on cancellation.

The proof in [R2Budget.lean](proofs/R2Budget.lean) formalizes the dynamic argument of [the prime-pair report](R2_RATCHET.md#2-removing-all-close-pairs-at-one-height). The fields of `Orbit` give reduced prefixes, a lower bound of two and unboundedness on every tail. `Orbit.hit` constructs the shifted CRT obstruction. `Orbit.loss` finds the first loss of a currently conflicting exponent, and `Orbit.reduce` accounts for the product \(C\) of all simultaneous decrements. It proves \(C^2\le g_t\) and \(C p^{e_p}\le g_t\) for a dropped prime \(p\). With \(A\) and \(A'\) the heights at the current and updated cuts, an ordinary loss has \(C^2 A'<14A\) and \(C\ge14^m\). Raising to \(m\) gives \(C^{2m-1}(A')^m\le A^m\). If the initial height is below the least price, the loss is a single prime and \(A'<14\).

The distinction between active and frozen exponents matters. `Live` requires only active exponents to divide the physical denominator. `Active.mono` ensures that a frozen exponent can never enter a later conflict. This permits several separate charging intervals even if an inactive prime was physically lost between them. The factors \(R,E\) and the residual product need not be pairwise coprime.

The small-height gap used in `Orbit.product` is proved in [R2Gap.lean](proofs/R2Gap.lean) from the same orbit assumptions. This file imports the existing CRT pair construction from [growth_core.lean](repo-latest/lean/growth_core.lean) and verifies the first inequality of the [earlier paper theorem (G8)](repo-latest/docs/R2_GROWTH.md#4-an-unconditional-restriction-from-the-numerator-after-the-loss) with explicit cutoff 64. In particular `Orbit.arrive` forces a factor 3 into the denominator in the last excursion above \(p^{k+1}/2\). A loss of the \(p\)-exponent below height \(2p^{k+1}\) would then force a numerator below four with a denominator divisible by three, excluded by `Orbit.no_small`. The resulting `Orbit.unconditional` has no gap hypothesis.

All four modules use `#print axioms`. They were compiled against the requested upstream project with the build lock. The only reported dependencies are drawn from `propext`, `Classical.choice`, and `Quot.sound`. No proof of the upstream termination theorem is used.

## 3. Independent checks and limits

* **Saturation and density.** The inequalities (1)–(8) of [R2_PURITY.md](R2_PURITY.md) check out. In (5) the indicator cost at a disappearing prime is two, paid by at least two copies in the cancellation. At \(Y\ge25\) the extra unit for a prime above the cutoff fits its log-base-five cost. This gives the stated restrictions on \(g_i\) near equality. For (7) the finite values 320 and 114 match [the verification log](verify_r2.log), as do the 447,894 boxes and 4,269,495 required inequalities. Beyond the counting horizon the persistence conclusion is divisibility, since valuations may increase.
* **Numerator bounds.** In [Rotation.lean](proofs/Rotation.lean) the rounding argument needs \(\lfloor\log_3 p\rfloor\ge2\) for primes outside the cutoff. The hypothesis \(Y\ge8\) suffices. The canonical counted set excludes both small factors and factors shared with the cancellation product. It is a subset of the steps with \(g_i=1\). A count for this set need not give an equality for the frequency of all cancellation-free steps. The Weyl limit applies along horizons realizing the assumed saturation of this canonical count.
* **Finite potential.** The independent closure loop in [r2_purity.py](experiments/r2_purity.py) uses the defining equation \(ag\,y\equiv b(b+gc)\) and the necessary odd-choice congruence \(b+gc\equiv a\bmod\gcd(2a,M)\). Its output-residue enumeration handles noninvertible \(ag\), and checks the preimages independently of the inverse used in construction. For a skipped arc with \(a+3-W\lfloor\log_3g\rfloor\ge v\), the constant potential \(a\) suffices. On a low-to-high transition \(g=1\) by the step gap. The program checks the high-to-low boundary and the growth inequality above it. This is a finite integer certificate with a paper application.
* **Moving prime cutoffs.** In [R2_RATCHET.md](R2_RATCHET.md) the largest-power estimate and the improved label constant have separate proofs. At the earlier cut only powers \(q^f\) with \(q^{f+1}\le H_i\) are discarded. Their bases are at most \(\sqrt{H_i}\), giving the factor \(1/8\) in the log-square term. All retained powers divide \(b_i\) even if some actual valuations have increased. Their simultaneous use with \(d_i\) follows by multiplication in \(b_i d_i=g_i b_{i+1}\). The cofactor estimate in §5 uses its stated sublinear cancellation range and the earlier limiting-list argument. The stricter gap of §6 is a paper proof. The local obstructions there use first crossings of \(w+2\) and \(w+4\) for distances four and five, respectively.
* **Pairs on the eight-cycle.** In [R2_GLOBAL.md](R2_GLOBAL.md), the first periodic state is computed in a space that includes the phase. A cycle containing a critical residue fixes the eventual period under lifting, while a cycle without one fixes the entry time. Uniqueness above \(U_{p,r}\) is needed in the first case. The restriction to mutually incomparable lags within a row is needed in the second. The reflected return polynomial has a double root at \(-A_{h+1}\), which is removed in the exact-period factorization. The lcm calculation counts powers separately. The radical equivalence in §8 assumes the displayed moving-polynomial inequality.
* **Scope.** These checks cover internal uses of the earlier results and the new derivations. The cited external theorems in the paper arguments are taken as stated. The stronger asymptotic smoothness estimates, analytic applications and the integer-survivor count are outside the formal scope of the four modules in §§1–2.

The composite-run argument in [§7 of the prime-pair report](R2_RATCHET.md#7-forced-runs-of-composite-choices-at-the-critical-exponent) uses two disjoint loss intervals. Their separation comes from \(B_2/B_1\to\infty\) and the rise cap. Choosing the interval without a large 3-part gives the uniform control needed for the leading-prime estimate throughout the shorter nested windows. Iterating the cofactor inequality backwards then gives the claimed run length. The additional primes introduced there are absent from their respective input denominators and persist through the terminal loss. Earlier occurrences followed by complete erasure are still possible.

For primes \(P<Q<P^{1+\delta}\), the scale \(2/(2+\delta)\) improves on \(2/3\) only for \(\delta<1\). Neither the simultaneous product estimate nor the sharpened gain forbids the scale \(Q=P^{2+o(1)}\). The eight-step restrictions also leave the integer intersection undecided.

The linear lower bounds on the prime runs at the end of that section also pass the check. The cutoff \(B_*\) must exceed each relevant \(B_q+3\) to allow for overshoot. On the terminal stretch above \(2H/3\), full cancellation-free persistence then excludes those fixed primes from all labels before \(T'\). In the stronger version \(P_i^2>C H^{2/3}\) protects the earlier leader through \(T\), and its size \(o(H)\) puts the forced entry of 3 within \(o(H)\) in height of \(2H/3\).

## 4. Checking the signed-prefix certificate and the scale argument

This check uses the setting of [the earlier sparse radical argument](RAT_CHANGES.md#4-a-larger-range-for-the-sparse-radical-estimate). Write \(\lambda=U/V=144449/100000\), \(m=2(1-1/\lambda)\), and assume \(2/\alpha-1>\lambda\). At a time with full dyadic mass \(2^j\) and full preceding lists, the largest power through that time has log mass \(w_j\), base log \(y\) and exponent \(e\). The tail inequality gives
\[
 y\ge(\lambda-1)(2^{j+1}-w_j)\ge(\lambda-1)2^j,\qquad
 w_j=ey\le2^j.
\]
Thus \(e\le2\) and \(w_j/2^j\ge 2e(\lambda-1)/(1+e(\lambda-1))\). This bound exceeds \(1/2\), locating the maximum at the time in question. For \(e=1\) it equals \(m\). For \(e=2\) it gives \(4(\lambda-1)/(2\lambda-1)\).

The next entry, if any, has base log at least \(w_j+(\lambda-1)(w_j+y)/2\), hence at least \(\lambda m 2^j\) in both cases. An extra entry in the interval from \(w_j\) to \(w_{j+1}\) cannot be repeated. Otherwise the following maximum has base log at least \((3\lambda+1)\lambda m2^j/2>2^{j+1}\). The extra cannot belong to time \(j+1\), since \((2+\lambda)m>2\). The ordering by price is also the ordering by log mass because every later base log exceeds the earlier mass.

**Certificate.** Translate a putative repeated maximum to time 1, so its base log is at most 1. Read the earlier powers in descending order and use positive labels \(k\) for time \(1-k\), negating the first label of a time only when its exponent is two. The gap exclusion explains why an old label must be strictly smaller than the greatest label yet seen, in absolute value. A new time uses the next integer with either sign.

Let \(y_j\) denote the displayed base logs, \(e_j\) the displayed exponents, \(y_{-1}=1\). The successive row is
\[
 [e_j(U+V)+U-V]y_j\le 2V y_{j-1}.
\]
Each label \(k\) has displayed mass at most \(2^{1-k}\). Its first base log is at least \(2^{1-k}2(U-V)/(V+e_j(U-V))\). The last row is
\[
 (U-V)\left(2-\sum_{j<n}e_j y_j\right)\le V y_{n-1}.
\]
These are necessary conditions. For an integer nonnegative combination \(\sum_j A_j y_j\le B\), rejection via \(\sum_j\min(A_j,0)>B\) follows from \(0\le y_j\le1\). This test needs no trust in floating-point infeasibility. An independent run at the stated ratio gave \(4,1,1,1,1,0\) surviving prefixes at lengths 26 through 31, respectively.

**Transferring a small repeated power to its own scale.** For an exact power \(p^e\) of \(d_i\) with \(e\ge2\) and \(p>H_i^K\), put \(M=e\log p\). Choose \(k\le i\) with \(D_k\le M<D_{k+1}\). For an argument by contradiction take \(K\to\infty\), so \(\log H_i=o(D_k)\). The linear small-prime bound makes the omitted mass away from 3 negligible even in the earlier lists. All bases above \(H_i\) are protected through the common horizon. If there is no positive limiting 3-part at any fixed preceding offset through \(\min(k+1,i)\), the preceding full-list argument applies there.

If \(i=k\), equality \(M=D_k\) makes the power the repeated maximum, impossible. Otherwise this power, considered as an additional entry from its actual time, cannot precede the maximum through \(k\) because \(M\ge D_k\). It cannot follow the maximum through \(k+1\) since its own base log is at most \(M/2\le(1+o(1))D_k\), whereas the next base would have to be at least \((2\lambda m-o(1))D_k\). If it is itself that maximum, the certificate already excludes it. Otherwise it is an excluded repeated entry in the intervening gap. This argument allows \(i-k\) to diverge.

It follows by diagonal selection that there are fixed \(K_0,C,\tau>0\) forcing assignment to a time \(j\) with \(|j-k|\le C\) and \(v_3(d_j)\log3\ge\tau D_j\). First fix these constants, then enlarge the threshold \(K\ge K_0\). From the sublinear cancellation bound on the whole small-prime part with cutoff \(Y=p\), \(e\) is uniformly bounded. Consequently every base assigned to \(j\) has \(\log p\) between two fixed positive multiples of \(D_j\). Choosing \(K\) larger than the ratio of these constants protects every such prime through the latest assignment to \(j\) in a finite horizon. They are distinct there and their logs are multiplicatively separated by the two-prime bound. This gives only \(O(1)\) assignments per \(j\), so the one-prime sparsity theorem supplies the \(O(1+\log^*N)\) exceptional count. Outside these exceptions, the excess from repeated powers away from 3 costs \(O(\log H_i)\) by the same linear small-prime estimate.

## 5. Counting labels with high exponents

At \(Y=a_0+3N+3\), all powers with base above \(Y\) from the first \(N\) labels coexist in \(b_N\). For primes \(p<q\) among them write \(e=v_p(b_N)\), \(\ell_p=\log p\). The bound \(q>2p^e\) from §2 gives
\[
             \log(\ell_q/\ell_p)\ge\log e.
\]
It also shows that base order and price order agree. This exact comparison matters when cancellations have no sublinear bound, since one need not have a linear bound on the number of simple large factors. Summing over successive primes telescopes to at most \(N\log2+O(1)\) by \(D_i\sim\kappa2^i\). One final prime is uncharged. For any integer \(k\ge2\) this bounds the number of labels with some exponent at least \(k\) above \(Y\) by \(N\log2/\log k+O(1)\).

For each small prime, remove the single label of largest valuation. The sum of remaining valuations is at most \(v_p(G_N)\) by the envelope and product identity. Thus the number of labels containing a \(k\)-th power of a prime through \(Y\) is at most
\[
 \pi(Y)+\frac1k\sum_{i<N}\lfloor\log_3 g_i\rfloor
 \le \left(\frac{1}{10k}+o(1)\right)N
\]
for eventual rises of at most three, including \(k=1\). This gives lower density at least \(1-\log 2/\log3-1/30\) for cubefree choices.

If \(g_i\le C a_i^\alpha,\ 2/3\le\alpha<1\), write \(\beta=2/\alpha-1\). The price comparison gives
\[
 \log(\ell_q/\ell_p)\ge\log((e+1)/\alpha-1)-O(1/\log Y).
\]
Here \(\beta>1\) ensures only \(O(N)\) entries and \(o(N)\) total error. By [the fresh exponent theorem](R2_RATCHET.md#4-fresh-primes-detecting-powers), for every \(i\ge C'\log N\) with \(C'\) large enough, the exponents above \(Y\) have gcd one. Thus each such label contributes at least \(\log\beta\) before errors and the possible final omission. A label with some \(e\ge k\ge2\) has another large prime available for this basic charge and contributes at least \(\log((k+1)/\alpha-1)\) in addition. Count that extra cost once per affected label. This yields the claimed improvement for large repeated factors. For primality, an extra large prime costs at least another \(\log\beta\), and the small-prime count with \(k=1\) accounts for at most \(N/10+o(N)\) more labels. The resulting lower bound is \(1.9-\log2/\log\beta\), informative where it is positive.

More explicitly, let \(f_k\) be the lower density of labels divisible by no \(k\)-th power of a prime, for \(k\ge2\). On every unbounded tail with rise cap three, without any cancellation restriction,
\[
 f_k\ge1-\frac{\log2}{\log k}-\frac1{10k},\qquad
 f_3\ge0.3357369130\ldots .
\]
For \(2/3\le\alpha<1\) with the growth bound above, the same argument yields
\[
 f_k\ge1-\frac{\log(2/\beta)}{\log((k+1)/\alpha-1)}-\frac1{10k}.
\]
In particular the [sparse radical result including the cubic endpoint](R2_ENDPOINT.md) yields an even better \(f_2\ge 19/20\) throughout its range. Indeed outside its \(o(N)\) exceptional labels, every prime repeated off 3 is at most \(H_i^{C_1}\). For primes in \((Y,Y^{C_1}]\), (2) of [the radical proof](R2_RADICAL.md#1-power-lists-at-a-common-height) applies to the entire horizon. The log bases are separated by a fixed ratio greater than one. This interval therefore contains only \(O_{C_1,\alpha}(1)\) recorded primes total, each in a single label. We may increase \(C_1\) first to cover \(H_i\le Y\). This proves the improved assertion using the original cutoff for the small-prime count.

For **every** fixed \(\alpha<1\) in the stated range there is a constant \(C_2\) such that
\[
 \liminf_{N\to\infty}
 \frac{\#\{i<N:\ d_i/\operatorname{rad}d_i\le(i+2)^{C_2}\}}{N}
 \ \ge\ 1-\frac{\log(2/\beta)}{\log(3/\alpha-1)} > 0 .
\]
Indeed the fraction on the right lower bounds the proportion of labels having no repeated prime above \(Y\). The entire small-prime part away from 3 costs \(O(\log Y)\) in log by [Theorem 2](R2_RATCHET.md#3-the-logarithmic-size-of-the-entire-small-prime-part). At most one label has a 3-part exceeding \(Y\). Discard also the first \(\lceil\sqrt N\rceil\) indices, after which \(\log Y\ll\log(i+2)\). This proves the claim, for example a lower density exceeding \(0.4187\) at \(\alpha=0.9\).

