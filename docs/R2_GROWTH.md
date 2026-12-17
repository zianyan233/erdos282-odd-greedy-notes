# Round 2 · Repeated use of the first-loss interval

Theorems A, B and C and their equation numbers below refer to [the Round 1 report](THEORY_REPORT.md). The upper rise bound can always be imposed after discarding finitely many initial steps. Every limit over high numerators is taken on indices with arbitrarily large \(a_i\), even if the entire sequence does not tend to infinity. The arguments in this supplement use elementary arithmetic. No analytic estimate from the supplied preprints is assumed.

## 1. A stronger constant for rises at most three

**Theorem.** On an infinite reduced fresh trajectory with unbounded numerators and \(a_{i+1}\le a_i+3\),
\[
 \limsup_{a_i\to\infty}\frac{g_i}{a_i^{2/3}}\ge (9/2)^{2/3},
 \qquad
 \liminf_{a_i\to\infty}\frac{a_{i+1}}{a_i^{1/3}}\le 2(2/9)^{2/3}.
\]
In particular the lower bound \(a_{i+1}\ge a_i^{1/3}\) at all sufficiently high numerators implies boundedness. The latter assertion follows because \(2(2/9)^{2/3}<1\).

Suppose instead \(g_i\le C a_i^{2/3}\) for all sufficiently high numerators, where \(1<C<(9/2)^{2/3}\). Set
\[
 D=C^{3/2},\qquad 2/9<\eta<1/D,\qquad \rho=2/(9\eta)<1.
\]
Select an integer \(m\ge1\) with \(\rho^m<1/D\). The new observation is that every failure to propagate primality produces another first-loss problem with a strictly smaller normalized upper bound. Only \(m\) repetitions are needed. Each repetition costs at most one member of a finite collection, accounting for arbitrary powers of three.

### Two inputs from Round 1

For each horizon \(n\) and large \(Y>\max_{0\le i\le n}a_i+5\), all but \(O(\pi(Y)+\log Y)=o(Y)\) choices \(d_i\), \(0\le i<n\), have the form \(p_i u_i\) in (6). Here \(p_i>Y\) is prime and every exact power in \(u_i\) is \(\le Y\). The constants are independent of \(n\). This is §3.1 at \(m=2\) in the notation of that section. Increasing \(C\) for low numerators in this counting estimate alone is harmless.

For primes \(3<P<Q\) in \(b_n\) with \(a_n<P\), §4 gives a first-crossing obstruction at \(h\in[P,PQ]\). The first step \(t\ge n\) lowering either starting exponent occurs before the first numerator \(\ge h\). In particular all numerators from \(n\) through \(t\) are below \(h\). For large \(P\) the first loss must be at \(P\), since \(Q^2>C(PQ)^{2/3}\). The loss has \(P\mid d_t\) and \(P^2\le g_t\), hence \(a_t\ge P^3/D\). The estimate on \(g_t\) applies since \(a_t>g_t\).

### The finite collections

Work along a parameter tending to infinity, e.g. the initial horizon \(n\). For a fixed \(0<c\le1\), consider finitely many pairs indexed by \(l=1,\ldots,M\), written \((P_l,Q_l)\), with a common horizon \(N\). Require
\[
 \begin{gathered}
 P_l,Q_l\text{ primes dividing } b_N,\qquad
 3<P_l<Q_l\le cP_l^2,\qquad H_l=P_l^3,\\
 P_1\to\infty,\qquad H_{l+1}/H_l\to\infty,\qquad
 \max_{i\le N}a_i=o(P_1),\qquad \log H_M=O(2^N).
 \end{gathered}
 \tag{G1}
\]
The height condition implies \(a_N<P_l\) for each pair. Applying the two-prime obstruction yields first loss steps \(t_l\) with
\[
 \max_{0\le j\le t_l}a_j<cH_l,\quad
 a_{t_l}\ge H_l/D,\quad P_l\mid d_{t_l}.
 \tag{G2}
\]
In particular no such collection exists with \(c\le1/D\) for sufficiently large parameter.

To initialize (G1), use \(N=n\), \(c=1\), \(M=m+1\) and \(Y=a_0+3n+6\). There are \(\gg n\) rises at indices \(i\ge\sqrt n\), with \(i,i+1<n\) regular and \(d_i\) prime. Indeed if there are \(R\) rises then \(4R\ge n-a_0\) and total downward variation is at most \(3R+a_0\). A rise has \(g_i=1\), so every small prime of its choice newly enters the denominator. Charge each such prime to its first subsequent complete erasure through the horizon, or its survival at \(n\). Erasing \(r\) primes in one step costs \(g\ge9^r\), hence a downward variation greater than or equal to \(7r\), by \(ga'<2a\) and \(a'\ge2\). Distinct arrivals of the same prime have distinct charges. Thus at most \((3R+a_0)/7+\pi(Y)\) rises have any small prime in their choice. Irregular indices and their immediate predecessors cost \(o(n)\) more. At \(M\) such rises take \(P=d_i\) and \(Q\) the prime above \(Y\) in \(d_{i+1}\). Then \(P<Q<P^2\) by the choice recurrence, \(s_i>1\), and \(Y\log Y=o(\log P)\). The primes persist to \(n\). Successive \(P\)'s have ratios tending to infinity since \(d_{i+1}>d_i^2/2-d_i\) and the choices eventually increase. This gives (G1).

### Producing the next collection

Suppose (G1) holds with \(M\ge2\) and \(c>1/D\). For each pair let \([s_l,t_l]\) be the last contiguous segment ending at \(t_l\) on which \(a_i>\eta H_l\). Thus \(a_{s_l}\le\eta H_l+3\), and \(t_l-s_l\gg H_l\). The segments are in increasing order and disjoint. In fact \(s_1-N\gg H_1\), and \(s_{l+1}-t_l\gg H_{l+1}\) by (G2) and the rise bound. To justify the order first observe \(t_{l+1}>t_l\), since otherwise (G2) for \(l\) would fail. The low value at \(t_l\) then separates the segments.

Through \(d_{t_M}\) at most one choice contains a power of three greater than \(4H_M\). Indeed the numerators are bounded by \(H_M+3\) through \(t_M+1\), so the one-occurrence argument in §3.1 applies. Discard one segment, choosing the one containing this choice if necessary. On all remaining segments
\[
 \log 3^{v_3(d_j)}\le\log(4H_M)=O(2^N)=o(\log d_{j-1}).
 \tag{G3}
\]
The last comparison is uniform in \(j\ge s_1\) because \(s_1-N\gg H_1\). It is crucial that this comparison uses the common horizon **of the present collection**. No upper bound on the duration of an excursion is required.

Take one remaining segment and suppress \(l\). For \(s\le i<t\), \(g_i<2c/\eta<9\), so no prime disappears. Force \(3\mid b\) as in §4. Choose by CRT
\[
 L=\tfrac12(\eta+1/D)H+O(P),\quad P\mid L,\quad L\equiv1\pmod3,\quad L\equiv2\pmod5 .
\]
At the first crossing within this segment \(a_i<L\le a_{i+1}\), the multiple of \(P\) is forbidden and \(L-1\to L+2\) shares a factor 3. Hence \(a_i=L-2,\ a_{i+1}=L+1\). The preceding jump \(u\) is in \(\{-1,1,3\}\), since \(a_{i-1}<L\). Both steps have cancellation one, including the possible descent by one at this height. Eliminating the denominator gives \(u d_{i-1}^2\equiv3\pmod{2a_i}\). As \(5\mid a_i\), this forces \(u=3\). During two rises by three, \(x=b/a\bmod 3\) evolves by \(x\mapsto x(x+1)\), which sends every residue to zero in at most two applications. Therefore \(3\mid b_j\) for \(i+1\le j\le t\).

There are \(\gg H\) rises between \(i+1\) and \(t\) by the net gain. Applying (6) at horizon \(t\) with cutoff \(4H\) removes \(o(H)\) indices. At most \(\pi(4H)=o(H)\) rises introduce any small prime, by persistence through \(b_t\). Thus some \(d_k\) with \(i+1\le k<t\) is prime. Let \(j\) be the first index after \(k\) with composite \(d_j\). It exists by \(j=t\) at latest because \(P\mid d_t\) and \(d_t>P\). Write \(p=d_{j-1}\), a prime. Then \(g_{j-1}=1\), \(s_{j-1}=a_j/a_{j-1}>\eta/c\) and
\[
 p^2/2-p<d_j<p^2/s_{j-1}.
 \tag{G4}
\]

We need a large prime in \(d_j\), even at \(j=t\). Here are the details of the mass estimate. In \(b_{j+1}\) retain \(p\) with weight \(W_p=\log p\), and every exact power \(r^e\parallel d_j\) with \(r>3\), \(r^e>(4H)^2\), with weight \(W_r=(e+1)\log r/2\). By the valuation law all these powers occur unchanged, since \(g_j<H\), and \(p\) cannot recur in \(d_j\). For retained entries with \(W_r\le W_v\) the shifted obstruction at most \(a_{j+1}+3rv\) gives
\[
 e^{3W_r}\le D(H+3+3rv),\qquad
 3W_r\le\log r+\log v+K,\quad K=\log(6D).
\]
The first loss costs at least \(\exp(2W_r)\). We absorb the shift term since \(W_r>\log(4H)\). In particular
\[
 W_v\ge2W_r-K,\qquad 2W_r-\log r\le W_v-W_r+K.
\]
If \(p\) had the largest weight, telescoping the second inequality would bound the retained mass of \(d_j\) by \(\log p+O(j)\). Indeed \(W-K\) doubles so there are \(O(j)\) entries. The omitted log mass is at most \((4H)^2\log((4H)^2)+\log(4H_M)=o(\log p)\) by (G3) and \(j\gg H\). This contradicts (G4). Thus a weight exceeds \(\log p\), hence is at least \(2\log p-K\). Its exponent is one because any higher exponent gives weight \(\le(3/4)\log d_j\). We obtain a prime \(r>p\) with \(d_j=ur\), \(u\ge3\) odd.

If \(u\ge5\), (G4) gives \(r/p^2<c/(5\eta)<\rho c\). If \(u=3\), we cannot have \(j=t\) since \(P\mid d_t\) and \(r>p>P>3\). Thus \(j<t\), and \(3\mid b_j,d_j\) implies \(g_j\ge3\). It follows that \(a_j>3a_{j+1}/2>3\eta H/2\), so
\[
 \frac r{p^2}<\frac{a_{j-1}}{3a_j}<\frac{2c}{9\eta}=\rho c.
\]
In both cases \((p,r)\) is a pair of the desired smaller ratio.

Take the new common horizon \(N'=t_M+1\). All these new pairs persist to \(b_{N'}\), because the least new \(p\) has \(\log p\gg 2^{s_1-1}\), whereas \(\log H_M=O(2^N)\) and the numerators through \(N'\) are at most \(H_M+3\). The separation of the segments implies that successive new \(p\)'s have ratios tending to infinity. Each new \(\log(p^3)=O(2^{N'})\). This proves (G1) with \(M-1\) pairs and \(\rho c\) in place of \(c\). Iterating from \(m+1\) pairs contradicts (G2). Finally \(g_i a_{i+1}<2a_i\) gives the second conclusion.

### Limitations

The displayed constant is a proved lower bound. Optimality is unknown. At \(D=9/2\) there is no \(\eta\) giving both \(\eta<1/D\) and \(\rho<1\). The branch \(u=3\) is responsible. Near equality it would have \(a_{j-1}\) near \(cH\), \(a_j\) near \(H/3\) and \(a_{j+1}\) near \(2H/9\). Excluding that simultaneous configuration would require an additional restriction. For a larger cancellation exponent \(\alpha\), the lower endpoint \(P^{2/\alpha}/C^{1/\alpha}\) is already \(o(P^3)\). A fixed relative width is lost even before the cofactor test. This argument does not give unconditional boundedness.

## 2. A moving cancellation bound

Here the rise bound can grow and the allowable cancellation exponent can tend to zero arbitrarily slowly within a regularity class. All logs except \(\log_2\) are natural.

**Theorem.** Let \(G(t)>0\) and \(R(t)=t/G(t)\) both be nondecreasing and tend to infinity for large \(t\). Assume \(G(\log t)=o(G(t))\). If \(\log g_i\le G(\log a_i)\) at all sufficiently high numerator values, an unbounded trajectory satisfies
\[
 \limsup_{a_i\to\infty}
 \left(a_{i+1}-a_i-\log_2 R(\log a_i)\right)\ge 1.
 \tag{G5}
\]
The right side can be replaced by **2** given both \(G(t)/\log\log t\to\infty\) and the additional input
\[
 \log\operatorname{rad}(d_i)\ge 2^{\kappa i}
 \quad\text{for all large }i\text{ and some fixed }\kappa>0 .
 \tag{G6}
\]
The version with 1 uses no radical estimate.

For example \(G(t)=Ct^\beta\), \(0<\beta<1\), gives the lower bound \(1-\log_2 C\) on the limiting upper difference between the rises and \((1-\beta)\log_2\log a_i\). Taking \(G(t)=Ct/(\log t)^k\), \(k>0\), gives the same lower bound with \(k\log_2\log\log a_i\) as comparator. The latter permits \(g_i\) up to \(a_i^{C/(\log\log a_i)^k}\). With (G6) both lower bounds increase by one.

**Proof.** Let \(b\) equal 1 or 2 according to the claim under consideration. Suppose the limsup in (G5) is strictly less than \(b\). Fix \(\epsilon\in(0,1/2)\) so small that this limsup plus \(\log_2((1+\epsilon)/(1-\epsilon))\) is still less than \(b\). Then \(a_i=O((i+1)^2)\), since \(R(t)\le t\) eventually and positive increments of \(\sqrt{a_i}\) are bounded.

For each sufficiently late \(i\), select a largest exact prime power \(p_i^{h_i}\) in \(d_i\). For \(b=2\) select the largest **prime** dividing \(d_i\) instead and take \(h_i=1\), regardless of its actual exponent. In either case
\[
 i\ll (h_i+1)\log p_i\ll 2^i .
\]
For the first choice use \(d_i\mid (p_i^{h_i})!\) and \(\log d_i\gg2^i\). For the second use \(\operatorname{rad}(d_i)\mid p_i!\) and (G6). Sort the numbers \((h_i+1)\log p_i\), retaining multiplicity, as \(x_j\). This list is locally finite and \(x_j\ll 2^j\) by counting the first \(j\) choices. For arbitrarily large \(j\) we have \(x_{j+r}\le(1+\epsilon)2^r x_j\) simultaneously for all \(r\ge0\). Indeed on each sufficiently late tail choose an element whose ratio \(x_j/2^j\) is within the indicated multiplicative factor of the supremum.

Put \(x=x_j\) at such an index and choose the largest integer \(m\ge1\) such that
\[
 U=(1+\epsilon)2^{m-1}x,\qquad G(U)\le(1-\epsilon)x .
\]
Then \(m\to\infty\), since \(G(t)=o(t)\). Maximality and monotonicity of \(R\) give
\[
 (1-\epsilon)x<G(2U)\le 2G(U),\qquad
 R(2U)<\frac{1+\epsilon}{1-\epsilon}2^m .
 \tag{G7}
\]
Take the \(m\) entries from \(j\) through \(j+m-1\). Their original step indices are \(O(U)\). Up to and including the end of this collection \(a_i=O(U^2)\), so
\[
 \log g_i\le O(1)+G(O(\log U))=o(x).
\]
For this use \(G(A t)\le A G(t)\) at fixed \(A\ge1\) from monotonicity of \(R\), and \(G(2U)\le 2x\). Each selected power has log at least \(x/2\). The valuation law therefore puts it in the denominator immediately and preserves it to the common horizon. The selected bases are distinct since a repeat would force a common prime power of log at least \(x/2\) into \(g_i\).

Write \(P\) for the product of the selected primes. The essential gain is the factor two between the cost of a residue and the cost of losing a prime power. It gives
\[
 \log P\le\tfrac12\sum_{r=0}^{m-1}x_{j+r}
 \le U-(1+\epsilon)x/2 .
\]
By (G7), while \(\log a_i\le U\), every upward jump is strictly less than \(m+b\) for large \(j\). This uses the assumed strict bound on the limsup at high values and the fixed bound on jumps from any bounded range. Also \(\log g_i<x\) throughout, so all the powers persist by (1).

If \(b=1\), or \(b=2\) and \(m+1\) is even, the jumps are at most \(m\) by integrality and opposite parity. Place \(m\) consecutive forbidden sites by CRT just above the endpoint, with first site at most its numerator plus \(P\). That first site has log below \(U\) since the numerator is \(O(U^2)\). A first crossing is impossible.

In the remaining case let \(J=m+1\) be odd. Here \(h_i=1\) for all selections, so each chosen prime is at least \(\exp(x/2)\). Also \(\log J=O(\log\log(2U))=o(x)\) by \(G(2U)\le2x\) and the extra growth hypothesis on \(G\). Thus each chosen prime exceeds \(J\). With these primes now denoted by \(q_r\), use CRT to choose \(z\) at or above the endpoint numerator with
\[
 z\equiv0\pmod J,\qquad z+r\equiv0\pmod{q_r}\quad(1\le r\le m).
\]
The added displacement is at most \(JP\), so again \(\log(z+1)<U\). To cross \(z+1\) with the primes still present requires the jump \(z\to z+J\), impossible by coprimality. This proves both versions of (G5).

### More efficient fixed jump barriers

In Theorem B one can sometimes reduce the number of large primes used by more than two. Let \(J\ge3\) be odd and \(1\le k\le J-2\). Put \(m=J-k\). For every \(0\le h\le\lfloor(k-1)/2\rfloor\), suppose that \(J-2h\) has chosen prime divisors \(q_{h,l}\) for \(1\le l\le k-2h\), all distinct over the entire array. Let \(A=\prod q_{h,l}\). Then Theorem B holds with exponent \(2/(2^m-1)\) and lower bound \(A^{-2/(2^m-1)}\).

Indeed for distinct large primes \(p_i>J\) in the denominator place \(m\) forbidden sites \(z,\ldots,z+m-1\) by \(p_i\mid z+i-1\), \(1\le i\le m\). Simultaneously impose \(z\equiv l\pmod{q_{h,l}}\). The least nonnegative solution is positive and \(\ge p_1\), hence above the horizon numerator for the cutoff in §3.1. Its value is below \(A\prod p_i\). For a crossing from \(z-l\) by an odd jump \(J-2h\) to reach \(z+m\) or higher requires \(1\le l\le k-2h\). The assigned prime divides both endpoints. The obstruction replaces \(J/2\) by \(A\) in (7), after which (8)–(12) and the signed averaging argument apply verbatim. In particular \(k=3\) works for every odd \(J\) with three distinct prime factors, since \(J-2\) is coprime to \(J\).

## 3. Audit of the earlier growth arguments

**A.** The factorial estimate is valid even when the largest exact power has a small prime base, since every contributing power divides the factorial and the powers for distinct bases are coprime. Sorting the multiset is legitimate by the linear lower bound on log power versus time. The supremum is over a tail and need not be attained. The choice of a point within a fixed factor of this supremum is valid. At the first crossing only the pre-step value of the numerator needs to be below the threshold. The proof protects the selected primes through the step that would land beyond it. For bounded cancellation, reserving one permanent prime allows it to cover the full arithmetic progression of assigned sites. The product of all distinct assigned primes divides \(b_n\), even if some denominator exponents have grown. In fact reserving any fixed finite set \(S\) of permanently present primes gives the limsup in A at least \(\prod_{p\in S}(1-1/p)^{-1}\). Assign their multiples to sites indexed by integers divisible by a member of \(S\), then count the other sites periodically modulo \(\prod_{p\in S}p\). The resulting boundary error is fixed once \(S\) is fixed.

**B, local list.** The case \(v_p(b)=v_p(d)\) needs both reduced equalities. Its output exponent is \(2v_p(b)-\min(2v_p(b),v_p(r))\). A power above the cutoff in a choice therefore really does imply a unique occurrence up to the horizon. For a large-prime entry in (6), \(Y>b_0\) can always be imposed asymptotically. The CRT reflection in §3.1 preserves the simultaneous congruences after reversing the order, including the multiple of \(J\). A first crossing can lose an exponent on the crossing step. Taking the first loss over that entire interval keeps the bound on the numerator at the cost step valid. In (8) the shift has denominator \(S-m>0\) for all relevant \(m\ge2\). After removing the \(O(m)\) endpoint entries, each power with exponent at least two either lies within \(m\) positions of a factor \(R_j>2\) or gives a fixed multiplicative excess via (8)–(9). This also holds when \(m=2\), where the comparison with \(T_{j-m+2}\) is immediate. The exact orientation of the composite-\(J\) refinement was checked separately above.

**B, chronology.** In (10), even if a high power of a small prime occurs, the telescoping sum stops just before it. For all subsequent choices that prime contributes equally to \(d_i\) and \(g_i\). One must take the initial denominator below the new smaller cutoff \(W\) in (11), automatic as \(n\to\infty\). Removing the indices containing primes in \((W,Y]\) is legitimate since such a prime exceeds every cancellation and can occur at most once. For the signed averaging, let \(w_i\) be the taper in §3.2 and put \(\sigma_j=\log s_j\). Explicitly, for each \(0\le r\le m-2\),
\[
 \sum_{j<n}w_{j-r}\sigma_j\ge
 \sum_{j<n}\sigma_j-\log 2\left(n-\sum_i w_i\right).
\]
The right boundary loses no nonzero weight, since every admissible start fits its full block. Negative \(\sigma_j\) of unbounded size only improve this inequality. For the cofactor at \(j\), the total coefficient is at most \((S-m)w_j+m(m-1)/(2L)\). Its excess contributes \(o(n)\) because \(\sum h_j=O(n)\). The small-prime bound underlying (11) gives \(\sum h_j\le\sum\log g_j+o(n)\), used in addition to (11). Finally \(\sum\sigma_j=\sum\log g_j+\log(a_n/a_0)\ge\sum\log g_j-O(1)\). This verifies cancellation of the signed costs in (12) without any lower bound on \(s_i\).

**C.** In the short two-prime obstruction, when the smaller CRT representative \(X\) is above \(PQ\), the replacement \(Y-X-1=3PQ-2-2X\) is a positive multiple of one prime and its translate by two is a multiple of the other. Positivity uses \(X<Y\) with both 1 modulo 3. In the charging step a rise is cancellation free, so its new primes can only be counted again after complete erasure. The argument charges arrivals, not the total number of prime factors with multiplicity. In the segment count a sole large power of three must be handled separately because suppression of complete erasure still allows an increase at a step with \(g_i=3\). This is addressed both in §4 of Round 1 and by (G3) here. The shifted barrier in (15) permits primes with small bases but large exponents. It needs no inequality between those bases and the current numerator. At the final index the input \(b_{t+1}\) remains legitimate since \(a_{t+1}\le H+3\) and the step \(t\) still satisfies \(g_t<H\). I found no gap in these uses of A, B or C.

**Remaining scale obstruction.** Writing \(\beta=2/\alpha-1\), the two-prime inequality with a cancellation bound \(g\le C a^\alpha\) gives \(q\ge C^{-1/\alpha}p^\beta\) for two sufficiently large prime bases \(p<q\) in the denominator above the current numerator. For \(\alpha>2/3\), a putative next large prime of size \(p^2/u\) passes this test for every fixed cofactor \(u\) once \(p\) is large. Recording the same inequality on additional logarithmic frequency intervals cannot imply the missing cofactor bound by itself. For instance the real log-weight arrays \(L_{j+1}=2L_j-\log u\), \(L_0\) sufficiently large, satisfy \(L_{j+1}\ge\beta L_j\) at every scale and still have \(L_j=\Theta(2^j)\). These arrays test the strength of the scalar inequalities only. They are not claimed to represent integer orbits.

[Exact regression script](experiments/r2_growth_checks.py) runs with the command `python3 experiments/r2_growth_checks.py` from the workspace. It exercises the numerical bootstrap inequalities, composite jump congruences and signed taper coefficients. The asymptotic claims above are paper proofs.

## 4. An unconditional restriction from the numerator after the loss

**Theorem.** Suppose the numerators are unbounded and all rises are at most three. Impose no condition on \(g_i\). For any \(n\), let \(P<Q\) be primes with \(P>a_n\), \(P^h Q\mid b_n\) and \(h\ge1\). For sufficiently large \(P\), uniformly in the other parameters,
\[
 Q>2P^h,\qquad (Q-2P^h)^2\ge (1-1/P)Q .
 \tag{G8}
\]
In fact the short two-prime obstruction of §4 in Round 1 must itself exceed \(2P^{h+1}\).

**Proof.** Write \(H=P^{h+1}\) and let \(z\) be that obstruction, with \(P\le z\le PQ\). Suppose \(z\le2H\). By unboundedness a first exponent loss occurs at some step \(t\ge n\), with \(a_i<z\) from \(n\) through \(t\). A loss at \(Q\) costs at least \(Q^2>PQ\), impossible since \(g_t<a_t\). Hence \(H\mid g_t\). We have
\[
 H\le g_t<a_t<2H,\qquad g_t=H,\qquad a_{t+1}<4.
\]
Since \(a_n<P\), the last stretch through \(t\) above \(H/2\) starts at most at \(H/2+3\). On its steps before \(t\), \(g_j<8\), so no prime disappears. As in §1, take \(L=3H/4+O(P)\) divisible by \(P\), 1 modulo 3 and 2 modulo 5. The first crossing in this stretch is preceded by two rises by three, counting the crossing itself. Hence \(3\mid b_t\). As \(g_t=H\) is prime to three, \(3\mid b_{t+1}\). This excludes \(a_{t+1}=3\) by reducedness. If \(a_{t+1}=2\), the only next numerator on an infinite trajectory is 3, attained with cancellation one. That again violates reducedness. This proves \(z>2H\) and \(Q>2P^h\).

For the second assertion put \(\delta=Q-2P^h\), a positive odd integer coprime to \(P\). The CRT representatives \(X\) and \(Y=3PQ-1-X\) in §4 of Round 1 obey \(P\mid X,\ Q\mid X+1,\ X\equiv1\pmod3\) and the reversed divisibilities for \(Y\). Set \(Z=\min(X,Y)\). The short obstruction is \(Z\) when \(Z\le PQ\) and \(3PQ-2-2Z\) otherwise. Since it exceeds \(2H\),
\[
 -P\delta<Z-PQ<P\delta/2 .
\]
Suppose \(\delta^2<(1-1/P)Q\). If \(Z=X=P(Q+u)\), then \(-\delta<u<\delta/2\), and \(Q\mid Pu+1\) gives \(Q\mid 2P^{h-1}-\delta u\) by multiplication by \(2P^{h-1}\). Its absolute value is less than \(2P^{h-1}+\delta^2<Q\), so \(\delta u=2P^{h-1}\). This forces \(\delta=1\), impossible for \(u<1/2\). If \(Z=Y=Q(P+v)\), then \(|v|<P\delta/Q\), and \(P\mid1+\delta v\). Its absolute value is less than \(1+P\delta^2/Q<P\), so \(\delta v=-1\). Again \(\delta=1\) is impossible since \(|v|<P/Q\). This proves (G8).

**Elementary corollary.** Let \(M_i\) be the largest exact prime power in \(d_i\). Then
\[
 \log M_i\ge (\sqrt{2\log 2}-o(1))\sqrt{\log d_i}.
\]
Indeed take \(Y_i=a_0+3(i+1)+O(1)\) with sufficiently large fixed margin. The powers whose bases exceed \(Y_i\) pass unchanged to \(b_{i+1}\). In order of increasing base, consecutive powers differ by a factor above two by (G8), since even the next base exceeds twice the current power. Their log sum is at most \((\log M_i)^2/(2\log 2)+O(\log M_i)\) by summing an arithmetic progression. The other powers contribute at most \(Y_i\log M_i\). Solving this quadratic inequality gives the bound since \(i=o(\sqrt{\log d_i})\). It holds equally for the largest prime power of \(b_i\).

**Corollary with a radical estimate.** If also \(\log\operatorname{rad}(d_i)\sim\log d_i\), the largest prime divisor \(R_i\) of every late choice satisfies
\[
 \log R_i\ge (\sqrt{2\log 2}-o(1))\sqrt{\log d_i}.
\]
Indeed all prime divisors above \(Y_i=a_0+3(i+1)+O(1)\), with the fixed margin sufficiently large, pass unchanged to \(b_{i+1}\). By (G8) their logs are separated by at least \(\log 2\). Descending from \(\log R_i\) bounds their sum by \((\log R_i)^2/(2\log 2)+O(\log R_i)\). Smaller primes contribute at most \(Y_i\log Y_i=o(\log d_i)\), proving the claim. The same proof works for \(b_i\) in place of \(d_i\) given the corresponding radical estimate.

The restriction (G8) alone still allows many primes on a logarithmic scale. The short post-loss contradiction uses both possible values below 4. From 4 or 5, the formal congruence data \(b=-3,\ d=1,\ g=1\) accommodate arbitrarily many rises by three while keeping \(3\mid b\). They fail positivity as a real input, so this observation only limits a purely local continuation test.
