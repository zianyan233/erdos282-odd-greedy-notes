# Prime bases in the odd greedy problem

These are paper arguments. The algebraic input in §1 is the classical Baker–Wüstholz theorem. Section 6 uses a published effective hyperelliptic bound. None of the statements uses an abc or Vojta preprint. The starting equations, the first-loss obstruction and the separation lemma cited below are from the supplied repository.

Use a fixed fresh tail of a hypothetical infinite expansion. Follow the [Round 2 notation](repo-latest/docs/THEORY_REPORT_R2.md), with \(r_i=a_id_i-b_i=g_i a_{i+1}\), \(D_i=\log d_i\), \(D_i\sim\kappa 2^i\), \(\kappa>0\). Put
\[
 L_i=\log P^+(d_i),\qquad T_i=\log(d_i/3^{v_3(d_i)}).
\]
Here \(P^+\) denotes the largest prime divisor. Constants may depend on the initial tail.

## 1. A lower bound off a moving set of primes

The following estimate concerns each individual choice. It requires no rise restriction. Set
\[
 H=2+\max(a_{i-1},a_i,a_{i+1}),\quad S\subseteq\{p\le Y:p\text{ prime}\},\quad
 k=|S|,\quad Y\ge3,\quad U=d_i/(d_i)_S .
\]
For an absolute constant \(C\) and all sufficiently late \(i\),
\[
 D_i\ \le\ (1+i)(1+\log U)
  \exp\!\left(C(k+1)\log\big((k+2)H\log(2Y)\big)\right). \tag{1}
\]
In particular, at times where \(H\le i^A\), any fixed finite set leaves \(\log U\gg D_i/i^{C_A}\), with the exponent also depending on the set. For \(Y=O(i^A)\) and \(k=o(i/\log i)\) the stronger scale statement is \(\log U\ge 2^{i-o(i)}\). At \(Y=c_A i\) and \(S\) all primes up to \(Y\), choosing \(c_A>0\) sufficiently small gives \(\log U\ge 2^{i/2}\), using the elementary bound \(\pi(Y)\ll Y/\log Y\). These estimates allow \(S\) to depend on the actual choice. If \(H\) grows exponentially in \(i\), the right side of (1) can be too large to give information.

**Proof.** Write \(a=a_{i-1}\), \(r=r_{i-1}\), \(g=g_{i-1}\). Completing a square in two steps gives
\[
 X=2b_{i-1}+r,\quad
 X^2-\Delta=4ag a_i\,d_i,\qquad
 \Delta=r^2-4ag r_i.
\]
In fact \(X^2-r^2=4ag b_i\) and \(b_i+r_i=a_i d_i\). The integer \(\Delta\) is nonzero because \(a\ge2\), \((a,r)=1\). Both \(|\Delta|\) and \(4ag a_i\) are bounded by \(O(H^3)\). Thus \(\log X=D_i/2+O(\log H)\), with \(\log H=O(i+1)=o(D_i)\).

We use the [Baker–Wüstholz estimate in Beukers, Theorem 5.2.3 and the argument of Corollary 5.2.4](https://webspace.science.uu.nl/~beuke106/diophantine/LinearForms.pdf#page=2). For nonzero \(z_1,\ldots,z_m\) in one field of degree at most two, integers \(|e_j|\le B\), \(B\ge3\), and \(Z=\prod z_j^{e_j}\ne1\), it gives
\[
 -\log |Z-1|\le
 \exp(O((m+1)\log(m+2)))\log B\prod_{j=1}^m (1+\log H_\infty(z_j)). \tag{2}
\]
Here \(H_\infty\) is the largest absolute coefficient of the primitive minimal polynomial. For small distances include the logarithm of \(-1\) to reduce the imaginary part of the sum of principal logarithms, with coefficient \(O(mB)\). This accounts for the branch of the complex logarithm.

Take
\[
 Z=\frac{X+\sqrt\Delta}{X-\sqrt\Delta}.
\]
Then \(-\log|Z-1|=D_i/2+O(\log H)\). When \(\Delta\) is a square, strip every prime in \(S\) out of the two positive integers \(X\pm\sqrt\Delta\). The product of the remaining factors divides \(4ag a_i\, U\), so the ratio of those factors costs \(O(1+\log H+\log U)\) in the logarithmic heights in (2). Each stripped prime costs \(O(\log(2Y))\) and exponents are \(O(D_i)\). This proves (1) in this case.

For the nonsquare case write \(K=\mathbb Q(\sqrt\Delta)\), with nontrivial automorphism denoted by a bar. Here are uniform elementary bounds for the required generators. For any prime ideal \(\mathfrak p\) above a prime of \(S\), a power \(\mathfrak p^h\), \(1\le h\le H^{O(1)}\), has a generator \(\pi\) with
\[
 \big|\log |\sigma\pi|\big|\le H^{O(1)}\log(2Y)
 \quad\text{for both embeddings }\sigma .
\]
To see this, the ring of integers in the usual two-dimensional embedding has covolume \(O(\sqrt{|\Delta|})\), with real and imaginary coordinates used in the imaginary quadratic case. For each \(t\ge0\), the lattice \(\mathfrak p^t\) has covolume multiplied by \(N(\mathfrak p)^t\). A symmetric square of sufficiently large constant times \(|\Delta|^{1/4} N(\mathfrak p)^{t/2}\) as side length contains a nonzero element \(u_t\) by the lattice convex body theorem. Thus the integral ideal \((u_t)\mathfrak p^{-t}\) has norm \(O(\sqrt{|\Delta|})\). There are only \(H^{O(1)}\) possible such ideals, by counting sublattices of \(\mathbb Z^2\) of bounded index using triangular bases. Two of the first \(H^{O(1)}\) ideals coincide. The corresponding quotient of the elements gives \(\pi\), using the larger index upstairs. Lower bounds for the absolute values follow from the nonzero integral norm and the upper bound for the other embedding.

In the real case one also obtains a unit \(\varepsilon\) with \(1\le\log|\sigma_1\varepsilon|\le H^{O(1)}\). Apply the same lattice argument to the ring of integers with side lengths \(A e^{tR},A e^{-tR}\), \(A=C_0|\Delta|^{1/4}\) for a sufficiently large constant \(C_0\), \(R=2\log A+2\). A nonzero element in the rectangle has first absolute value between \(e^{tR}/A\) and \(A e^{tR}\) and norm bounded by \(A^2\) in absolute value. Repeating the principal ideal gives the stated unit by division.

Factor the ideal of \(X+\sqrt\Delta\) in the ring of integers. For each of the at most \(2k\) prime ideals above \(S\), strip all complete blocks of the corresponding \(h\) copies by dividing the element by \(\pi^{e_\pi}\). The remaining algebraic integer has absolute norm of logarithm at most
\[
 \log(4ag a_i\, U)+H^{O(1)}k\log(2Y).
\]
In the real case divide also by a suitable power \(\varepsilon^m\) so the logarithms of the two absolute values differ by at most \(2\log|\sigma_1\varepsilon|\). In the imaginary case they are already equal. Call the remainder \(\gamma\). Thus
\[
 Z=\frac{\gamma}{\bar\gamma}
   \left(\frac{\varepsilon}{\bar\varepsilon}\right)^m
   \prod_\pi\left(\frac\pi{\bar\pi}\right)^{e_\pi}
\]
with the unit omitted in the imaginary case. All \(e_\pi=O(D_i)\), and the embedding bounds before balancing give \(|m|\le (k+1)D_i H^{O(1)}\log(2Y)\). For any nonzero algebraic integer \(u\) here, \(u/\bar u\) solves the integral equation
\[
 N(u)Z^2-(u^2+\bar u^2)Z+N(u)=0.
\]
This bounds the logarithmic heights in (2) by \(H^{O(1)}\log(2Y)\) for each stripped factor or unit, and \(O(1+\log U)+(k+1)H^{O(1)}\log(2Y)\) for \(\gamma/\bar\gamma\). Substituting in (2), using \(\log D_i=O(1+i)\), proves (1). \(\square\)

## 2. Largest prime under a rise cap of three

Assume from here on that the numerators are unbounded and the eventual rise cap is three. Discard the finite prefix if necessary.

**Theorem.** Even with arbitrary cancellations one has
\[
 L_i\ \ge\ (\sqrt{\log 2}-o(1))\sqrt{T_i}
 \ \gg\ \frac{2^{i/2}}{(1+i)^C}. \tag{3}
\]
For any \(\eta>0\), all but \(O_\eta(1+\log^*N)\) of the indices through \(N\) satisfy
\[
 L_i\ge(\sqrt{2\log 2}-\eta)\sqrt{D_i}. \tag{4}
\]
If additionally \(g_i=O(a_i^\alpha)\) for \(2/3\le\alpha<1\), put \(\beta=2/\alpha-1\). Then
\[
 L_i\ \ge\ \left(\frac{\beta-1}{2}-o(1)\right)T_i
 \ \gg\ \frac{2^i}{(1+i)^C}, \tag{5}
\]
and, with the same exceptional count, \(L_i\ge(\beta-1-\eta)D_i\). In particular \(\log\operatorname{rad}(d_i)\ge2^{\gamma i}\) at **every** late step for any fixed \(\gamma<1/2\) in (3) and any fixed \(\gamma<1\) in (5). The claims away from the exceptional indices are elementary. The all-index results use (1) at \(S=\{3\}\).

**Proof.** We use the [power persistence law](repo-latest/docs/THEORY_REPORT.md#1-step-equations-and-two-ways-to-transport-information) and the [two-prime estimate (G8)](repo-latest/docs/R2_GROWTH.md#4-an-unconditional-restriction-from-the-numerator-after-the-loss). Use a common horizon \(i+1\) and record any exact powers \(p^h\parallel d_j\), \(0\le j\le i\), \(p>3\), with \(p^h>i^4\). The bases are distinct and the powers remain in \(b_{i+1}\), since all earlier cancellations are \(O(i)\). The omitted powers besides three have total log mass \(O(i^5\log i)\), negligible even relative to \(T_i\) by (1) at \(H=O(i)\). There can be at most one input \(j\le i\) with \(3^{v_3(d_j)}>i^4\).

Put \(M=h\ell,\ \ell=\log p,\ W=M+\ell\). For two recorded entries \(r,s\) in increasing order of \(W\), the shifted two-prime obstruction at height at most \(a_{i+1}+3p_rp_s\) gives
\[
 M_r\le\ell_s+O(1). \tag{6}
\]
Indeed a first decrease of one exponent costs \(g\ge e^{W_r}>i^4\), forcing its input numerator below that obstruction and above \(i^4\), so the \(O(i)\) additive shift can be absorbed. If \(g=O(a^\alpha)\), fixing \(1<\lambda<\beta\) instead gives
\[
 \frac{\lambda+1}{2}W_r\le\ell_r+\ell_s,\qquad
 \ell_s\ge M_r+(\lambda-1) W_r/2,\qquad
 (\lambda-1)\sum_{r<s}M_r\le\ell_s. \tag{7}
\]
The sum uses the ordering by \(W\). These are (C)–(E) in the [Round 2 audit, §6.2](repo-latest/docs/R2_AUDIT.md#62-comparison-with-two-weights).

Among powers recorded from \(d_i\) take \(s\) of largest \(W\), and write \(M=M_s\). The point of the following argument is to replace the discarded mass \(M\) by earlier choices whose powers have to fit below this very same entry. We may assume \(L_i\le C_0\sqrt{T_i}\) for (3), with a fixed large constant, since otherwise (3) is automatic. For (5) no such assumption is needed.

Retain also all earlier choices with
\[
 D_j\le(1-1/i)M .
\]
If \(M=o(T_i)\) we can simply omit all these extra choices. Otherwise pass to any subsequence on which \(M/T_i\) is bounded below. Every extra recorded power then precedes \(s\) in the \(W\) ordering. For if \(W_r\ge W_s\), (6) would require \(\ell_r\ge M-O(1)\), contradicting \(D_j\le M-M/i\). This reasoning with subsequences covers the full assertion by compactness of \(M/T_i\) in \([0,1]\).

Let \(k\) be the last earlier index retained. The extra choices run from the beginning of the increasing tail through \(k\). Their total log mass is \((2+o(1))D_k\), with \(D_k\ge(1/2-o(1))M\). This follows from \(D_{j+1}/D_j\to2\), including the case \(k=i-1\). Losing at most the largest one of those masses to an oversized power of three still leaves at least \((1/2-o(1))M\). Hence the log mass of the recorded entries preceding \(s\), from the selected earlier choices and from \(d_i\), is at least
\[
 T_i-M+(1/2-o(1))M-o(T_i)\ \ge\ (1/2-o(1))T_i . \tag{8}
\]
This also holds with the indicated omission when \(M=o(T_i)\).

For unrestricted \(g\), all these preceding powers have log mass at most \(L_i+O(1)\) by (6). Those with bases up to \(a_0+3(i+1)+O(1)\) therefore cost \(O(i(1+L_i))=o(T_i)\) under our assumption. For the larger bases (G8) gives a ratio exceeding two between consecutive **powers** sorted by base, since even the next base exceeds twice the previous power. Thus by the arithmetic series estimate their log masses sum to at most
\[
 \frac{L_i^2}{2\log 2}+O(1+L_i).
\]
This proves (3) by (8). For (5) apply (7) directly to (8), then let \(\lambda\) increase to \(\beta\).

For the sparse-exception versions take a sequence of centers \(i\) with
\[
 \frac{D_{i-j}-T_{i-j}}{D_{i-j}}\longrightarrow0
 \quad\text{for every fixed }j\ge0.
\]
The total missing log mass at three through \(i\) is \(o(D_i)\), by summing the geometric tail after any fixed number of terms. Hence the left side of (8) is at least \(D_i-o(D_i)\). This part uses only \(T_i\sim D_i\) and makes no use of (1). A failure at fixed tolerance must therefore lie within a fixed backward distance of an index \(j\) with \(D_j-T_j\ge\tau 2^j\) for a fixed \(\tau>0\), by diagonal selection. Two successive such indices \(j<j'\) require \(j'\gg\exp(\tau 2^j)\) by power persistence, as in [Round 2 audit, §6.4](repo-latest/docs/R2_AUDIT.md#64-sharpening-the-exceptional-count-to-an-iterated-logarithm). This proves the stated exceptional count. \(\square\)

## 3. An isolated power of three and the neighboring prime factors

**Theorem.** Under the assumptions of (5), put \(\beta_0=(1+\sqrt{129})/8\). If \(\beta>\beta_0\), every late choice has a largest prime of exponent one and
\[
 \boxed{\quad L_i\ge(\beta/2-o(1))D_i,\qquad
 \log\operatorname{rad}(d_i)=T_i+o(D_i).\quad} \tag{9}
\]
If \(\beta>\sqrt[3]4\), then \(L_i=T_i+o(D_i)\). In particular the every-index conclusion \(L_i\sim D_i\) holds at \(\alpha=2/3\). For the wider range \(\alpha<4/5\) (thus \(\beta>3/2\)), the estimate \(\log\operatorname{rad}(d_i)\ge(1-\eta)D_i\) holds with at most \(O_\eta(1+\log^*N)\) exceptions through \(N\).

**Proof.** Fix \(\beta_0<\lambda<\min(2,\beta)\). Take any sequence of centers tending to infinity. Use the limiting array of [Round 2 audit, §§6.1–6.3](repo-latest/docs/R2_AUDIT.md#61-collecting-the-powers), omitting the full three-part and retaining powers above \((2n)^4\) over \(|i-n|\le\sqrt n\) for center \(n\). Recall the justification. The total omitted mass apart from three at any fixed offset is \(o(D_n)\). Normalize \(M,\ell,W\) as in §2 by \(D_n\), order each list by decreasing mass and pass to coordinate limits along a diagonal subsequence. By (7) successive increasing masses have ratio at least \((1+\lambda)/2>1\). Thus the omitted tail after any fixed number of leading entries decays geometrically in that number, uniformly at a fixed offset. The positive limits satisfy (7), with \(W=M+\ell\) and either \(\ell=M\) or \(\ell\le M/2\). A positive limiting entry with \(\ell=M\) comes from actual exponent one for all sufficiently late approximants.

At most one offset can have positive limiting mass at three by the occurrence rule. If none does, the limiting lists are singletons by [Round 2 audit, §6.3](repo-latest/docs/R2_AUDIT.md#63-every-nonzero-limiting-entry-is-simple) and [the real spacing lemma](repo-latest/docs/R2_ADELIC.md#6-a-sharp-spacing-bound-for-the-radical-argument). In the case of one exceptional offset, recenter there and renormalize. With the offset now zero, the time \(j\) list has total \(2^j\) for \(j\ne0\), and time zero has total \(t\in[0,1)\).

**The preceding lists.** For \(j<0\), the lists consist of the single simple mass \(2^j\). We give details of why the earlier lemmas apply to this half-line. The maximum \(w_j\) through time \(j\) satisfies \(2^{j+1}\le w_j+\ell(w_j)/(\lambda-1)\) by (7), so \(w_j\ge m 2^j\), \(m=2(1-1/\lambda)>1/2\). It comes from time \(j\) itself. A repeated maximum would give \(2^{j+1}\le(1+1/(2(\lambda-1)))w_j<2w_j\), impossible. Any repeated entry between \(w_j,w_{j+1}\), \(j+1<0\), would require \(w_{j+1}\ge\lambda(3\lambda+1)w_j/2\) by two applications of (7), contrary to \(w_{j+1}/w_j\le2/m\) since \(\lambda>3/2\). This proves simplicity. These arguments use only \(\lambda>3/2\). Applied on the full line at centers with no exceptional offset, they also give the sparse-exception radical assertion at \(\alpha<4/5\), by the same diagonal selection as in §2. Indeed the simple entries exhaust the limiting mass at each time and survive as simple entries in the approximants.

With \(\lambda>\beta_0\) apply [the real spacing lemma, proof of Lemma 5](repo-latest/docs/R2_ADELIC.md#6-a-sharp-spacing-bound-for-the-radical-argument) to the half-line \(j<0\). Its proof uses only gaps between consecutive maxima. Take the occupied indices \(G\) only for \(j+1<0\). Every extra entry at time \(i<0\) still belongs to such a gap indexed by \(j<i\). The lemma's cutoff counts satisfy \(h_i\ge\mathbf1_G(i)\) and \(\sum_{i=u}^v(h_i-\mathbf1_G(i))\le C\) unchanged for \(v<0\). The contradiction at a sufficiently far left occupied index uses only that index and earlier ones. This gives the claimed half-line version.

**Why the central mass cannot disappear.** This step uses the every-index bound (5). Suppose \(t=0\). At time \(n\) take the base realizing \(L_n\). Its \(W\) lies between \(2D_n/n^{C'}\) and \(o(D_n)\) after increasing \(C'\), and its power is recorded. At all previous indices
\[
 n-\lceil(C'+3)\log_2 n\rceil\le j\le n-1
\]
the leading prime is simple and has log \((1+o(1))D_j\), uniformly. In fact a violating sequence at a bounded backward distance contradicts the preceding half-line result. At a distance tending to infinity, every fixed offset from the violating index has negligible three-part, because at the common horizon there is only one oversized power of three, the one at \(n\). The full-line spacing lemma then applies there. This proves uniformity.

The \(W\)'s of these preceding leading primes increase with consecutive ratios \(2+o(1)\), and bracket the indicated central \(W\). Inserting that central entry would require a ratio at least \(\lambda^2\) across some consecutive pair by (7), since \(\ell_s\ge\lambda\ell_r\) for ordered entries. This is impossible. Therefore \(t>0\).

**Propagation to the right.** Between the masses \(2^j,2^{j+1}\) for \(j+1<0\) no entry can be inserted since \(2<\lambda^2\). Any central entry consequently has \(\ell\ge\lambda/2\), so it must be simple and unique. Hence \(t\ge\lambda/2\). The gap \((1/2,t)\) is also unavailable. At time one, each entry has \(\ell\ge\lambda t>1\), so time one is the simple singleton 2.

The gap \((t,2)\) can contain at most one entry \(r\), since \(2/t\le4/\lambda<\lambda^3\). Such an entry is impossible for \(\lambda>\sqrt[3]4\). If it does occur, then
\[
 \lambda t\le\ell_r,\qquad
 M_r+(\lambda-1)W_r/2\le2 .
\]
It is simple since \(2\lambda t\ge\lambda^2>2\), and \(\lambda^2/2\le r\le2/\lambda\). Until this entry is used, every subsequent list is a simple dyadic singleton, by induction. Indeed all other lower gaps are unavailable and an entry above the preceding singleton \(2^{j-1}\) has base log at least \(\lambda 2^{j-1}\). At the time \(j\) of use of \(r\), there must be exactly one such upper entry, simple, because \(r<2\) and \(j\ge2\). The time \(j=2\) is impossible since \(\lambda^2/2+2\lambda>4\).

Thus the only possible split is at \(j\ge3\), with upper mass \(w_j=2^j-r\ge(1-1/(4\lambda))2^j\). All gaps below it are now unavailable. At the next time each entry must have \(\ell\ge\lambda w_j>2^j\), giving a simple singleton \(2^{j+1}\). Moreover
\[
 \frac{2^{j+1}}{w_j}\le \frac{2}{1-1/(4\lambda)}<\lambda^2,
\]
where the last inequality is exactly \(4\lambda^2-\lambda-8>0\). Thus all remaining times also have simple singleton lists. If a split is possible then \(\lambda\le\sqrt[3]4\), in which range \(1-1/(4\lambda)>\lambda/2\).

All limiting positive masses are therefore simple, including at the exceptional time. At each time the largest accounts for at least a fraction \(\lambda/2\) of the original mass, including the three-part in the denominator of this fraction. Passing back by subsequences and letting \(\lambda\uparrow\beta\) proves (9) and the stronger conclusion above \(\sqrt[3]4\). \(\square\)

**Remaining gap.** For \(\beta<2\), the array restrictions here allow the choice of an isolated \(t\) strictly between \(\beta/2\) and 1 with all other lists dyadic singletons. The unaccounted log mass at that time can belong to a power of three in this model. No construction of a genuine trajectory is implied. None of these results establishes boundedness for arbitrary cancellation, or termination.

## 4. A larger range for the sparse radical estimate

A finite argument extends the \(4/5\) range in §3. Under the hypotheses of (5), assume
\[
 2/3\le\alpha<40/49=0.8163265\ldots.
\]
For each \(\eta>0\), all but \(O_\eta(1+\log^*N)\) of the indices through \(N\) satisfy
\[
 \log\operatorname{rad}(d_i)\ge(1-\eta)D_i,\qquad
 L_i\ge\big(2(1-1/\beta)-\eta\big)D_i ,
 \quad v_{P^+(d_i)}(d_i)=1. \tag{10}
\]
This argument is independent of (1). It allows several large simple primes in the same choice.

**Proof.** As in §3 it suffices to handle a limiting array with full mass \(2^j\) at every relative time \(j\). The inequalities (7) hold with \(\lambda=29/20<\beta\). We prove that every positive entry is simple, meaning \(\ell=M\). This gives the radical conclusion. The maximum \(w_j\) through time \(j\) has mass at least \(m 2^j\) with \(m=2(1-1/\lambda)=18/29\), as before, and is the maximum at time \(j\) itself. Once simplicity is known, one may take \(\lambda\) arbitrarily close to \(\beta\) in this maximum estimate to obtain the second conclusion of (10). The simple maximum is the largest prime in the approximants for all sufficiently large centers, by the strict separation from the next mass and the negligible omitted mass.

Any entry \(r\) between successive maxima \(w_j,w_{j+1}\) satisfies \(\ell_r\ge(\lambda+1)m 2^j/2\) by (7), even if \(w_j\) is repeated. If \(r\) were repeated then
\[
 w_{j+1}\ge (3\lambda+1)\ell_r/2
 \ge (3\lambda+1)(\lambda+1)m 2^j/4>2^{j+1}.
\]
Moreover \(r\) cannot come from time \(j+1\) because \(w_{j+1}+M_r\ge(\lambda+5)m 2^j/2>2^{j+1}\). Thus every nonmaximum is simple and comes from time at least \(j+2\) in this gap.

Suppose some maximum were repeated. Translate and rescale so it is \(w_1\), with \(\ell(w_1)\le1\). Sort the entries from times \(0,-1,-2,\ldots\) only, by decreasing mass. They have total 2. Label each entry by the nonnegative integer \(k\) if from time \(-k\). First appearances of the labels have to be \(0,1,2,\ldots\), since they are the strictly decreasing maxima. If \(k\) is the largest label seen so far, the next label can be \(k+1\) or one of \(0,\ldots,k-1\). Indeed a repeated label \(k\) at this position would have its extra mass between the maxima at times \(-k-1,-k\), which we just excluded. Thus any prefix of length at least two begins with \(0,1\).

For a proposed prefix of length \(n\) write its masses and base logs as \(x_j,y_j\), \(0\le j<n\). All variables lie in \([0,1]\). They obey the following rational linear inequalities.
* \(y_j\le x_j\), with equality for a label already seen.
* \(49x_j+9y_j\le40y_{j-1}\), taking \(y_{-1}=1\). This is (7) in decreasing order.
* For each label \(k\), the sum of its displayed masses is at most \(2^{-k}\) and its first mass is at least \((18/29)2^{-k}\).
* \(9(2-\sum_j x_j)\le20 y_{n-1}\), by the sum inequality of (7) for the unseen tail.

[The exact certificate](experiments/ratchet_certificate.py) rules out every prefix by length 27. Beginning with \(0,1\), it extends each surviving word by every permitted next label. For a rejection, the code multiplies these rows by nonnegative **integers**, adds them to give \(A\cdot(x,y)\le B\), and checks \(\sum_l\min(A_l,0)>B\) by integer arithmetic. That contradicts the box constraint. SciPy only suggests the multipliers. A failure to obtain or validate them retains the prefix. The run rejected 3115 prefixes, with 4, 2, 0 survivors at lengths 25, 26, 27. This excludes the supposed repeated maximum and proves (10) by the same compactness and exceptional-count argument as before. \(\square\)

## 5. Independent square classes in every late window, with no rise hypothesis

This section is elementary. It uses neither §1 nor any restriction on rises, cancellations or numerator growth. For \(i\ge1\) define
\[
 h_i=a_{i-1}g_{i-1}a_i d_i,\qquad K_i=a_{i-1}g_{i-1}b_i .
\]
Independence of square classes means that no nonempty subproduct is a square in \(\mathbb Q\). Equivalently their vectors of prime valuations modulo 2 are linearly independent over \(\mathbb F_2\).

**Theorem.** Put \(R=2\max_{n\le i\le n+m}\{1,r_i,a_i g_i\}\). Whenever
\[
 b_n>(32R)^{2^{m+1}}, \tag{11}
\]
the \(m+1\) square classes
\[
 K_{n+1},\ h_{n+1},\ h_{n+2},\ldots,h_{n+m} \tag{12}
\]
are independent. Equivalently \(K_{n+1},K_{n+2},\ldots,K_{n+m+1}\) are independent. In particular on **every** infinite trajectory one can take
\[
 m=n-\lceil\log_2 n\rceil-C
\]
for all sufficiently large \(n\) with a constant \(C\) depending only on the tail. Indeed \(\log b_n\sim\kappa2^n\) and \(\log(32R)=O(n)\) for \(m\le n\). The loss \(\lceil\log_2 n\rceil+C\) can be reduced to \(\lceil\log_2\log(n+2)\rceil+C\) at polynomially bounded numerator growth, and to \(C\) at bounded height.

**A square test at large integer inputs.** Let \(P\in\mathbb Z[X]\) be monic, squarefree and of degree \(2e\ge2\), with all complex roots \(\rho\) of modulus at most \(R\ge1\). We claim \(P(x)\) is never a square at an integer \(x>(32R)^{2e}\). Expand
\[
 F(z)=\prod_\rho (1-\rho z)^{1/2}=\sum_{k\ge0} s_k z^k,\qquad F(0)=1.
\]
Then \(4^k s_k\in\mathbb Z\), by expanding the square root of the integral polynomial \(z^{2e}P(1/z)\) at its constant term 1. In fact \(4^j\binom{1/2}j\) for \(j\ge1\) is twice a signed Catalan number. On \(|z|=(2R)^{-1}\) one has \(|F(z)|\le(3/2)^e\), so \(|s_k|\le2^e(2R)^k\). Put \(A(X)=\sum_{k=0}^e s_k X^{e-k}\). At the stated \(x\), the positive square root equals \(x^e F(1/x)\) and
\[
 |\sqrt{P(x)}-A(x)|\le (4R)^{e+1}/x<4^{-e}.
\]
If \(P(x)\) were a square then \(A(x)=\sqrt{P(x)}\), since \(4^e A(x)\) is integral. But \(16^e(P-A^2)\) is a nonzero integral polynomial by squarefreeness. Every coefficient has magnitude at most
\[
 16^e\big((2R)^{2e}+(e+1)(4R)^{2e}\big)\le(32R)^{2e}.
\]
Its nonzero integer roots divide its lowest nonzero coefficient, a contradiction.

**Application.** Use the cleared polynomials from [Round 2, §3](repo-latest/docs/THEORY_REPORT_R2.md#3-a-use-of-moving-divisors-that-survives-changing-symbols), starting at \(n\). Thus \(U_0=X,\ c_0=1\) and
\[
 V_j=U_j+r_{n+j} c_j,\qquad U_{j+1}=U_jV_j,\qquad
 c_{j+1}=a_{n+j}g_{n+j} c_j^2 .
\]
The monic polynomial \(U_{m+1}=U_1 V_1\cdots V_m\) has simple roots by the critical-value argument there. That algebraic fact is independent of the radical theorem in the same section. In detail the critical value \(-r_i^2/(4a_i g_i)\) has negative valuation at any prime dividing \(a_i>1\), persisting at all later steps, so it cannot reach zero. The roots all have modulus at most \(R\), since for \(|z|>R\), every map \(z\mapsto z(z+r_i)/(a_i g_i)\) strictly increases the modulus.

Each nonempty subproduct of \(U_1,V_1,\ldots,V_m\) is therefore monic and squarefree of positive even degree at most \(2^{m+1}\). By (11) and the square test its value at \(b_n\) is a nonsquare. These values have precisely the square classes claimed, since
\[
 U_1(b_n)=K_{n+1},\qquad
 V_j(b_n)=c_j a_{n+j}d_{n+j}=c_{j-1}^2 h_{n+j}\quad (j\ge1).
\]
Finally \(K_{i+1}/K_i=h_i/(a_{i-1}g_{i-1})^2\), proving the equivalent formulation. \(\square\)

The same classes are independent modulo \(2^k\)-th powers for every \(k\ge1\), meaning a subproduct with integer exponents is a \(2^k\)-th power only when every exponent is divisible by \(2^k\). Indeed if the exponents do not have that divisibility, remove their largest common power of two by taking positive rational roots. The remaining relation modulo squares would be nontrivial.

### Consequences for prime factors

For a positive integer \(u\) write \(\operatorname{sf}(u)=\prod_{v_p(u)\ \mathrm{odd}}p\). The theorem bounds the number of \(h_i\) with \(\operatorname{sf}(h_i)\) supported by any fixed or moving finite \(S\) by \(|S|\) per window. Even when powers are very large this counts only primes to **odd** exponent. In particular the product of all \(\operatorname{sf}(h_i)\) over an admissible window is at least \((m+1)!\), since their union of prime supports has size at least \(m\).

Suppose now \(a_i=O(1+i)\), including any fixed rise cap, and fix a horizon \(N\). Write \(Y=C_1(N+1)\) sufficiently large that \(Y\) exceeds \(b_0\) and all numerators and cancellations through that horizon. Then
\[
 \#\{1\le i\le N:\operatorname{sf}(d_i)\text{ supported on primes }\le Y\}
      =O(N/\log N). \tag{13}
\]
Indeed use the dyadic blocks \((n,2n]\) with \(n\) powers of two, truncating the last at \(N\). In each sufficiently late block omit its final \(O(\log n)\) positions to apply (12). If all primes to odd exponent in \(d_i\) are below \(\sqrt N\), the corresponding \(h_i\) belongs to the square classes supported on primes up to \(\max(\sqrt N,C_2(n+1))\), with \(C_2\) large enough to cover all local numerators and cancellations. This costs at most \(\pi(\sqrt N)+O(n/\log n)\) dimensions per block, giving \(O(N/\log N)\) positions in total. Every remaining counted index has a prime in \((\sqrt N,Y]\) dividing \(d_i\). All first uses cost at most \(\pi(Y)\), and each later use costs \(\frac12\log N\) in the log cancellation budget. Indeed for any \(p\) the number of labels through \(N\) divisible by \(p\) is at most \(1+v_p(G_{N+1})\), by the product identity and the valuation upper envelope. Now \(\log G_{N+1}=O(N)\), proving (13).

The other \(N-O(N/\log N)\) labels have distinct odd-exponent primes above \(Y\), absent from all other labels and from \(b_0\), and still to odd exponent in \(b_{N+1}\). Thus the labels themselves span dimension \(N-O(N/\log N)\) modulo squares. At bounded height the same argument with a fixed cutoff above all \(a_i,g_i,b_0\) gives dimension \(N-O(\log N)\), since the exceptional count is bounded by a constant per block. The following section sharpens this conclusion using an external theorem.

## 6. A lower bound on the squarefree kernel at subexponential heights

**Theorem.** Along any indices \(i\) for which \(\log(2+a_{i-2}+a_{i-1}+a_i)=o(i)\),
\[
 \log\operatorname{sf}(d_i),\quad
 \log\operatorname{sf}(h_i),\quad
 \log\operatorname{sf}(b_i),\quad
 \log\operatorname{sf}(K_i)
 \quad\text{are each at least}\quad
 \left(\frac{\log 2}{12800}-o(1)\right)i . \tag{14}
\]
In particular, for a trajectory with \(\log a_i=o(i)\), all but \(O(\log N)\) labels through \(N\) have a prime to odd exponent absent from \(b_0\) and all earlier labels. Their square classes span dimension \(N-O(\log N)\). For eventual rises at most three the conclusion holds at **every sufficiently late index**, even without a bound on \(g_i\).

**Proof of (14).** The input is [Bérczes, Evertse and Győry, Effective results for hyper- and superelliptic equations over number fields, Theorem 2.2, formula (2.6)](https://arxiv.org/pdf/1301.7168#page=4). For \(\mathbb Q\) with the archimedean place only, a squarefree integral polynomial \(f\) of degree \(q\ge3\), and \(f(x)=B y^2\) with \(B,x,y\) positive integers and \(x>1\), their estimate gives
\[
 \log\log x\le212 q^4\log(4q)
 +50q^4\max\{\log B,\log\|f\|_\infty\}, \tag{15}
\]
where the norm is the largest absolute coefficient.

Start the cleared recursion of §5 at \(n=i-2\) and take \(f=V_2\) or \(f=U_2\). Both are monic squarefree quartics. Their coefficients have log height \(o(i)\) by the fixed-length recursion, since \(r_j<2a_j,\ g_j<a_j\). At \(x=b_{i-2}\) the left side of (15) is \(i\log 2+O(1)\). Take \(B=\operatorname{sf}(f(x))\). Because \(V_2(x)=c_1^2 h_i\) and \(U_2(x)=c_1^2 K_i\), this gives (14) for \(h_i,K_i\). Removing factors of log size \(o(i)\) changes the log of the squarefree kernel by at most \(o(i)\), proving the other two estimates.

More generally for any nonempty subset \(I\subseteq\{2,\ldots,m\}\), take \(f=\prod_{j\in I}V_j\) starting at \(n\). The same lower bound holds for the log squarefree kernel of \(\prod_{j\in I} h_{n+j}\) with leading term \(n\log 2/(50q^4)\), \(q=\sum_{j\in I}2^j\), whenever \(q^5\log(2R)=o(n)\) with \(R\) from §5. Indeed \(\log\|f\|_\infty\le q\log(1+R)\), and \(q^4\log(4q)=o(n)\). The error is \(o(n/q^4)\), uniformly for this growth condition. The bound also holds for \(\prod_{j\in I}d_{n+j}\), since the removed factors have total log size \(O(q\log(2R))\). At polynomial numerator growth this covers all subproducts in windows of length \(c\log_2 n\) with any fixed \(0<c<1/5\). The squarefree kernel is the smallest positive integer multiplier making a positive integer a square, so it also bounds the multiplier needed to obtain a \(2^k\)-th power for any \(k\ge1\).

**Fresh primes for subexponential numerator growth.** For each prime, the sum of the indicators of its uses in labels after its first source, including \(b_0\) as a possible first source, is at most \(v_p(G_{N+1})\) through step \(N\). Indeed the sum of all source valuations less their largest is at most this budget, and at least the number of positive valuations less one. If \(d_i\) has no fresh prime to odd exponent, all of \(\log\operatorname{sf}(d_i)\) can therefore be charged to \(\log G_{N+1}\). On \((n,2n]\) these charges each cost \(\gg n\) by (14), whereas \(\log G_{2n+1}=O(n)\). This gives \(O(1)\) such labels per dyadic block, proving the count. Choosing a fresh odd-exponent prime at every other label gives linear independence for the selected labels by considering the last term of any proposed relation.

**Removing all late exceptions at rise cap three.** Bounded numerators are immediate from (14) since the small primes then have bounded total log in a squarefree kernel. For unbounded numerators use \(Y=C(i+1)\) with \(C\) fixed and sufficiently large to dominate \(b_0\) and all numerators and cancellations through \(i+1\). We claim
\[
 \sum_{p\mid d_i,\ p\le Y}\log p=o(i). \tag{16}
\]
For fixed \(\epsilon>0\), primes below \(\epsilon i\) cost \(O(\epsilon i)\) by the elementary Chebyshev estimate. Of the remaining primes, those dividing \(g_i\) cost \(O(\log i)\). The others enter \(b_{i+1}\). We show there are \(O_{\epsilon,C}(1)\) of them.

Suppose \(p<q\) among those primes, with \(2<q-p<\delta i\) for a sufficiently small fixed \(\delta>0\). The [short two-prime obstruction](repo-latest/docs/THEORY_REPORT.md#4-a-sharper-theorem-for-rises-at-most-three) constructs \(z\le pq\) such that \(z,z+u\) are positive multiples of the two primes in some order, \(u\in\{1,2\}\). This construction of \(z\) uses only the primes. We check that \(z>a_{i+1}\) even when \(p\le a_{i+1}\). Otherwise \(|kp-lq|\le2\) for positive \(k,l\le 3(C+1)/\epsilon\), forcing \(k=l\) because \(|k-l|p\le2+l(q-p)<p\) for sufficiently small \(\delta\). But \(q-p>2\).

Now \(z\le pq<2p^2\) if \(\delta<\epsilon\). The first-loss contradiction in [the proof of (G8)](repo-latest/docs/R2_GROWTH.md#4-an-unconditional-restriction-from-the-numerator-after-the-loss) with exponent one applies. Its two uses of a small starting numerator are that the obstruction lies above the starting point and that the starting point is below \(p^2/2\). We just verified the first and the second follows from \(a_{i+1}=O(i)\), \(p\ge\epsilon i\). In particular a first loss costs exactly \(p^2\), leaves a numerator below 4, and the forced three in the denominator rules out either possibility 2 or 3. Thus no such pair exists. Partitioning \([\epsilon i,Y]\) into boundedly many intervals of length below \(\delta i\), each contains at most two of these odd primes. Letting \(\epsilon\) decrease proves (16).

By (14) and (16), every late \(d_i\) has an odd-exponent prime above \(Y\), necessarily absent from every earlier source since no earlier cancellation could remove it. In fact if \(L_i^{\rm odd}\) is the largest log of a prime to odd exponent in \(d_i\), then (G8) gives
\[
 L_i^{\rm odd}\ \ge\ \left(\frac{\log 2}{80}-o(1)\right)\sqrt i ,
\]
by summing the log masses at primes above \(Y\) with gap at least \(\log 2\) and comparing with (14). This estimate concerns odd exponents specifically. \(\square\)
