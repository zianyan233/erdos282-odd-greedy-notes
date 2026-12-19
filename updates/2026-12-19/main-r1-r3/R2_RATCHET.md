# A product bound for close prime pairs on an unbounded trajectory

**Status.** The results here treat rises of at most three, with arbitrary cancellations unless a bound is explicitly imposed. [R2Upstream.lean](proofs/R2Upstream.lean) verifies the unconditional product estimate (1)–(2) for the actual upstream remainder at any cut \(n\ge6\) under the stated hypotheses. Its theorem `OddGreedy.Budget.upstream_bounds` gives \(R^{2m-1}\le a_n^m\) at the cutoff \(14^m\) for any integer \(m\ge2\). The sublinear version and §§3–7 are paper results. I do not have a boundedness exponent above \(2/3\).

Use the positive fresh tail notation in [the step equations](repo-latest/docs/THEORY_REPORT.md#1-step-equations-and-two-ways-to-transport-information). Throughout, the numerators are **unbounded**, \(a_i\ge2\), \(a_{i+1}\le a_i+3\), and
\[
 a_i d_i=b_i+g_i a_{i+1},\qquad b_i d_i=g_i b_{i+1},
 \qquad g_i a_{i+1}<2a_i,\qquad g_i<a_i.
\]
Put \(D_i=\log d_i\sim\kappa 2^i\) with \(\kappa>0\), \(H_i=\max_{j\le i+1}a_j\), and \(S_Y=\{p\text{ prime}:5\le p\le Y\}\). For \(x>0\), \((x)_{S_Y}\) denotes its full part supported on \(S_Y\).

## 1. What one close pair gives

The [shifted obstruction](repo-latest/docs/THEORY_REPORT.md#4-a-sharper-theorem-for-rises-at-most-three) says that if \(3<p<q\) divide \(b_n\), then before or at the first crossing of a level in \((a_n,a_n+3pq]\) at least one prime must disappear. Indeed choose \(h\) with \(p\mid h,\ q\mid h+1,\ h\equiv1\bmod3\). If neither prime disappears, the only possible first landing is at \(h+2\) from \(h-1\), which violates adjacent coprimality. For positive exponents \(e_p,e_q\) present at the start, there must in particular be a first decrease below one of those exponents. Such a decrease at \(t\) costs at least
\[
 g_t\ge\min(p^{e_p+1},q^{e_q+1}),\qquad a_t<a_n+3pq .
\]
For \(a_n<p\) the earlier short obstruction even gives \(a_t<pq\).

Thus \(a_n<p\) and \(q\le p^{1+\delta}\) give \(g_t>a_t^{2/(2+\delta)}\) for simple powers. The exponent is strictly greater than \(2/3\) precisely when \(\delta<1\). This observation alone gives no such gain when \(1\le\delta<2\).

## 2. Removing all close pairs at one height

**Theorem 1.** Fix \(\epsilon>0\). There is an absolute cutoff \(Q=Q(\epsilon)\) such that, for every cut \(n\) and every divisor \(B\) of \(b_n\) supported on primes above \(Q\), one can write
\[
 B=R E V,\qquad R\le a_n^{1/2+\epsilon},
 \qquad E=1\ \text{or a single prime},                       \tag{1}
\]
and any two distinct primes \(p<q\) of \(V\) satisfy
\[
 q>2p^{v_p(V)}.                                             \tag{2}
\]
The factors may have common primes. In particular \(R\) is charged even for partial reductions of exponents.

**Proof.** For each prime of \(B\) keep a nonnegative exponent \(e_p\), initially its exact exponent in \(B\). Ignore zero exponents. Say that \(p<q\) conflict when \(q\le 2p^{e_p}\). If a prime is in no conflict, freeze its exponent forever. There can be no later conflict with a frozen exponent, since all exponents only decrease. It is immaterial if the physical denominator later loses such a power. Each remaining active exponent must be represented in the physical denominator at the time we are considering.

Suppose a conflict remains at a current time with numerator \(A\). Take the least price
\[
 D=\min_{\text{active }p}p^{e_p+1}
\]
and choose an incident conflicting pair \(p<q\). Then \(pq\le 2D\), since \(pq\le 2p^{e_p+1}\) and \(pq<q^{e_q+1}\). Follow the trajectory until the first step \(t\) decreasing a denominator valuation below any active exponent. By §1 this occurs at \(a_t<A+6D\). Update the active exponents by \(e'_p=\min(e_p,v_p(b_{t+1}))\). Write
\[
 C_t=\prod_{e'_p<e_p}p^{e_p-e'_p}.
\]
At a decrease the input valuations of the denominator and the label must be equal and at least \(e_p\), by the local valuation law. Thus \(p^{2e_p-e'_p}\mid g_t\). It follows that \(g_t\ge D\) and \(C_t^2\mid g_t\).

If \(A\ge D\), the new numerator satisfies
\[
 A'=a_{t+1}<14 A/g_t .
\]
Take \(Q\) so large that \(1/2\le (1/2+\epsilon)(1-\log14/\log g_t)\) whenever \(g_t>Q^2\). Then \(C_t\le(A/A')^{1/2+\epsilon}\). Include \(C_t\) in \(R\), move to the new time, and repeat with the updated exponents. The bound for \(R\) telescopes.

If \(A<D\), we have \(A'<14,\ g_t<7D\). At least one active prime lost an exponent. Its initial price is at least \(D\), so a second loss or a decrement larger than one would give \(g_t\ge DQ\). Hence \(C_t\) is a single prime, which goes in \(E\). All still active powers are now in a denominator with numerator below 14. By [the two-prime inequality (G8)](repo-latest/docs/R2_GROWTH.md#4-an-unconditional-restriction-from-the-numerator-after-the-loss) there is no conflict among them, taking \(Q>14\) above the absolute cutoff of that inequality. The frozen exponents are compatible with them as observed above. This terminates the procedure. In all cases there are only finitely many decrements. The final exponents give \(V\). \(\square\)

### Sublinear cancellation

Assume in addition \(g_i\le C a_i^\alpha\), \(2/3\le\alpha<1\), increasing \(C\) to cover small heights. Put \(\beta=2/\alpha-1\) and fix \(1<\lambda<\beta\). The same theorem holds with **no \(E\)** and the following replacement for (2). Order the positive exponents of \(V\) by increasing price \(p^{e_p+1}\), and write
\[
 \ell_p=\log p,\quad M_p=e_p\ell_p,\quad W_p=M_p+\ell_p .
\]
For each ordered pair \(p\) before \(q\),
\[
 \ell_q\ge M_p+\tfrac{\lambda-1}{2}W_p,\qquad
 (\lambda-1)\sum_{p\text{ before }q} M_p\le\ell_q.             \tag{3}
\]

To prove this, declare a conflict when \(pq<\min(p^{e_p+1},q^{e_q+1})^{(\lambda+1)/2}\). Again this condition cannot be created by decreasing exponents. At the first active loss the previous argument gives
\[
 (D/C)^{1/\alpha}\le a_t<A+3D^{(\lambda+1)/2}.
\]
Since \((\lambda+1)/2<1/\alpha\), the last summand is at most half the left side for large \(Q\). Thus \(a_t<2A\), and the estimate for \(R\) works at every iteration with \(4\) in place of \(14\). In the final list the absence of conflicts gives the first inequality of (3), in particular strictly increasing base logs. For the second, write \(\Delta_p=(M_p-\ell_p)/2\). Then
\[
 \frac{W_q-W_p}{2}
 \ge(\lambda-1)M_p+(2-\lambda)\Delta_p+\Delta_q.
\]
Telescope over consecutive entries, keeping the final \(\Delta_q\). This proves (3).

For example for simple prime divisors at one cut, any subcollection whose pairs all satisfy \(p<q<p^\lambda\) has product, after omitting at most one member, at most \(a_n^{1/2+\epsilon}\) if all primes exceed the cutoff. Thus even many close pairs wholly below the current numerator have a collective price.


## 3. The logarithmic size of the entire small-prime part

**Theorem 2.** Let \(Z=\max(H_i,Y)\), \(L=\log Z\). For all \(Y\ge5\) and \(Z\to\infty\) one has
\[
\begin{aligned}
 \max_{p\in S_Y} v_p(b_{i+1})\log p
       &\le (1/\log 2+o(1))L^2,\\
 \log (b_{i+1})_{S_Y} &\le(3/(2\log 2)+o(1))L^2,\\
 \log (d_i)_{S_Y} &\le\frac{L^2+(\log H_i)^2/8}{\log 2}+o(L^2).                   \tag{4}
\end{aligned}
\]
The uniform leading coefficient in the last line is thus at most \(9/(8\log 2)\), improving to \(1/\log 2\) whenever \(\log H_i=o(L)\). If \(g_i=O(a_i^\alpha)\) with any fixed \(2/3\le\alpha<1\), all three bounds improve to \(O(L)\). Constants may depend on the starting tail and, for the improved bounds, on the cancellation hypothesis. There is no exceptional index. Since \(H_i\le a_0+3(i+1)\), one may always use \(Z=\max(Y,a_0+3(i+1))\). Replacing \(b_{i+1}\) by \(b_i\) also works.

This improves the earlier pointwise [bound (C2)](CROSSING.md#4-a-bound-for-growing-sets-at-each-individual-time) when both the cutoff and the previous maximum are comparable to a polynomial scale. Near a sudden large fall in the numerator the earlier estimate with \(a_i\) itself can be better.

**Proof.** We first record two elementary estimates. At any cut in the segment through \(i+1\), a power at a fixed prime \(p>3\) has log \(O_p(1)+L\). Indeed [the single-prime gain bound (C1)](CROSSING.md#2-a-prime-cannot-persist-through-arbitrary-gain) gives \(p^{e+1}<H_i+B_p\) for \(p^e\) present there. Thus finitely many fixed small primes other than 3 cost \(O(L)\).

At any such cut, consider the denominator part on primes in \([5,4Z]\). If the largest log of a power there is \(M_0\), Theorem 1 gives
\[
 \log (b_n)_{S_{4Z}}\le M_0+\frac{L^2}{2\log 2}+O(L).
                                                               \tag{5}
\]
Indeed \(R,E\) and the fixed primes cost \(O(L)\) in log. In the remaining ordered list the next base exceeds twice the entire preceding power. Except for the last power, the logs are therefore bounded in reverse order by \(L+\log4-j\log2\), \(j=1,2,\ldots\), while positive. This gives (5). The same proof works for any subset of primes in this range. Under the cancellation hypothesis the sum of logs before the last power is \(O(L)\) by (3).

**Bounding the largest power.** Consider \(p\in S_Y\) and \(M=v_p(b_{i+1})\log p\). It suffices to analyze any sequence on which \(M/L\to\infty\). Let \(k\) be the last index with \(D_k\le M-L\). Such an index exists for large \(Z\). The valuation envelope
\[
 b_{i+1}\mid\operatorname{lcm}(b_0,d_0,\ldots,d_i)
\]
and eventual strict increase of the choices give \(k<i\). We have \(k=O(\log M)\) and
\[
 D_k\ge(1/2-o(1))M,\qquad \sum_{j\le k}D_j=(2+o(1))D_k.
\]
No power in \(b_{k+1}\) exceeds \(\exp(M)/Z\), again by the envelope and the choice of \(k\). Any power \(q^f>Z\) in \(b_{k+1}\) remains at exactly the same exponent through \(i+1\) if \(f\) was the exact exponent at \(k+1\). A change would require a cancellation at least \(q^f\). In particular \(p\) cannot occur to a power exceeding \(Z\) at \(k+1\).

* No prime \(q>4Z\) occurs in \(b_{k+1}\). Such a prime would coexist with \(p^{v_p(b_{i+1})}\) at \(i+1\). Their first loss costs at least \(\min(p\exp M,q^2)\), whereas §1 places it below \(Z+3pq\). We have \(p\le Z,\ 4Z<q\le\exp(M)/Z\), so both candidate costs are too high.
* There is no power \(q^f>100Z^2\) with \(q>3\) in \(b_{k+1}\). Indeed \(q\ne p\), and both candidate costs at \(i+1\) would exceed \(Z+3pq\le Z+12Z^2\).

Consequently (5) gives
\[
 \log (b_{k+1})_{S_{4Z}}\le L^2/(2\log2)+O(L).
\]
On the other hand, \(b_{k+1}G_{k+1}=b_0\prod_{j\le k}d_j\) and \(\log G_{k+1}=O(k+1)\). The exponent at 3 in \(b_{k+1}\) costs at most \(D_k+O(1)\) in log by the envelope. There is no prime above \(4Z\), so
\[
 \log (b_{k+1})_{S_{4Z}}\ge (1-o(1))D_k\ge(1/2-o(1))M .    \tag{6}
\]
This proves the first inequality of (4). Under sublinear cancellation, (3) improves its upper comparison to \(O(L)\), contradicting \(M/L\to\infty\). Applying (5) at \(i+1\) now gives the asserted bounds on the denominator part.


**The whole label.** The linear bound for sublinear cancellation follows immediately from \(d_i\mid g_i b_{i+1}\). For the unconditional constant we keep track of the earlier mass in (6) at the same time as the other factors of the label.

It suffices to consider a sequence along which \(d_i\) contains a power of a prime \(p\in S_Y\) of log size \(\gg L^2\). Otherwise (5) applied to the divisor \(\gcd(d_i,b_{i+1})\) and \(d_i\mid g_i b_{i+1}\) already give an upper bound of \((1/(2\log 2)+o(1))L^2\). The huge power of \(p\) passes at its exact exponent to \(b_{i+1}\). Denote its log by \(M\). There cannot be a different power exceeding \(100Z^2\) at a different prime in \(S_{4Z}\) in this denominator, by the shifted barrier. Thus (5) at \(i+1\) gives an upper bound \(M+L^2/(2\log2)+O(L)\).

Return to the earlier denominator at \(k+1\) defined by this \(M\). Among the exact powers \(q^f\) in its \(S_{4Z}\)-part discard only those with \(q^{f+1}\le H_i\). The discarded powers have bases \(q\le\sqrt{H_i}\) and individual logs at most \(\log H_i\). Their log product is at most
\[
 \frac{(\log H_i)^2}{8\log2}+O(\log H_i),
\]
by the proof of (5) with the smaller base cutoff. Every retained power divides \(b_i\), since its first loss would cost more than \(H_i\). This is true even if the actual valuation increases. Write \(U\) for the product of these powers. Then
\[
 U (d_i)_{S_Y}\mid (g_i b_{i+1})_{S_{4Z}}
\]
by the step law. Using (6) and \(\log g_i=O(L)\) gives
\[
 \log(d_i)_{S_Y}\le L^2/(2\log 2)+(1/2+o(1))M+(\log H_i)^2/(8\log2)+O(L).
\]
The bound on \(M\) proves (4). \(\square\)


## 4. Fresh primes detecting powers

**Theorem 3.** Fix
\[
 0<\rho<\left(\frac{\log 2}{112\log 12+64\log3}\right)^{1/3}.
\]
For some \(c>0\), every sufficiently late \(i\) and every integer \(2\le m\le\rho i^{1/3}\) have a prime \(p\) absent from \(b_0,d_0,\ldots,d_{i-1}\) with
\[
 p\mid d_i,\qquad m\nmid v_p(d_i),\qquad \log p>c\sqrt i/m .       \tag{7}
\]
Different \(m\)'s may use different primes. Under the additional hypothesis \(g_i=O(a_i^\alpha)\) for some fixed \(\alpha<1\), there is a \(c'>0\) for which
\[
 \gcd\{v_p(d_i): p\mid d_i,\ \log p>c'i\}=1                        \tag{8}
\]
at every sufficiently late \(i\). All these primes are fresh. This gives a single cutoff after which the labels are independent modulo rational \(k\)-th powers for **every** \(k\ge2\).

**Proof.** Put \(U_m(D)=\sum_p(v_p(D)\bmod m)\log p\), where the remainders lie in \([0,m-1]\). Retaining these remainders in [the quadratic argument (P2)](POWERS.md#2-higher-powers-on-arbitrary-trajectories) gives, for \(m\ge3\),
\[
 i\log2-O(1)\le112m^3\log12+64m^2\bigl(\log(4a_{i-1})+U_m(d_i)\bigr).
\]
Indeed \(r_j=g_j a_{j+1}\) gives
\[
 f(X)=a_{i-1}X^2-r_{i-1}X+g_{i-1}r_i,\qquad f(d_{i-1})=r_{i-1}d_i.
\]
The discriminant is nonzero by \(\gcd(a_{i-1},r_{i-1})=1\) and \(a_{i-1}>1\). The coefficients and \(r_{i-1}\) are bounded by \(4a_{i-1}\). Apply [Bérczes, Evertse and Győry, Theorem 2.1](https://arxiv.org/pdf/1301.7168#page=4) over the rationals, with only the infinite place, and multiplier \(r_{i-1}\exp(U_m(d_i))\). For \(m=2\), [the normalized quartic bound (S1)](SOURCE.md#normalized-quartics-and-an-unrestricted-deficit-bound) from their Theorem 2.2 gives \(U_2(d_i)\ge(\log 2/12800)i-O(\log i)\).

In the indicated range \(m^2\log(4a_{i-1})=o(i)\) uniformly. The choice of \(\rho\) therefore gives an \(\eta>0\) such that
\[
 U_m(d_i)-(m-1)\log3\ge \eta i/m^2.
\]
Take \(Y=\exp(c\sqrt i/m)\). We have \(Y>H_i\) uniformly at late indices. By (4), the entire log contribution of \(5\le p\le Y\) is at most \(O(c^2 i/m^2)\). Choose \(c\) small enough to make this less than \(\eta i/m^2\). The exponent at 3 contributes at most \((m-1)\log3\) to \(U_m\), and the label is odd. This proves existence in (7). Since \(p>H_i\), every occurrence at an earlier source would force \(p\mid g_j\) for some \(j\le i\), which is impossible.

Under sublinear cancellation replace \(Y\) by \(\exp(c i/m^2)\) using the linear estimate in §3. The same conclusion holds with this larger cutoff. Moreover for any prime \(p>H_i\) in \(d_i\), taking \(Y=p\) in the linear estimate gives \(v_p(d_i)\le K\) for a fixed integer \(K\ge2\). Apply the stronger version of (7) with all \(m=2,\ldots,K\). All their witnesses lie above \(\exp(c i/K^2)\). A common divisor greater than one of all exponents there would be some \(m\le K\), impossible. This proves (8). In a relation \(\prod d_j^{e_j}\in(\mathbb Q^\times)^k\), take the last \(i\) with \(k\nmid e_i\). Every fresh prime at \(i\) must have valuation in \(d_i\) divisible by \(k/\gcd(k,e_i)>1\), contradicting (8). \(\square\)

The range and size of the witnesses in (7) improve [the earlier (P4)](POWERS.md#simultaneous-consequences-for-a-rise-cap-of-three). The unconditional statement also gives independence of the tail starting at \(n\) for all \(k\) whose prime divisors are at most \(\rho n^{1/3}\), using a prime divisor of \(k/\gcd(k,e_i)\) in the same argument.


## 5. A polynomial bound for the cofactor apart from 3 and at most one other prime

Write \(P_i=P^+(d_i)\), \(L_i=\log P_i\). Assume \(g_i=O(a_i^\alpha)\) and
\[
 2/3\le\alpha<\frac{16}{9+\sqrt{129}},\qquad
 \beta=2/\alpha-1>\beta_0=\frac{1+\sqrt{129}}{8}.
\]
The following consequence uses [the all-index estimate (9) and its proof](RAT_CHANGES.md#3-an-isolated-power-of-three-and-the-neighboring-prime-factors), including its Baker–Wüstholz input. The small-prime estimate from §3 above is elementary.

**Theorem 4.** For every sufficiently late \(i\),
\[
 d_i=3^{v_3(d_i)} P_i Q_i u_i,\qquad
 \log u_i=O(\log H_i),\qquad
 Q_i=1\ \text{or a prime smaller than }P_i.                  \tag{9}
\]
Here \(P_i\) and every nontrivial \(Q_i\) have exponent one in \(d_i\). In particular
\[
 0\le
 \log\frac{d_i}{\operatorname{rad}(d_i)}
       -\max(v_3(d_i)-1,0)\log3
 \ll\log H_i .
\]
If \(\beta>\sqrt[3]4\), we may take \(Q_i=1\) at every late index. In the full range of the theorem we may take \(Q_i=1\) except at \(O(1+\log^* N)\) indices through \(N\). For a common cutoff \(H_N^K\) with \(K\) sufficiently large, among **all** labels through \(N\), at most one has a prime other than \(P_i\) above the cutoff. This stronger common-cutoff assertion concerns sufficiently large \(N\).

**Proof.** Fix \(\beta_0<\lambda<\beta\), taking \(\lambda>\sqrt[3]4\) if possible. By the cited all-index estimate, for large \(j\) the leading prime is simple, and
\[
 (\beta/2-o(1))D_j\le L_j\le D_j,\qquad
 \beta-o(1)\le \frac{L_{j+1}}{L_j}\le \frac{4}{\beta}+o(1).
\]
We need one further implication from the proof of that estimate. For some \(\tau>0\), all large \(j\) satisfy
\[
 L_{j+1}/L_j\ge\lambda^2
 \quad\Longrightarrow\quad
 v_3(d_j)\log3\ge\tau D_j.                                 \tag{10}
\]
To see this, suppose a subsequence violates the implication with the fraction at 3 tending to zero. Center the limiting arrays there, using a parameter \(\lambda'\) strictly between \(\lambda\) and \(\beta\) in the cited proof. The ratio in question is 2 if there is no exceptional offset with a positive fraction at 3. With such an offset, the ratio can exceed 2 only immediately after it or immediately after the possible later split. The former would put the exceptional offset at the center, excluded by assumption. The latter ratio is at most
\[
 \frac{2}{1-1/(4\lambda')}<\lambda'^2.
\]
For the needed strict bound by \(\lambda^2\) use \(2/(1-1/(4\lambda'))\le2/(1-1/(4\lambda))<\lambda^2\), since \(\lambda>\beta_0\). This proves (10).

Use a common horizon \(N\) and \(H=H_N\to\infty\). Every prime exceeding \(H\) in any label through \(N\) is fresh, persists to \(b_{N+1}\), and cannot occur in two labels. By §1 any two such primes \(p<q\) satisfy \(q\ge p^\lambda\) for large \(H\), since their first loss has
\[
 p^2\le g_t\le C(H+3pq)^\alpha .
\]
Let \(J\) be the first index with \(P_J>H\). For large \(N\), \(J\) exists, tends to infinity, and \(L_J\le (4/\beta+o(1))\log H\). All leading primes from \(J\) through \(N\) are strictly increasing.

Take \(K>\max(4,3/\tau)\). Any prime \(q>H^K\) in a label through \(N\) other than the leader of that label must fit strictly between \(P_j\) and \(P_{j+1}\) for some \(J\le j<N\). Such an insertion requires \(L_{j+1}/L_j\ge\lambda^2\). There cannot be two insertions in one gap since \(\lambda^3>4/\beta\). If \(q\) occurred to exponent at least two, the pair \(q^2,P_{j+1}\) would cost at least \(q^3\), as \(P_{j+1}^2\ge q^{2\lambda}>q^3\). Then
\[
 \log P_{j+1}\ge \frac{3\lambda+1}{2}\log q,\qquad
 \frac{L_{j+1}}{L_j}\ge\frac{\lambda(3\lambda+1)}{2}>
 \frac4\beta ,
\]
contrary to the uniform upper bound for large \(j\).

When \(\lambda>\sqrt[3]4\) even a single insertion is impossible since \(\lambda^2>4/\beta\). Otherwise (10) gives \(v_3(d_j)\log3\ge\tau D_j>\log H\), using \(3D_j>D_{j+1}>\log q>K\log H\). There is at most one such \(j\) through \(N\) by the one-occurrence law at 3. This proves the common-cutoff claim.

For each \(i\) use \(N=i\), taking \(Q_i=q\) if an extra prime \(q>H_i^K\) occurs in that label and taking \(Q_i=1\) otherwise. Then \(u_i\) is supported on \(S_{H_i^K}\). The linear bound of Theorem 2 proves (9). To count the exceptions assign each such \(i\) to the gap \(j\) it used. If a later \(i'\) were assigned the same gap then \(P_j>H_{i'}\), so the earlier prime \(q>P_j\) still persists, precluding its reuse or a second insertion in that gap. The assignment is injective. Each assigned \(j\) has \(v_3(d_j)\log3\ge\tau D_j\), so [the one-prime sparsity estimate](SOURCE.md#lean-results) gives the stated count. \(\square\)

Thus even at a time with an oversized 3-part, all repeated powers away from 3 together have logarithmic excess \(O(\log H_i)\). The possibility that every late large-prime pair has logarithms in ratio \(2+o(1)\) remains. A polynomial cofactor does not rule it out.


## 6. Two more forbidden distances improve the separation of powers

**Theorem 5.** Assume only unboundedness and rises at most three. At a cut \(n\) suppose \(a_n<P<Q\) with \(P,Q\) prime, \(P^h Q\mid b_n\), \(h\ge1\), and \(P\) sufficiently large. Put \(\delta=Q-2P^h\). Then
\[
 \boxed{\quad \delta>\frac{4(Q-1)}{P},\qquad
              \delta^2>4(1-1/P)Q .\quad}                      \tag{11}
\]
This sharpens [the earlier (G8)](repo-latest/docs/R2_GROWTH.md#4-an-unconditional-restriction-from-the-numerator-after-the-loss). For \(h>2\), the first lower bound grows faster than the square-root bound.

**Proof.** Write \(B=P^{h+1}\). We use the first-loss argument of (G8). A decrease in either tracked exponent strictly before or at the first crossing of \(2B+1\) is impossible. At any such first decrease the input cannot equal \(2B\), a multiple of \(P\), so it is strictly below \(2B\). Indeed \(Q>2P^h\) by (G8), so \(Q^2>2B\). A loss at \(P\) there requires \(g_t=B\) and \(a_{t+1}<4\). The last stretch above \(B/2\) prior to the loss forces \(3\mid b_{t+1}\), which excludes both 2 and 3 as in (G8).

Here is a useful local consequence. For any integer \(z\) with \(z\sim 2B\) and \(z\le2B+1\), up to and including the first crossing of \(z\), the multiples of \(P,Q\) are forbidden. For the final stages before that crossing the multiples of 3 are forbidden too. To see this, take the final stretch above \(z/2\) through the crossing. It starts at most at \(z/2+3\) and has \(g<4\) on the steps through the crossing. No prime disappears since that would cost at least 9. Choose, as in (G8), a level \(3z/4+O(P)\) divisible by \(P\), congruent to 1 modulo 3 and to 2 modulo 5. Its first crossing in the stretch is forced to be two successive rises by three ending one above that level. Hence \(3\mid b\) from then on.

Consider two forbidden levels \(w,w+m\), one a multiple of \(P\), the other of \(Q\), with \(w\equiv m\bmod3\) and \(w\sim2B\). We claim
\[
 m=4\ \Longrightarrow\ w+2>2B+1,\qquad
 m=5\ \Longrightarrow\ w+4>2B+1.                              \tag{12}
\]
Otherwise take the corresponding first crossing at \(z=w+2\) or \(z=w+4\). All steps in the following argument are within bounded distance of \(z\) in height, since the jumps up are at most three and all inputs before the first crossing are below \(z\). Hence the three forbidden divisibilities apply, and \(g=1\) on the steps used.

* For \(m=4\) the only possible landing is \(w+3\), since \(w+2\) is a multiple of 3 and \(w+4\) is forbidden. This requires a jump of three from the forbidden \(w\).
* For \(m=5\) the only landing is \(w+6\), from \(w+3\). Its predecessor must be \(w+2\), since \(w\) is forbidden. The previous jump into \(w+2\) is either \(3\) or \(-1\), since \(w+1\) is a multiple of 3. Thus the three jumps are \(u,1,3\), with \(u\equiv3\bmod4\). At one of the middle heights \(w+2,w+3\), the height is even, so the adjacent jumps must agree modulo 4 by [the two-step identity](CROSSING.md#2-a-prime-cannot-persist-through-arbitrary-gain). This is impossible.

For the arithmetic, take the two CRT representatives \(X,Y\) of (G8), so \(P\mid X,\ Q\mid X+1,\ X\equiv1\bmod3\), \(Y=3PQ-1-X\), and \(Z=\min(X,Y)\). It suffices to handle \(\delta/Q=o(1)\), since a counterexample to either bound along \(P\to\infty\) must have this property. By (G8),
\[
 -P\delta < Z-PQ < P\delta/2 .
\]
In particular \(Z\sim PQ\sim 2B\). If \(Z<PQ\), use \(m=4\) at \(w=4Z-3PQ\). If \(Z>PQ\), use \(m=5\) at \(w=6PQ-5Z-5\), reversing the order of the primes. These choices have exactly the congruences of (12), and \(Z=PQ\) is impossible. With \(d=|Z-PQ|\), (12) gives respectively
\[
 4d<P\delta+1,\qquad 5d<P\delta-2.                            \tag{13}
\]
In either case \(4d<P\delta\), using oddness of \(P\delta\).

Now \(d=kQ\) or \(kQ\pm1\) with \(k\ge1\), since either \(Z\) or \(Z+1\) is a multiple of \(Q\), and \(d=0,1\) is impossible by the two prime congruences. Hence \(d\ge Q-1\), proving the first bound of (11). In every case \(k\delta\equiv\pm1\bmod P\), since \(Q\equiv\delta\bmod P\). As \(\delta>1\), this implies \(k\delta\ge P-1\), which when \(d\ge kQ\) gives \(P\delta^2>4d\delta\ge4(P-1)Q\). In the case \(d=kQ-1\) we even have \(k\delta\ge P+1\), because \(P\mid kQ-1\). Then \(P\delta^2>4(P+1)Q-4\delta>4(P-1)Q\). This proves (11). \(\square\)

## 7. Forced runs of composite choices at the critical exponent

**Theorem 6.** Suppose \(g_i\le C a_i^{2/3}\) with any fixed \(C\ge1\), and put \(D=C^{3/2}\). Continue to assume unboundedness and rises at most three. Then at arbitrarily high steps \(t\) there is a run of consecutive **composite** labels ending at \(d_t\), of length at least
\[
 \log_2\log a_t-O_C(1).
\]
All but \(O_C(1)\) labels in that run have cancellation one and contain distinct cofactor primes greater than \(4D\) that were absent from the respective input denominators and persist into \(b_{t+1}\). Earlier occurrences followed by erasure are allowed. There are also arbitrarily long consecutive runs of prime labels. In particular, a uniform bound on the number of successive composite labels suffices for boundedness at the critical exponent for **any** constant \(C\). The proof is elementary.

**Choosing two pairs.** Let \(T\) be the first crossing of an arbitrarily high level \(H\). Use the final stretch above \(H/2\) through this crossing, of length \(l\gg H\). On its steps \(g<5\), so no prime disappears. The total downward variation is at most \(3l\) and each \(g>1\) causes a decrease exceeding \(H/6\), so \(O(l/H)\) steps have \(g>1\). Apply [the uniform estimate (6)](repo-latest/docs/THEORY_REPORT.md#31-a-uniform-estimate-independent-of-how-late-the-horizon-is) at horizon \(T\) with cutoff \(2H\). It removes only \(O(\pi(2H)+\log H)=o(H)\) indices. Among the regular steps with \(g=1\), each composite label introduces a prime \(\le2H\) that persists to the horizon. There are at most \(\pi(2H)\) such steps. Thus only \(o(l)\) labels in this stretch are composite, already proving the claim about prime runs.

At least \(l/4\) steps are rises since every descent is by at least one. Hence two rise indices at bounded distance have their own and their next labels prime, all before \(T\). Indeed there are at least \(l/4-o(l)\) such indices. Write these pairs in chronological order as \(p_1,q_1\) and \(p_2,q_2\), allowing \(q_1=p_2\). The choice recurrence at a rise gives
\[
 H\ll p_1<p_2,\qquad p_r<q_r<p_r^2,\qquad p_2/p_1\to\infty,
 \qquad\log p_2=O(\log p_1).
\]
Here \(p_1/H\to\infty\) by the rise cap and \(D_i\sim\kappa 2^i\). The pairs persist to \(b_T\).

**Choosing a loss.** Put \(B_r=p_r^3\). For each pair the short obstruction of §1 gives a first exponent loss \(t_r\) with
\[
 \max_{j\le t_r}a_j<B_r,\qquad a_{t_r}\ge B_r/D,\qquad
 p_r^2\mid g_{t_r}.
\]
A loss of \(q_r\) would cost more than \(q_rp_r\), impossible. The two losses are ordered and separated by \(\gg B_2\) steps, and \(t_1-T\gg B_1\), by the required gain.

Define \(m_r=\lfloor\log_2(\log p_r/\log(8D^3))\rfloor\). Consider the two disjoint intervals \([t_r-2m_r,t_r]\). At most one label through \(t_2\) contains a power of 3 exceeding \(2B_2\), by persistence. Choose an interval with none, and abbreviate its parameters \(P=p_r, Q=q_r, B=B_r, t=t_r, m=m_r\).

**Consecutive leading primes.** For \(t-m\le j\le t\) one has \(\log P_j=(1+o(1))D_j\) uniformly, where in this paragraph and below \(P_j=P^+(d_j)\) denotes the largest prime of the current label. To avoid a common-horizon issue, here are the details. Use only the labels \(j-m,\ldots,j\). For each, the log contribution of primes \(\le 2B_2\) is \(O(\log B_2)\) by the linear estimate of §3 and our choice of interval at 3. This is negligible since \(j-m\gg B_1\) and \(\log B_2=O(\log P)\). All remaining powers occur at distinct primes and persist at full exponent into \(b_{j+1}\). Their total log mass is \((2+o(1))D_j\). For any fixed \(1<\lambda<2\), the ordered inequalities (3) apply to these powers directly, with no removals. Indeed a conflict would cost at least the lesser price \(V\ge(2B_2)^2\) at height below \(2B_2+3V^{(\lambda+1)/2}\), contradicting \(g\le C a^{2/3}\) for large \(B_2\). The last power in price order has log mass at most \(D_j\), so its base log is at least \((\lambda-1)(1-o(1))D_j\) by (3). For fixed \(\lambda>3/2\) this puts it at time \(j\) and forces exponent one. Letting \(\lambda\uparrow2\) proves the claim.

**Propagating backwards.** Put \(u_j=d_j/P_j\) in this section. The leading primes increase in the chosen interval and are far above its numerators. Applying the short obstruction to \(P_j,P_{j+1}\) at \(j+2\) gives \(P_{j+1}\ge P_j^2/D\). Both primes persist to that cut since all intervening cancellations are much smaller. The exact choice recurrence, with \(s_j=g_j a_{j+1}/a_j\), gives
\[
 d_{j+1}<d_j^2/s_j,\qquad
 u_{j+1}< (D/s_j)u_j^2\le 2D^2u_j^2\qquad(t-m\le j<t),
\]
since \(B\ge a_j\ge a_t-3m\ge B/(2D)\) throughout. The terminal cofactor satisfies \(u_t\ge P\) because \(P\mid d_t\) and \(P_t>P\). Hence
\[
 u_{t-k}\ \ge\ \frac{P^{\,2^{-k}}}{2D^2}\ \ge\ 4D
       \qquad(0\le k\le m).
\]
These \(m+1=\log_2\log a_t+O_C(1)\) labels are composite.

Among the first \(m\) steps of this block, \(g_j<4D\), and each \(g_j>1\) causes a drop of at least \(B/(6D)\). Total drops are at most \(B+3m\), so only \(O_C(1)\) steps have \(g_j>1\). In each intervening stretch with \(g=1\), each prime \(\le4D\) occurs in at most one label. Discard these \(O_C(1)\) possibilities. At each remaining step choose any prime \(q\mid u_j\). It is greater than \(4D\), enters the denominator, and cannot recur before \(t\). Moreover \(q\ne P\) because \(P\) persists to \(b_t\). As \(g_t/P^2\le C\), no such \(q\) is lost at \(t\). \(\square\)

**Why this does not yet exclude \(g=O(a^{2/3})\).** The primes just obtained coexist at \(t+1\), when \(a_{t+1}<2P\). The lower bounds on \(u_{t-k}\) permit a scale pattern with logs near \(2^{-k}\log P\) for \(k=1,2,\ldots\). The product of just the terms with \(k\ge2\) would then have log about \((\log P)/2\). That fits the size allowed by the removal factor of Theorem 1 when \(a_{t+1}\) is comparable to \(P\). The first term of size about \(\sqrt P\) also has room below the next old prime \(Q\ge P^2/D\). At a much later loss for an old larger pair, there is no guarantee these smaller primes are still present. An argument using a common late horizon would need to control those erasures. These scale comparisons do not produce an orbit.


### A linear lower bound on the prime runs

Under the hypotheses of Theorem 6, before the first crossing of **every** sufficiently high level \(H\), there are at least
\[
 (1/18-o(1))H
\]
consecutive prime labels, all at steps with \(g=1\). This version is elementary. Using the all-index estimate from [the previous prime-base argument](RAT_CHANGES.md#3-an-isolated-power-of-three-and-the-neighboring-prime-factors) improves \(1/18\) to \(1/9\).

**Proof.** Stop at the first crossing \(T\) of \(H\). Start at \(s\), the beginning of the final stretch above \(2H/3\) through \(T\). Then \(a_s\le2H/3+3\) and all \(g_j=1\) for \(s\le j<T\). The uniform estimate (6) used above now bounds the absolute number of composite labels in this stretch by \(O(\pi(2H)+\log H)=o(H)\). Choose a fixed \(B_*\ge10\) exceeding \(B_q\) from (C1) for every prime \(3<q\le 2D\). Stop the stretch early at the first crossing \(T'\) after \(s\) of \(H-B_*\). None of the labels from \(s\) through \(T'-1\) has such a factor \(q\). Indeed \(q\) would persist to \(T\), and from its entry into the denominator the remaining net gain is at least \(B_*-3\). Take \(B_*\) larger than all the \(B_q+3\) to exclude this.

Every transition within these labels from a prime \(p=d_{j-1}\) to a composite \(d_j\) requires \(3\mid d_j\). To see this, suppose \(3\nmid d_j\). The primes above \(2H\) in \(d_j\) have total log mass \((2+o(1))\log p\), by §3 and the choice recurrence. Here \(j\gg H\), and \(p\) is far above the cutoff. All these powers as well as \(p\) persist unchanged to \(b_{j+1}\), so (3) applies directly for fixed \(3/2<\lambda<2\) as in the preceding proof. If \(p\) had the greatest price then \(\log p\ge(\lambda-1)(2+o(1))\log p\), impossible. Thus some prime \(r>p\) occurs in \(d_j\). The short obstruction gives \(r\ge p^2/D\), so
\[
 1<d_j/r<D a_{j-1}/a_j<3D/2.
\]
This odd cofactor has no possible prime divisor, as claimed.

There is at most one multiple of 3 in the labels of this cancellation-free stretch. Hence there are at most two nonempty runs of prime labels. Together they cover \((T'-s)-o(H)\ge H/9-o(H)\) steps, giving the stated bound.

For the stronger version, use \(\log P_i\sim D_i\) from the cited all-index estimate at \(\alpha=2/3\). Choose the first leader \(P_i>(C+1)H^{1/3}\). Then \(i=O(\log\log H)\), \(P_i\le H^{2/3+o(1)}\), and \(P_i\) persists through \(T\) because \(P_i^2>C H^{2/3}\). In the stretch above \(2H/3\), take the first level above \(a_s+10\) divisible by \(P_i\), congruent to 1 modulo 3 and to 2 modulo 5. This level lies at \(2H/3+o(H)\). Its crossing forces 3 into the denominator, as in §6. Hence no prime-to-composite transition is possible in the remaining stretch through \(T'-1\), which still has length at least \(H/9-o(H)\). Removing the \(o(H)\) composite labels leaves a single prime run. \(\square\)

