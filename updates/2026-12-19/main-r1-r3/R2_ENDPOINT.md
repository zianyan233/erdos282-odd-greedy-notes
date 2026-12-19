# Sparse radical control at the cubic endpoint

Let \(r>1\) solve \(8r^3-16r-1=0\), and set \(\alpha_*=2/(1+r)\). Use the [prime-power notation](R2_RADICAL.md) with unbounded numerators on a positive fresh tail, rises at most three, and
\[
                    g_i\le C a_i^{\alpha_*}
\]
for a fixed \(C\ge1\). Here \(D_i=\log d_i\sim\kappa2^i\), \(H_i=\max_{j\le i+1}a_j\), and \(R_i=(d_i/\operatorname{rad}d_i)3^{-(v_3(d_i)-1)_+}\).

**Endpoint theorem.** There is a constant \(C_1\) for which
\[
 R_i\le H_i^{C_1}\quad\text{outside }O(1+\log^* N)
               \text{ indices }i\le N.
\]
For every \(\epsilon>0\), outside \(O_\epsilon(1+\log^*N)\) indices through \(N\),
\[
 \log\operatorname{rad}d_i\ge(1-\epsilon)D_i,\qquad
 \log P^+(d_i)\ge\big(2(1-1/r)-\epsilon\big)D_i,\qquad
 v_{P^+(d_i)}(d_i)=1 .
\]
Thus the sparse radical assertion includes equality at \(\alpha_*=0.8181683442879\ldots\). The stronger common-cutoff bound with \(O(1)\) exceptions in [the open range](R2_CUBIC.md) is not asserted here. This is a paper proof using the [same two integer certificates](experiments/r2_cubic.py).

At equality a square maximum is possible in a limiting array. The key issue is whether many such maxima can occur at very different scales. We track the unnormalized error in the forced prefixes down from one such maximum and exclude a second throughout a much longer interval than a fixed limiting window.

## 1. Finite lists and their total error

Fix an arbitrary large horizon \(v\). For each \(0\le j\le v\) record every exact power \(p^e\) in \(d_j\) with \(p>H_v\). Put \(M=e\log p,\ y=\log p\). Let \(A_j\) be the sum of recorded masses at time \(j\), and set
\[
 S_j=\kappa2^j,\quad \delta_j=|A_j-S_j|,\quad
 E_v=v+1+\sum_{j=0}^v\delta_j,\qquad
 B_v=\max_{0\le j\le v}v_3(d_j)\log3 .
\]
Then
\[
                         E_v\ll v+1+B_v .                      \tag{1}
\]
First, the omitted mass away from 3 is \(O(v+1)\) in total. Apply \(b_{v+1}G_{v+1}=b_0\prod_{j\le v}d_j\) on primes in \([5,H_v]\), where \(G_{v+1}=\prod_{j\le v}g_j\). We have \(\log G_{v+1}=O(v+1)\) by the cancellation budget, and the denominator part has log \(O(\log H_v)\) by [the sublinear case of Theorem 2](R2_RATCHET.md#3-the-logarithmic-size-of-the-entire-small-prime-part). The analogous total at 3 is at most \(B_v+O(v+1)\) by the valuation envelope \(b_{v+1}\mid\operatorname{lcm}(b_0,d_0,\ldots,d_v)\).

Second, \(\sum_{j\le v}|D_j-S_j|=O(v+1)\). Indeed let \(s_j=g_j a_{j+1}/a_j<2\). The choice recurrence \(d_{j+1}=d_j^2/s_j-d_j+s_{j+1}\) gives
\[
 D_{j+1}-2D_j=-\log s_j+O(1/d_j)
\]
for large \(j\). Since \(\sum_{j\le v}\log s_j=\log G_{v+1}+\log(a_{v+1}/a_0)\ge-\log a_0\), the sum of the absolute values of these differences is \(O(v+1)\). Each difference is also \(O(\log(j+2))\) by \(s_j\ge1/a_j\) and the rise cap. Summing the weighted differences from \(v\) to infinity gives \(D_v-S_v=O(\log(v+2))\). Propagating backwards by the recursion with multiplier \(1/2\) and summing a geometric series gives the claimed sum bound and proves (1).

All recorded powers coexist in \(b_{v+1}\). In increasing order of \(M+y\), the [separation inequalities](R2_RADICAL.md#1-power-lists-at-a-common-height) hold for any fixed parameter below \(r\) when \(v\) is large enough. In particular the mass order agrees and masses are uniformly geometrically separated. At the exact parameter we also have
\[
 y_b\ge\frac{(r+1)M_a+(r-1)y_a}{2}-c\qquad(a<b) ,             \tag{2}
\]
with fixed \(c=\log4+(\log C)/\alpha_*\). Indeed a first loss costs at least \(\exp(M_a+y_a)\) at height below \(4\exp(y_a+y_b)\). Thus two successive simple masses in descending order obey \(M_{\rm next}\le(M_{\rm prev}+c)/r\). This additive error will be charged a bounded number of times per block.

## 2. How far a square excludes another square

Define
\[
 \mathcal U=\{i:\ \exists p>H_i\text{ prime with }e=v_p(d_i)\ge2,\
                             e\log p\ge D_i/2\}.
\]
We claim that for some \(c_1>0\) and all sufficiently large \(u<v\) in \(\mathcal U\),
\[
                             E_v\ge c_1 S_u .                  \tag{3}
\]
Suppose there is a sequence of pairs with \(E_v=o(S_u)\). The repeated power at \(u\) is still recorded with cutoff \(H_v\). Indeed (1) of [the radical report](R2_RADICAL.md#1-power-lists-at-a-common-height) bounds its exponent by a fixed constant, so its base log is \(\gg S_u\), whereas \(\log H_v=O(\log(v+2))=o(S_u)\). The repeated power at \(v\) is recorded by definition.

**Uniform use of the prefix tests.** At any varying center \(s\) with \(u\le s\le v\), normalize masses by \(S_s\). For every fixed \(\ell\le0\), the list at \(s+\ell\) has normalized sum \(2^\ell+o(1)\). This follows from \(\delta_{s+\ell}\le E_v=o(S_s)\). The total of all earlier times more than \(b\) steps back is at most \(2^{-b}+o(1)\). As in [the limiting-list construction](R2_RADICAL.md#1-power-lists-at-a-common-height), any subsequence has a further subsequence yielding full lists on the left half-line. The sums are preserved because of geometric separation. The limiting inequalities hold with parameter \(r\) by taking fixed smaller parameters tending to \(r\). Each positive limiting entry comes from an eventually fixed exponent and relative time after taking subsequences. The strict separation ensures that finite prefixes of positive entries in descending order have the same order and signed labels in the approximants.

Let \(w_s\) be the maximum mass through time \(s\). In particular, at any such center the maximum is eventually from that time itself, by the strict lower bound \(w_s/S_s\ge 2(1-1/r)-o(1)>1/2\). At \(u\) and \(v\) the repeated powers must be those maxima and must be squares. Otherwise a repeated positive nonmaximum or an exponent greater than two would occur in a limiting list, excluded in [§1 of the cubic argument](R2_CUBIC.md#1-lists-and-their-order).

We shall apply the initial test at \(v\) and the induction test at successively earlier times. For \(s<v\), include the entries of times \(s+1,\ldots,v-1\) below \(w_s\), using label 0 as in [the induction prefix](R2_CUBIC.md#2-the-two-forced-prefixes). Write \(T_s\) for their **unnormalized** total. This added list also has a geometric tail and is bounded in total after division by \(S_s\), so its limit preserves that total. Each positive limiting zero entry is simple. It lies strictly below the current maximum and therefore in a gap between consecutive maxima of the full preceding lists. The gap exclusion applies to this additional entry independently of its time. Thus the signed-prefix tests apply to the merged limit even when \(v-s\to\infty\).

Put \(Z=2/r^2,\ h=16(1-Z)=Z/r\). It follows that whenever \(u\le s<v\), \(w_s\) is simple, \(w_s/S_s\le Z+o(1)\), and \(T_s/S_s\ge h-o(1)\), the actual induction prefix is eventually
\[
                              (1,0,2,3,4,2,5).
\]
Here and below, these sequential assertions are uniform in the choice of centers. A violating subsequence would have a limit passing the tests but lacking the forced prefix.

**Initial step.** The square at \(v\) forces the initial prefix \((1,2,1,3,4,5,3,6)\) among entries through time \(v-1\) by the same convergence argument. Hence the maxima at times \(v-1,\ldots,v-6\) are simple. If \(u\) is among these times we already have a contradiction. Otherwise start at \(s=v-6\). The maximum at \(v-2\) has mass at most \(A_v/(2r^2)+O(1)\) by applying (2) twice below the square. All remaining entries of that label lie below \(w_s\), so
\[
 T_s\ge A_{v-2}-w_{v-2}\ge hS_s-O(1+\delta_v+\delta_{v-2}).
\]
The sixth and eighth entries have one intervening simple entry. Hence
\[
 w_s\le A_{s+1}/r^2+O(1)\le ZS_s+O(1+\delta_{s+1}).             \tag{4}
\]

**Iteration.** Each successful induction prefix exposes the simple maxima at the next four earlier times. The seventh entry is the new maximum at \(s-4\). The fifth belongs to time \(s-3\), so (2) gives (4) again with \(s-4\) in place of \(s\). The sole displayed zero has mass at most \(w_s/r+O(1)\). All the other zero entries and all remaining mass from the old first label are below \(w_{s-4}\). Therefore
\[
 \begin{aligned}
 T_{s-4}
 &\ge T_s-w_s/r+A_s-w_s-O(1)\\
 &\ge T_s+\big(1-Z-Z/r\big)S_s-O(1+\delta_s+\delta_{s+1}),\\
 T_{s-4}-hS_{s-4}
 &\ge T_s-hS_s-O(1+\delta_s+\delta_{s+1}).
 \end{aligned}
\]
The last identity in the main terms uses \(1-Z=h/16\) and \(Z/r=h\). All implied constants are uniform. Through any number of consecutive successful blocks the accumulated deficit is \(O(E_v)\), since the centers decrease by four and the errors in the last line have bounded overlap. In particular there is no multiplying factor on this accumulated deficit in the original mass units.

If the iteration could fail before reaching \(u\), take the first failing center \(s\ge u\) along a subsequence. The preceding bounds give \(w_s/S_s\le Z+O(E_v/S_s)\) and \(T_s/S_s\ge h-O(E_v/S_s)\), and the preceding prefix supplied a simple maximum there. Since \(E_v/S_s=o(1)\), uniform use of the induction test rules out that failure. Thus the iteration covers every time down through \(u\), contradicting the square maximum there. This proves (3).

## 3. Counting dominant repeats

By (1) and (3), there is \(c_2>0\) such that for sufficiently large \(u<v\) in \(\mathcal U\),
\[
                  v\le 2^{u/2}\quad\Longrightarrow\quad
                  B_v\ge c_2\,2^u.                              \tag{5}
\]
Delete from \(\mathcal U\) the times \(v\) with \(B_v\ge c_2\,2^v\). This costs \(O(1+\log^*N)\) through \(N\). Indeed the label supplying this maximum must be within bounded backward distance of \(v\) by \(D_j\asymp2^j\), and must have a fixed positive fraction at 3. Apply [the one-prime sparsity estimate](SOURCE.md#lean-results).

Take three remaining times \(u<v<w\). If \(w\le2^{u/2}\), (5) gives \(B_v\ge c_2\,2^u\) and \(B_w\ge c_2\,2^v\). Since \(\log H_w=O(u+1)\), the power supplying \(B_v\) exceeds \(H_w\) for large \(u\). There can be only one such power of 3 among all labels through \(w\). Thus \(B_w=B_v\), contradicting the deletion rule at \(v\). Every second remaining time therefore grows at least as \(u\mapsto 2^{u/2}\). Two iterations exceed \(2^u\) for large \(u\), so altogether
\[
                    |\mathcal U\cap[0,N]|=O(1+\log^*N).         \tag{6}
\]

## 4. Smaller repeated powers and the largest prime

For \(i\notin\mathcal U\), the assignment to a nearby scale of an exceptional 3-part in [(4) of the radical report](R2_RADICAL.md#3-localizing-a-repeated-prime-at-its-own-scale) remains valid at equality. Here is the only change needed. In the contradiction argument normalize a repeated power \(p^e\) with \(p>H_i^K,\ K\to\infty\), at the last \(k\le i\) with \(D_k\le e\log p\). Failure of the assignment gives full lists at all fixed preceding offsets through the limiting time domain. If \(i-k\to\infty\), the additional marked entry is strictly between consecutive maxima of the full-line limit and cannot be repeated. If \(i-k\) is fixed, the repeated entry belongs to a full list at the last time. By the same nonmaximum exclusion it must be the maximum, of relative mass at least \(2(1-1/r)>1/2\) within that list. This would put \(i\) in \(\mathcal U\), a contradiction.

Now the [assignment count](R2_RADICAL.md#3-localizing-a-repeated-prime-at-its-own-scale) bounds the number of further exceptions by \(O(1+\log^*N)\). It uses a fixed exponent bound and geometric separation, both valid at the endpoint. All remaining repeated powers away from 3 have bases at most \(H_i^K\) and total log mass \(O(\log H_i)\) by the sublinear small-prime estimate. This proves the bound for \(R_i\) by (6).

For the relative radical estimate, remove also labels with \(v_3(d_i)\log3\ge\epsilon D_i/2\), another \(O_\epsilon(1+\log^*N)\) exceptions. Then \(\log H_i=o(D_i)\) gives the assertion. For the largest-prime assertion, take central times \(i\notin\mathcal U\) having negligible relative 3-part at every fixed preceding offset. The limiting maximum has mass at least \(2(1-1/r)\) after normalization by \(D_i\). A repeated exponent there would force \(i\in\mathcal U\), so the maximum is simple and is the largest prime for all sufficiently late approximants. The usual diagonal argument at fixed tolerance removes only a bounded forward neighborhood of indices with a fixed positive fraction at 3, in addition to \(\mathcal U\). This proves the theorem.

**Remaining distinction.** The common-cutoff argument in [the radical report](R2_RADICAL.md) still gives \(O(1)\) exceptions outside \(\mathcal U\). At the individual cutoff, the 3-part adds at most \(O(1+\log\log(3H_N))\) exceptions. Thus for the whole repeated factor the combined count at that cutoff is \(O(1+\log^*N+\log\log(3H_N))\). The finite pair estimate at the endpoint incurs a constant additive error at each block, and (1) includes the horizon length. No assumption that \(a_i\to\infty\) was used.
