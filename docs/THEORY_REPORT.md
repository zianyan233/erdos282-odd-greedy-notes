# Odd greedy, Session 1 · What an infinite orbit would have to do

**Open partial result.** I found no proof of `Erdos282.erdos_282` and no nonterminating rational. In particular, the one-integer question at 16 remains open. The strongest results of this session are a restriction on unbounded growth, a reduction of ceilings from 16 through 31 to a single integer intersection problem, and an exact periodicity test for that intersection.

* **Unbounded numerators.** Even when *both* rises and cancellations can grow without bound, a quantitative trade-off forces boundedness below a threshold. For rises at most three, unboundedness requires \(\limsup_{a_i\to\infty}g_i/a_i^{2/3}\ge(9/2)^{1/3}\). This forces drops to at most a constant times \(a_i^{1/3}\) infinitely often. Sections 2–4 give proofs for a single input.
* **Bounded numerators.** Every infinite tail bounded by 31 must eventually have cancellation one and repeat \(8,11,16,13,16,11,8,13\). On this tail the denominator sequence modulo \(M>0\) is eventually periodic **exactly** when \(4\nmid M,\ 11\nmid M,\ 13\nmid M\). The prior fixed lifting rows therefore fail for every ordinary starting integer. Numerator periodicity by itself does not imply any of the three forbidden periodicities.
* **Counting and exits.** For a fixed starting numerator between 2 and 31, at most \(O(X^{\log 2/\log 13})\) of the first \(X\) integer denominators can stay in the range forever. There is also a uniform finite-time bound. Conditional on having completed any positive number of full eight-step cycles from phase zero, the natural density of ever leaving through a numerator above 16 is exactly \(11784721/180273976\). This is an average over ordinary inputs, with no independence assumption between steps.

For the growth argument start with §§2–4. For the fixed-integer problem start with (16) in §5 and the one-prime criterion (21) in §8. Section 10 separates kernel checks, Python certificates and paper proofs.

The mathematical contributions here are relative to the supplied [prior work](prior-odd-STATUS.md). I make no priority claim. The prior Lean proof of the cutoff remains valid. The new result at 31 is a **classification of infinite tails**, compatible with arbitrarily long finite paths. For example, the classified word contains a rise of 5. A nonterminating run with eventual rises at most three must therefore reach 32 or more infinitely often.

## 1. Step equations and two ways to transport information

Use the [upstream distinct-denominator function](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/282.lean). On a hypothetical nonterminating run discard the initial portion where a used denominator could affect the minimum. In upstream indexing, the remainder after \(k+1\) subtractions with \(k\ge6\) suffices. The bridge is proved in [forced_word.lean](proofs/forced_word.lean), adapting the supplied `ready` and `tail_info`. From now on \(a_i/b_i\) is reduced just **before** a fresh step, \(d_i\) is its odd choice and
\[
 r_i=a_i d_i-b_i=g_i a_{i+1},\qquad
 b_i d_i=g_i b_{i+1},\qquad
 2\le a_i,\quad 0<r_i<2a_i,\quad s_i=r_i/a_i .
\]
Here \(b_i,d_i,g_i\) are odd, \((a_i,r_i)=1\), adjacent numerators are coprime and of opposite parity, and \(g_i<a_i\). Every rise has \(g_i=1\). Also
\[
 g_i=\gcd(r_i,b_i d_i)=\gcd(r_i,b_i^2),\qquad
 y_{i+1}=y_i+y_i^2/s_i,\qquad d_{i+1}=d_i^2/s_i-d_i+s_{i+1},
 \quad y_i=b_i/a_i .
\]
The gcd formula follows by multiplying \(b_i d_i\) by the unit \(a_i\bmod r_i\). The reciprocal recurrence implies
\(\log b_i,\log d_i=\Theta(2^i)\). For the lower bound, \(y_i\) increases past 4 and \(y_{i+1}/2\ge(y_i/2)^2\). For the upper bound, \(s_i\ge1/a_i,\ a_i\le 2^ia_0\) and \(\log d_{i+1}\le2\log d_i+O(i+1)\). All logs are natural unless marked otherwise.

### Exact transfer on one trajectory

For a prime \(p\), set \(u=v_p(b_i), v=v_p(d_i), w=v_p(g_i)\). When \(u\ne v\), \(w=\min(u,v)\) and the new denominator exponent is \(\max(u,v)\). Indeed if \(u>0\) then \(p\nmid a_i\), and if \(u=0<v\) then \(r_i\) is a unit. When \(u=v\), the new exponent is \(\max(0,2u-v_p(r_i))\). In particular

\[
 p^h\mid b_i,\quad g_i<p^{h+1}\quad\Longrightarrow\quad p^h\mid b_{i+1}.
 \tag{1}
\]

Losing even one copy from exponent \(h\) costs at least \(p^{h+1}\). Erasing a prime from exponent \(h\) in one step costs \(p^{2h}\). Every prime of \(g_i\) divides both \(b_i\) and \(d_i\). This explains why a prime choice \(d_i>a_i\) forces \(g_i=1\).

We retain at time \(n\) the finite list
\[
 \mathcal L_n=\{(p,h,\ell,L):p^h\parallel b_n,\ h\ge1,
       \ell=\log p,\ L=(h+1)\ell/2\}.
\]
The distinction between the two real weights matters. The price of assigning a forbidden numerator residue via the Chinese remainder theorem (CRT) is \(\ell\), while the first decrease of this exponent costs at least \(2L\) in \(\log g\). The log mass of this prime power is \(2L-\ell\). Sorting **by \(L\)** lets us compare different primes on the same orbit. Section 3 constructs a linear functional on consecutive entries whose growth rate can be compared directly with the real squaring rate.

There is also a finite inequality coupling the defect with the entire list. Put \(E_i=(-\log s_i)_+\). Then
\[
 \sum_{i<n}(\log g_i+E_i)
   =\sum_{i<n}(\log s_i)_++\log(a_0/a_n)\le n\log 2+O(1).
 \tag{2}
\]
If \(D_i=\log d_i\), then \(D_{i+1}\le2D_i+E_i\) since \(d_i>s_{i+1}\). The same coefficients that measure growth of the sorted list will weight the errors \(E_i\) in this recurrence. Equation (2) alone would give no such comparison.

### Exact transfer on a pair of trajectories

An edge \(\alpha=(a,r,g)\) is the partially defined map \(f_\alpha(x)=x(x+r)/(ag)\). Its domain includes the odd-choice, divisibility and reducedness tests. For an edge \(a\to c=r/g\), one can impose \(x\) odd, \((a,x)=1\), \(x+r\equiv a\bmod 2a\), \(f_\alpha(x)\) integral and \((2c,f_\alpha(x))=1\). In the profinite integers these are finite local tests. For ordinary starts with \(x/a>2\), the real inequalities guarantee the choice is fresh forever.

On pairs, the extra coordinate \(z=y-x\) evolves by the scalar multiplier \((x+y+r)/(ag)\). Thus a shared word gives
\[
 \left(\prod_{i<n} a_i g_i\right)(y_n-x_n)
   =\left(\prod_{i<n}(x_i+y_i+r_i)\right)(y_0-x_0).
 \tag{3}
\]
The multipliers compose exactly, including for nonperiodic words. Equivalently, the operator on a test function \(\phi\) pulls back by the pair of maps, multiplies by both domain indicators, and can carry the factor
\[
 (s/g)^t\prod_{p\in S} p^{\lambda_p(v_p(ag)-v_p(x+y+r))}.
\]
Use a finite \(S\), real \(t,\lambda_p\) and nonzero secants, or keep the valuations as formal additive variables. Along a word the real factor telescopes to \((a_n/a_0)^t\), and the local factors measure the loss of congruence digits. This describes a concrete operator on pairs. The useful results below come from evaluating it, especially on a trajectory and its own time shift. The pair identity alone is elementary and is closely related to the secants in [Wang's lifting note](https://github.com/zianyan233/erdos282-finite-trajectory-note/blob/main/paper/NOTE.md).

## 2. First crossings and growing jumps

If \(m\) distinct primes of \(b_n\) persist, CRT gives \(m\) consecutive forbidden numerator values with the first one in \((a_n,a_n+\prod p]\). An upward jump of size at most \(m\) cannot cross this interval. It suffices that the primes persist through the first crossing. One can stop tracking them afterwards. This finite lifetime is the reason growing cancellations can be handled.

**Theorem A.** Assume the numerators are unbounded and \(0<\beta<1\). If \(\log g_i\le C(\log a_i)^\beta\) eventually, then
\[
 \limsup_{a_i\to\infty}\frac{a_{i+1}-a_i}{\log_2\log a_i}\ \ge\ 1-\beta .
 \tag{4}
\]
For bounded \(g_i\) the limsup is **strictly greater than 1**. In particular \(a_{i+1}-a_i\le\log_2\log a_i+O(1)\) forces boundedness in that case. With eventual nondecrease it gives termination, since a bounded nondecreasing sequence stabilizes and the parities must alternate. More generally one can replace the hypothesis on \(g_i\) by the corresponding bound on \(2a_i/a_{i+1}\), since \(g_i<2a_i/a_{i+1}\).

**Proof.** Suppose the limsup is below the right side in (4). In particular \(a_i=O((i+1)^2)\), since each rise is bounded by \(C'\sqrt{a_i}\), so \(\sqrt{a_i}\) has bounded increases. For each sufficiently late \(i\) choose a maximal prime power \(P_i=p_i^{h_i}\parallel d_i\) by size. Then
\[
 c i\le \log P_i\le C' 2^i.
\]
Indeed \(d_i\mid P_i!\) and \(\log d_i\gg2^i\) rule out \(P_i\le 2^{i/2}\) eventually. Sort the multiset of \(\log P_i\) in nondecreasing order as \(x_j\). It is locally finite and \(x_j\ll2^j\) by counting the first \(j\) choices. For arbitrarily large \(j\) one has \(x_{j+r}\le2^{r+1}x_j\) for all \(r\ge0\). Take an index attaining more than half the supremum of \(x_k/2^k\) on any sufficiently late tail.

Fix such a \(j\), write \(x=x_j\), and take
\[
 m=\left\lfloor\frac{1-\beta}{\beta}\log_2 x\right\rfloor-D,\qquad
 U=2^{m+1}x .
\]
Here \(D\) is a fixed sufficiently large positive integer. The next \(m\) terms starting at \(j\) have sum at most \(U\). Their original indices are \(O(U)\). Up through the last such choice the numerators are \(O(U^2)=o(e^x)\). Thus each selected power divides the new denominator, by the valuation law, and persists at least to the end of the collection. The primes are distinct, since the second occurrence of the same prime would give a common prime power \(\ge e^x\) in \(b_i,d_i\) and hence in \(r_i<2a_i\).

At the collection endpoint, CRT gives a forbidden interval starting below \(2e^U\). Until its first crossing the logarithm of each cancellation is at most \(C(U+\log 2)^\beta<x\), by increasing \(D\) if necessary. Equation (1) keeps every selected prime. Also
\(m/\log_2(U+\log2)\to1-\beta\), so every rise before and including the crossing is at most \(m\) for large \(j\). Small numerator values cause no problem since \(a_{i+1}<2a_i\). This contradicts unboundedness.

For bounded cancellation choose one permanent prime per late step in the same way, since \(P_i\) exceeds every cancellation. A repeat of the same base with two such powers would force the common factor into \(g_i\). Thus \(b_n\) has \(n-O(1)\) distinct permanent primes. Reserve a fixed one, \(p_*\), to cover every \(p_*\)-th position of a forbidden interval. Assign a different unused prime to each remaining position. The length can be \(n p_*/(p_*-1)-O(1)\), with the first position at most \(a_n+b_n\). Since \(\log_2\log(a_n+b_n)=n+O(1)\), the limsup must be at least \(p_*/(p_*-1)>1\). This proves A.

## 3. A weighted inequality for every fixed rise bound

**Theorem B.** Fix an odd integer \(J\ge3\), put \(m=J-1,\ S=2^m-1\) and \(\alpha=2/S\). Assume \(a_{i+1}-a_i\le J\) eventually. Unbounded numerators require
\[
 \limsup_{a_i\to\infty} \frac{g_i}{a_i^\alpha}
 \ \ge\ (2/J)^\alpha .
 \tag{5}
\]
In particular \(g_i=o(a_i^\alpha)\) as \(a_i\to\infty\) suffices for boundedness, even if the multiplicative drops are unbounded. An even upper bound on jumps can be rounded down to the nearest odd one. The sharper theorem for three follows in §4.

Here and below, an assertion as \(a_i\to\infty\) concerns indices with \(a_i\) arbitrarily large, without assuming the full sequence tends to infinity. The proof also gives a structural consequence. If unboundedness holds with \(g_i=O(a_i^\alpha)\), almost all choices through a horizon have **exactly one prime factor above the maximum numerator plus a fixed margin, to exponent one**. The quantifier and error term are made precise next.

### 3.1. A uniform estimate independent of how late the horizon is

Discard any initial exceptional steps in the rise bound. Assume unboundedness and \(g_i\le C a_i^\alpha\) throughout with a fixed \(C\ge1\), increasing it for small numerators. For a horizon \(n\) choose
\[
 Y>\max_{0\le i\le n}a_i+J+2 .
\]
Call an index \(i<n\) regular for this cutoff if
\[
 d_i=p_i u_i,\qquad p_i>Y\text{ prime},\qquad
 \text{every exact prime power of }u_i\text{ is }\le Y .
 \tag{6}
\]
Then \(p_i\) has exponent one and \(\log u_i\le Y\log Y\). We claim there are only \(O(\pi(Y)+\log Y)\) irregular indices, uniformly in \(n\). The constants may depend on the orbit, \(C,J\). This is \(o(Y)\). For the elementary estimate \(\pi(Y)=o(Y)\), first sieve by any fixed finite initial set of primes, then increase the set. The surviving proportion tends to zero since the reciprocal Euler product dominates the harmonic sum up to the last prime.

For each prime, at most one choice through this horizon can contain a power exceeding \(Y\). Its exponent then exceeds that in \(g_i\), hence also that in \(b_i\), and the new denominator retains that exponent. A second such occurrence would force a common factor \(>Y\) into \(g\). Thus at most \(\pi(Y)\) indices have an oversized power of a small prime. After the first \(O(\log Y)\) indices, \(\log d_i>Y\log Y\). Consequently the number \(M\) of distinct primes larger than \(Y\) occurring in the choices is at least \(n-O(\pi(Y)+\log Y)\). Each occurs in one choice and with that exponent in \(b_n\). We take \(Y>b_0\) when needed, which is harmless in the asymptotic estimate.

For any \(m\) such primes \(p_1,\ldots,p_m\), set \(P=\prod p_r\). Solve
\[
 z\equiv0\bmod J,\qquad z+r\equiv0\bmod p_r\quad(1\le r\le m).
\]
Take the least nonnegative solution. Reversing the assignment replaces \(z\) by \(JP-J-z\), since \(z\) is a multiple of \(J\). Choose the smaller orientation. Then
\(a_n<z\le J(P-1)/2\), since \(z+1\) is a multiple of a prime \(>Y\). While the primes persist, \(z+1,\ldots,z+J-1\) are forbidden. To jump from at most \(z\) to \(z+J\) would require a jump of \(J\) from \(z\), contradicting coprimality. Unboundedness therefore forces an exponent loss at a step \(t\ge n\) with \(a_t\le z\), including the possibility of loss on the crossing step itself.

Sort the \(M\) entries of \(\mathcal L_n\) above the prime cutoff by nondecreasing \(L_j\), with associated \(\ell_j\). Apply this crossing argument to each consecutive block of length \(m\). At the first loss, (1) yields
\[
 2 L_j \le \log g_t\le \log C+
    \alpha\left(\log(J/2)+\sum_{r=0}^{m-1}\ell_{j+r}\right).
 \tag{7}
\]
Let \(B=\log(J/2)+\alpha^{-1}\log C\) and \(Z_j=L_j-B/(S-m)\). For large \(Y\), \(Z_j\ge1\). Equation (7) gives
\[
 \sum_{r=0}^{m-1} Z_{j+r}-S Z_j
 \ \ge\ \sum_{r=0}^{m-1}(L_{j+r}-\ell_{j+r})\ \ge0.
 \tag{8}
\]
Define the positive linear functional
\[
 T_j=\sum_{r=0}^{m-2}(2^{m-1-r}-1) Z_{j+r}.
\]
It satisfies the exact identity
\[
 T_{j+1}-2T_j=\sum_{r=0}^{m-1}Z_{j+r}-S Z_j.
 \tag{9}
\]
This is a left eigenvector calculation for the recurrence at equality, with the excess left explicit. Its real significance is that the factor 2 is exactly the growth factor of **log** height. The size of each \(L_j\) is \(O(2^n)\) since \(L_j\le \log d_i\) for the choice supplying this prime. So \(T_{j+1}\ge2T_j\) forces \(M\le n+O(1)\).

Here are details for counting exponents above one. Write \(R_j=T_{j+1}/(2T_j)\) for the \(M-m+1\) transitions, using indices starting at 1. The total \(\sum\log R_j\) is \(O(\pi(Y)+\log Y)\) by the lower bound on \(M\) and the upper bound on the last \(T\). Indices within the next \(m\) places of a ratio \(>2\) account for at most this same order, with a constant depending on \(m\). At other interior indices, \(T_j\le4^{m-2}T_{j-m+2}\ll_m L_j\) by monotonicity of \(L\). If \(h_j\ge2\), then \(L_j-\ell_j\ge L_j/3\), so (8) and (9) imply \(R_j\ge1+c_m\) for some fixed \(c_m>0\). This bounds the count of these indices as well. The first and last \(O(m)\) indices are harmless. Since all but \(O(\pi(Y)+\log Y)\) choices already supply at least one prime, the bound on \(M\) controls choices with several large primes. This proves (6) with the claimed exceptional count, also when the list has fewer than \(m\) entries by the lower bound on \(M\).

### 3.2. Transfer back to real time

Take \(Y=a_0+Jn+J+5\). In (6) the small part cannot be counted afresh without a cost each time it occurs. In fact
\[
 \sum_{i\ {\rm regular}}\log u_i\le
 \sum_{i<n}\log g_i+\pi(Y)\log Y .
 \tag{10}
\]
For each prime \(p\le Y\), sum \(v_p(d_i)=v_p(b_{i+1})-v_p(b_i)+v_p(g_i)\) up to, but excluding, the first choice containing a power \(>Y\). Before that choice the denominator exponent is at most \(\lfloor\log_p Y\rfloor\), since a step cannot raise it above the maximum of the two input exponents. After the exceptional choice the high exponent stays fixed and \(v_p(d_i)=v_p(g_i)\). The exceptional choice is irregular. This argument alone bounds the error by \(O(\pi(Y)\log Y)\), which is too large to discard.

For an \(o(n)\) error **use a smaller prime cutoff in (10) only**. Choose \(\alpha<\gamma<1\) and \(W=n^\gamma\). Primes in \((W,Y]\) exceed every cancellation up to time \(n\) for large \(n\), so each occurs at most once among all choices. Remove the at most \(\pi(Y)=o(n)\) indices where one occurs. Call the remaining regular indices good. Applying the preceding telescoping proof for \(p\le W\) gives
\[
 \sum_{i\ {\rm good}}\log u_i+\sum_{i<n}E_i\le n\log 2+o(n)
 \tag{11}
\]
by (2), since \(W\log W=o(n)\).

There are \(n-o(n)\) admissible starts \(i\ge\sqrt n\) with \(m\) consecutive good indices through \(n-1\). For these starts keep the **signed** error \(D_{i+1}<2D_i-\log s_i\), using \(d_i>s_{i+1}\). Put \(h_i=\log u_i\) on good indices and zero elsewhere. Let \(c_r=2^{m-1-r}-1\) for \(0\le r\le m-2\). Iterating and summing gives
\[
 \log\prod_{r=0}^{m-1} p_{i+r}
 \le S\log p_i + Z_i^*,\qquad
 Z_i^*=S h_i-\sum_{r=0}^{m-1}h_{i+r}
          -\sum_{r=0}^{m-2}c_r\log s_{i+r}.
 \tag{12}
\]
The error weights satisfy \(\sum c_r=S-m\). I claim that some admissible start has \(Z_i^*\le o(1)\).

To avoid a boundary error from large cofactors, use slowly varying weights. If \(b_n^*\) is the number of inadmissible starts in \([0,n)\), choose integers \(L\to\infty\) with \(L(2+b_n^*)=o(n)\). On all of \(\mathbb Z\) let \(w_i\) be the distance to the complement of the admissible starts divided by \(L\), capped at 1. Then \(\sum_i w_i=n-o(n)\), and \(|w_i-w_{i-r}|\le r/L\). The coefficient of \(h_j\) after summing (12) with weights \(w_i\) is
\[
 S w_j-\sum_{r=0}^{m-1}w_{j-r}
 \le (S-m)w_j+O_m(1/L).
\]
Since \(h_j\ge0\), the total cofactor term is at most \((S-m)\sum_{j<n}\log g_j+o(n)\), by the small-prime proof of (11) and \(\sum h_j=O(n)\). For each fixed \(r\),
\[
 \sum_{j<n} w_{j-r}\log s_j
 \ \ge\ \sum_{j<n}\log s_j-o(n)
 \ \ge\ \sum_{j<n}\log g_j-o(n).
\]
The first bound uses only the upper bound \(\log s_j\le\log2\) and a weight deficit \(o(n)\). The second telescopes the actual numerators. Thus the cofactor cost cancels in the weighted sum, giving \(\sum_i w_i Z_i^*\le o(n)\), with only admissible starts included. Dividing by \(\sum_i w_i\) proves the claim.

In the selected block \(p_i\) is the smallest prime for large \(n\), since \(d_{k+1}>d_k^2/2-d_k\) and \(\log u_k\le Y\log Y=o(\log d_k)\). The crossing for this set costs at least \(p_i^2\), at a numerator at most \((J/2)\prod p_{i+r}\). Thus \(a_t\to\infty\), and (12) implies
\[
 \frac{g_t}{a_t^\alpha}\ge (2/J)^\alpha
      \exp(-o(1)).
\]
This proves (5). The same explicit weights enter (9) and (12), once in order of local valuation costs and once in chronological order. Discarding the sign of the defect error would lose the cancellation in this last step.

**A refinement when \(J\) has two distinct prime factors \(u,v\).** One can instead take \(m=J-2,\ \alpha=2/(2^m-1)\) and obtain the lower bound \((uv)^{-\alpha}\) in (5). Indeed assign the \(m\) large primes to forbid \(z,\ldots,z+J-3\), and impose \(z\equiv2\bmod u,\ z\equiv1\bmod v\). The least nonnegative solution has \(a_n<z<uvP\), since \(z\ne0\) and the first large prime divides \(z\). A first crossing from below \(z\) must land on \(z+J-2\) or \(z+J-1\) if the primes persist. Because jumps are odd, these require jumps of \(J\) from \(z-2\) or \(z-1\) respectively. The first pair shares \(u\), the second shares \(v\). This gives (7) with \(uv\) in place of \(J/2\). The rest of the proof depends only on that constant and \(m\).

## 4. A sharper theorem for rises at most three

**Theorem C.** If \(a_{i+1}\le a_i+3\) eventually and the numerators are unbounded, then
\[
 \boxed{\displaystyle
 \limsup_{a_t\to\infty}\frac{g_t}{a_t^{2/3}}\ge (9/2)^{1/3},
 \qquad
 \liminf_{a_t\to\infty}\frac{a_{t+1}}{a_t^{1/3}}\le 2(2/9)^{1/3}.}
 \tag{13}
\]
For example the hypotheses \(a_{i+1}\le a_i+3\) and \(a_{i+1}\ge 2a_i^{1/3}\) imply boundedness. This extends the supplied bounded-ratio result to a regime allowing arbitrarily large multiplicative drops. It does not imply termination at an unknown large ceiling.

The key extra step is to show that primality of a greedy choice propagates along part of a high excursion where a composite choice is necessary. A [standalone proof with all estimates](THEORY_AGENT.md) is included. Here is the argument using the functional above.

**A two-prime barrier.** For \(3<p<q\) in \(b_n\), \(a_n<p\), there is a first-crossing obstruction at some \(h\) with \(p\le h\le pq\). Solve \(X\equiv0\bmod p,\ X\equiv-1\bmod q,\ X\equiv1\bmod3\) in \([0,3pq)\). Its reflection \(Y=3pq-1-X\) reverses the primes. Order the two so \(X<Y\), relabeling the primes if necessary. Equality is impossible, since then the same prime divides \(X\) and \(X+1\). If \(X\le pq\) take \(h=X\), with forbidden multiples \(h,h+1\) and \(h\equiv1\bmod3\). Otherwise take \(h=Y-X-1\) with forbidden multiples \(h,h+2\) and \(h\equiv2\bmod3\). The latter \(h\) is positive since \(X,Y\) are 1 modulo 3, and is \(\le pq\). Either way \(h\) is a positive multiple of one prime. The only remaining landing site in \([h,h+2]\) is a multiple of 3. A jump of three to it violates coprimality and a jump of one cannot start below \(h\). A shifted version with \(h\le a_n+3pq\) uses the first orientation and works for arbitrary \(a_n\). The sharper version is checked in Lean.

**Two forced losses.** Suppose \(1<C<(9/2)^{1/3}\) and \(g_i\le C a_i^{2/3}\) for all large numerator values. Set \(D=C^{3/2}\). Use (6) for \(J=3,\ Y=a_0+3n+6\). There are \(\gg n\) rises \(i\ge\sqrt n\) with \(i,i+1<n\) regular and \(P=d_i\) prime. To see this, there are \(R\ge(n-a_0)/4\) rises and total downward variation at most \(3R+a_0\). On a rise every prime in \(d_i\) is newly present. Charge a small prime to its next complete disappearance, or its presence at the horizon. Erasing \(r\) distinct odd primes requires \(g\ge9^r\) and a downward jump of size greater than \(g-2\ge7r\). At most \((3R+a_0)/7+\pi(Y)\) rises can therefore have a small prime. The irregular indices cost \(o(n)\).

For two such rises let \(Q\) be the large prime in the respective \(d_{i+1}\). Then \(P<Q<P^2\) by (6), \(i\ge\sqrt n\), and \(s_i>1\). From time \(n\) apply the two-prime barrier. With \(H=P^3\), the first exponent loss at time \(t\) must be at \(P\), since \(Q^2>C(PQ)^{2/3}\) for large \(P\). Thus
\[
 a_j<H\quad (0\le j\le t),\qquad H/D\le a_t,\qquad P\mid d_t .
 \tag{14}
\]
The assumed bound applies at the loss because \(a_t>g_t\ge P^2\).

Choose \(\max(2/5,2D/9)<\eta<1/D\). In each case let \([s,t]\) be the last stretch through \(t\) with every numerator \(>\eta H\). It starts with \(a_s\le\eta H+3\) and spans \(\gg H\) steps. Ordered by the original choice times, \(H_2/H_1\to\infty\) and \(\log H_2=O(2^n)=o(H_1)\). Hence the stretches are disjoint by (14). Up through \(d_{t_2}\) at most one choice has a power of three exceeding \(4H_2\), by the one-occurrence argument in §3.1. Use a stretch with no such choice. This selection is necessary because a step with \(g=3\) can introduce a very large power of three.

**Preparing a prime choice.** For \(s\le j<t\), \(g_j<2/\eta<5\), so no prime can disappear completely. Choose by CRT a level
\[
 L=(\eta+1/D)H/2+O(P),\quad
 L\equiv0\bmod P,\qquad L\equiv1\bmod3,\qquad L\equiv2\bmod5 .
\]
The first crossing inside the stretch must be \(L-2\to L+1\), since \(P\) forbids \(L\) and the jump \(L-1\to L+2\) shares a factor 3. The preceding jump \(u\) into \(L-2\) lies in \(\{-1,1,3\}\). Both steps have \(g=1\), including the possible drop by one at this height. At two adjacent cancellation-free steps the consecutive jumps \(u,v\) satisfy \(u d_{\rm prev}^2\equiv v\bmod 2a_{\rm middle}\), by eliminating the middle denominator and using oddness. With \(v=3\) the test modulo 5 forces \(u=3\). Two rises by three force \(3\mid b\) since \(b/a\bmod3\) evolves by \(x\mapsto x(x+1)\) and all three residues reach zero within two steps. This divisibility persists through \(b_t\).

Apply (6) afresh through \(t\) with \(Y=4H\). There are \(o(H)\) irregular choices, even if \(t/H\) is enormous. After the crossing there are \(\gg H\) rises, of which at most \(\pi(4H)\) introduce a small prime by persistence. Hence some \(d_k\), after the crossing and before \(t\), is prime.

**Primality propagates.** Suppose \(k<j\le t\) and \(d_{j-1}=p\) is prime. Then \(j\gg H,\ \log p=\Theta(2^j)\), \(g_{j-1}=1\) and
\[
 p^2/2-p<d_j<p^2/\eta.
\]
In \(b_{j+1}\) keep \(p\) and all exact powers \(r^e\parallel d_j\) with \(r>3,\ r^e>(4H)^2\). They occur there with unchanged exponents, by (1) and the valuation formulas. In particular \(p\) cannot divide \(d_j\) since \(p>g_j\). Write \(W_r=(e+1)\log r/2,\ W_p=\log p\). For any two retained entries \(W_r\le W_l\), the shifted barrier and (1) imply
\[
 \exp(3W_r)\le D(H+3+3rl).
\]
As \(W_r>\log(4H)\), with \(K=\log(6D)\) we obtain
\[
 3W_r\le\log r+\log l+K,\quad W_l\ge2W_r-K,\quad
 \log r^e=2W_r-\log r\le W_l-W_r+K.
 \tag{15}
\]
If \(p\) had the largest weight, the last inequality would telescope over all the smaller entries, bounding their total log mass by \(\log p+O(j)\) since \(W-K\) doubles. The omitted powers contribute at most \((4H)^2\log((4H)^2)+\log(4H_2)=o(\log p)\). This contradicts the size of \(d_j\).

Thus a weight above \(\log p\) exists and is at least \(2\log p-K\). Its exponent must be one since otherwise \(W_r\le(3/4)\log d_j\). The sharp barrier for \(p,r\) gives \(r\ge p^2/D\). Now \(d_j/r<D/\eta<9/2\) is odd. If it is three and \(j<t\), then \(3\mid b_j,d_j\) forces \(g_j=3\). Moreover \(3p^2/D\le d_j<p^2/s_{j-1}\), giving \(a_{j+1}<2a_j/3<2DH/9<\eta H\), impossible. At \(j=t\) the quotient three is excluded by \(P\mid d_t\) and \(r>P>3\). Hence \(d_j\) is prime. Induction forces \(d_t\) prime although \(P\mid d_t\) and \(d_t>P\). This proves (13).

The essential inequalities (8), (9), (12) and (15) compare prime-power mass with a first loss that must occur **somewhere in the future**. They do not require a finite-state model of the unbounded trajectory.


## 5. The bounded problem reduces to one degree-256 return

**Theorem D.** Put
\[
 A=(8,11,16,13,16,11,8,13),\quad
 f_j(x)=x(x+A_{j+1})/A_j,\quad
 F=f_7\circ\cdots\circ f_0
\]
with cyclic subscripts. For any path of \(n\) fresh steps having all \(n+1\) numerators in \([2,31]\), its edges in \([152,n-78)\) follow \(A\) up to phase, all with \(g=1\). Hence a hypothetical infinite orbit eventually bounded by 31 has this exact tail. The statement for 31 uses a finite exhaustive Python certificate. The eventual statement at 16 has a separate kernel proof for the upstream recursion.

Here is how the calculation implies a theorem about an infinite input. Generate all edges \(a\to c\) with \(2\le a,c\le B,\ g\) odd positive, \(gc<2a,\ (a,gc)=1\), and opposite parities. At a prime power \(m=p^k\), carry a set of possible denominator residues. Set \(h=p^{v_p(ag)},\, D=p^{v_p(2a)}\), checking that both divide \(m\). For \(x\) in the incoming set enforce the source unit conditions at \(p\) and \(x+gc\equiv a\bmod D\). For all lifts \(z\bmod mh\) of \(x\), retain
\[
 \frac{z(z+gc)}{h}\,(ag/h)^{-1}\bmod m
\]
when integral with the required output unit condition at \(p\). This contains every genuine image. Combine these finite sets into a vertex together with the previous graph vertex. A refinement pass starts with all residues at every previous vertex. Forgetting digit history and correlations only enlarges the language. The test never relies on a surviving path being realizable.

Delete sinks repeatedly, then sources repeatedly. A round can remove at most one edge at the corresponding end of a surviving path. Cuts add over passes. The final check scans every edge and consecutive edge pair, using the fact that the eight ordered numerator pairs of \(A\) identify their phases uniquely. [symbol_graph.py](experiments/symbol_graph.py) gives the following counts at 31.

| Moduli added | Reachable vertices / edges | After trimming | Left / right cut |
|---|---:|---:|---:|
| \(32,27,25\) and primes 7 through 31 | 448326 / 519877 | 18414 / 20232 | 70 / 36 |
| \(49,169,243,625\) | 177885 / 194992 | 38410 / 42801 | 57 / 18 |
| \(1024,289,961\) | 275031 / 293772 | 9872 / 9872 | 25 / 24 |

For the Lean route at 16, a 19-edge kernel computation enforces the central triple at offsets 12, 13, 14 and the cancellation at edge 13. Overlaps determine all later edges. If the remainder numerator bound holds from upstream index \(T\), `forced_word` exhibits a phase-zero start between \(\max(6,T)+14\) and \(\max(6,T)+22\). This is an infinite-tail classification obtained by sliding a necessary check. It does not strengthen the old uniform termination window to 16.

**Exact remaining problem.** Let \(E_N\) be the profinite set of phase-zero inputs satisfying all domain tests for \(8N\) steps of \(A\). Put \(E_\infty=\bigcap_N E_N\) and write \(\Delta b=(b)_p\) for the diagonal embedding. Then
\[
 \begin{split}
 &\exists\text{ nonterminating upstream input eventually bounded by }31\\
 &\qquad\Longleftrightarrow\quad
 \exists\, b\in\mathbb Z,\quad b>16,\quad \Delta b\in E_\infty .
 \end{split}
 \tag{16}
\]
The forward implication takes a late phase-zero denominator in Theorem D. Conversely \(8/b\) is then a valid input. Since \(b/8>2\), each new reciprocal exceeds the previous chosen denominator and the local domain tests enforce actual greedy steps. The same equivalence holds with any ceiling from 16 to 31. The return \(F\) has degree \(256\), \(F(0)=0,\ F'(0)=1\) by telescoping the linear coefficients, and \(F(b)>b\) at such positive survivors. The domain restrictions inside the cycle are essential.

## 6. Exact local inverse trees and periodicity

In the table, a block begins at the indicated phase and ends with the next division by the relevant prime, including that division. At 2, use odd-phase/even-phase pairs after the initial single step. In each listed residue ball, the expansion is the factor multiplying \(p\)-adic distance on that block. All the displayed regular branches are onto the indicated target.

| Prime | Starting phase | Allowed input residues | Expansion | Target |
|---|---|---|---:|---|
| 2 | initial 0 | \(13\bmod16\) | \(2^3\) | odd |
| 2 | 1, 3 | \(7,9\bmod16\) | \(2^3\) | odd |
| 2 | 5, 7 | \(1,7\bmod8\) | \(2^2\) | odd |
| 11 | initial 0 | \(2,9\bmod11\) | 11 | \(\mathbb Z_{11}\) |
| 11 | 2 | \(4,5\bmod11\) | 11 | \(\mathbb Z_{11}\) |
| 11 | 6 | \(1,3,6,8\bmod11\) | 11 | \(\mathbb Z_{11}\) |
| 13 | 0 | \(4,11\bmod13\) | 13 | \(\mathbb Z_{13}\) |
| 13 | 4 | \(6,9\bmod13\) | 13 | \(\mathbb Z_{13}\) |

For odd \(p\), simply run the previous unit-denominator steps over \(\mathbb F_p\) and impose \(x+A_{j+1}=0\) at \(A_j=p\). All four secants in a regular four-step block are units when inputs agree in the specified starting class. At 11 the phase-6 class 10 also passes the one-digit test, with zero derivative. Modulo 121 **all eleven lifts** give the next phase-2 residue 7 modulo 11, excluded by the next block. The phase-6 block requiring this test in \(E_N\) always has that successor. The last two steps after the last phase 5 impose no 11-adic test.

At 2 the secant of a pair of odd-phase inputs in the same class has valuation 1, and at an even phase it is odd. Testing the oddness of the two outputs gives the dyadic rows. In all cases (3) proves the exact distance factor. Normalize source and target balls to \(\mathbb Z_p\). The resulting isometry induces an injection and therefore a bijection at each finite depth, proving surjectivity and uniform conditional output measure. The [local calculation](experiments/cylinders.py) includes independent higher-precision checks.

**Theorem E.** Set \(P_*=2^{10}11^2 13^2=20939776\). For \(N\ge1\), \(E_N\) consists of exactly \(512^N/4\) classes modulo \(4P_*^N\). The local counts including endpoints are

| Prime | Modulus | Number of classes | Local Hausdorff dimension of the infinite set |
|---|---:|---:|---:|
| 2 | \(2^{10N+2}\) | \(16^N/2\) | \(4/10\) |
| 11 | \(11^{2N}\) | \(8^N/2\) | \(\log8/\log121\) |
| 13 | \(13^{2N}\) | \(4^N\) | \(\log2/\log13\) |

Indeed there are \(4N-1\) complete dyadic pairs after phase 0, then an unrestricted odd phase. At 11 there is the initial two-step block, \(N\) phase-2 blocks and \(N-1\) phase-6 blocks. At 13 there are \(2N\) four-step blocks. Other primes impose no constraints since all successive numerators have prime factors in \(S=\{2,11,13\}\). CRT gives the formula. In particular
\[
 \mu(E_N)=\frac1{16}\left(\frac1{40898}\right)^N,\qquad
 \mu(E_\infty)=0
\]
for normalized Haar measure on all of \(\widehat{\mathbb Z}\), before conditioning on oddness. Along each regular full period the local exponents of distance expansion are \(10,2,2\). The real logarithmic height multiplies asymptotically by 256 per period.

For the dimensions, after the initial boundary each block yields disjoint equal-radius balls. Counting the covers proves the upper bound. Giving the children equal mass gives mass \(\ll r^\delta\) to every ball of radius \(r\) by comparing adjacent depths, proving the lower bound. The product has dimension the sum of the three displayed numbers in the maximum of the standard local metrics, by the same covering and mass arguments at a common radius. The product of all other \(\mathbb Z_p\) factors is free. No metric-independent finite dimension on all of \(\widehat{\mathbb Z}\) is asserted.

In fact let \(\mathcal K_B\) be the disjoint union over \(2\le a\le B\) of the profinite starts with an infinite admissible path confined to that range. For \(16\le B\le31\), its projection to the three local factors has **the same dimension**. The lower bound is \(E_\infty\). The upper bound follows from D, since a bounded number of steps takes every survivor to phase zero. Each possible prefix gives a nonconstant rational-coefficient polynomial on each factor. Off its finitely many critical points it is locally a similarity by (3) or the polynomial secant expansion. Cover this part by countably many balls. Separating the finitely many critical singletons in each coordinate leaves a countable union of products with dimension at most the displayed sum. The same argument works for the individual factors. In particular this full bounded survivor set is Haar-null.

### A theorem for a single ordinary input

**Theorem F.** On a nonterminating tail bounded by 31, both \(b_i\bmod M\) and \(d_i\bmod M\) are eventually periodic if and only if
\[
 4\nmid M,\qquad 11\nmid M,\qquad 13\nmid M .
 \tag{17}
\]
After alignment with phase zero even the following three sampled streams must **each** fail to be ultimately periodic.

* \(b_i\bmod4\) at odd phases.
* \(b_i\bmod11\) at \(i\equiv2\bmod4\).
* \(b_i\bmod13\) at \(i\equiv0\bmod4\).

Compare two runs of the word. If their corresponding stream agrees for \(k\) complete cycles, the differences of the initial denominators are divisible respectively by
\[
 2^{10k},\qquad 11^{2k},\qquad 13^{2k}.
 \tag{18}
\]
At 11 additionally require initial mod-11 agreement, provided by the preceding phase 6 when comparing sufficiently late shifts. In the odd-prime cases, agreement propagates up to the next division, and the critical exclusions make every relevant secant a unit. At 2 the denominator product in (3) contributes \(14k\) powers, the secants exactly \(4k\). This proves (18).

Now compare starts \(b_s,b_{s+8h}\), \(s\) a late multiple of eight, \(h>0\). If any sampled stream were ultimately periodic, taking a suitable multiple of its period would force arbitrarily high divisibility of the fixed positive difference. More quantitatively, if all three streams match and the initial mod-11 residues agree, the duration in complete cycles is at most
\[
 \left\lfloor\frac{\log(b_{s+8h}-b_s)}{\log P_*}\right\rfloor.
\]
The separate bounds use the three separate factors. For instance, if the first 13-adic mismatch occurs at four-step block \(j\), then \(v_{13}(b_{s+8h}-b_s)=j\) exactly. The [audit](proofs/AUDIT.md) includes the analogous dyadic offsets. In particular the fixed parameter rows of the prior construction force a periodic sample, so **no single integer can remain in those rows forever**.

For the converse in (17), on the odd part of any allowed modulus the pair of phase and denominator residue evolves deterministically on a finite set, since every \(A_j\) is a unit. Parity is fixed. Recover \(d_i\) by the same unit division. Conversely \(b_i=A_i d_i-A_{i+1}\) on the tail, so periodic choice residues would imply periodic denominator residues. The Lean theorem `denominator_spectrum` covers the denominator statement for eventual bound 16 on the upstream function. The other cases follow on paper from D and the displayed identities.

The obstruction in (17) is genuinely sample-wise. For example at phase 0 the two possible mod-13 inputs have \(4+11+11\equiv0\bmod13\). Comparing them by a unit secant would be invalid. At every one of the three primes fresh independent branch choices remain possible in the profinite model, even after fixing the numerator word forever.

## 7. Integer counts and an exact escape law

### Transients do not destroy the power saving

**Theorem G.** Let \(S_N(a,X)\) count positive integer \(b\le X\) giving \(N\) fresh steps with all \(N+1\) numerators in \([2,31]\), starting at \(a/b\) in lowest terms. Uniformly for \(X\ge1,\ N\ge0,\ 2\le a\le31\),
\[
 S_N(a,X)\ll X^\delta+ X(2/13)^{N/4},\qquad \delta=\frac{\log2}{\log13}\simeq0.27024.
 \tag{19}
\]
The implied constant can be large. In particular \(O(X^\delta)\) integer starts can survive forever at this ceiling. For a prescribed initial numerator and any fixed entrance time into that ceiling, the same infinite-survival exponent holds with a constant depending on both parameters.

**Proof.** Theorem D lets us reach phase 0 or 4 after \(\ell\le155\) steps, retaining \(\lfloor(N-\ell-78)/4\rfloor\) four-step blocks for large \(N\). The 13-adic tree permits \(2^k\) classes modulo \(13^k\) for \(k\) such blocks. A transient polynomial could have critical points, so the pullback needs a proof.

The [critical-point certificate](experiments/theory_graph.py) shows that any 45-edge path in the range satisfies \(v_{13}(2b_0+r_0)\le3\). For each first symbol start the 13-adic coordinate at \(z=-r_0/2\bmod13^8\) and propagate the precise residue, allowing all initial residues in the auxiliary filters of D. At 31 the depth-first search visits 181879 nodes including roots, has maximum retained length 44 and maximum accumulated loss \(\sum v_{13}(ag)=6\). If \(v_{13}(2b_0+r_0)\ge4\), then the first local tests agree and
\(f(b_0)-f(z)=(b_0-z)^2/(ag)\).
This gives at least \(8-v_{13}(ag)\) output digits. Later steps lose at most \(v_{13}(ag)\le1\) each. Even the proposed next edge past a retained path would have one output digit left. The search could therefore not discard an actual length-45 path with the assumed high valuation.

Fix the transient symbols and an initial residue modulo \(13^{\ell+4}\). By (3), two such paths remain congruent modulo \(13^4\) throughout the transient, and the valuation of each secant equals that of the derivative numerator. The total change in valuation of their difference is between \(-\ell\) and \(3\ell\). Each output class at depth \(k\) thus costs at most \(13^{3\ell}\) initial classes at the same depth in this part of the partition. All transient costs are bounded independently of \(N,X\). The count is \(O(2^k(1+X/13^k))\). Take the smaller of the available block count and \(\lfloor\log_{13}X\rfloor\). Bounded small \(N\) is absorbed in the constant.

For arbitrary fixed entrance time, a useful general lemma replaces the critical computation for **infinite** survival. If a subset of \(\mathbb Z_{13}\) has \(O(2^k)\) descendants in every ball after \(k\) more digits, this integer counting exponent survives pullback by any fixed nonconstant \(G\in\mathbb Q[T]\). Near a critical point \(z\) with first Taylor term \(c_e h^e\), split \(v_{13}(h)=j\) into balls of depth \(j+D\), \(D>v_{13}(e)\). For large \(j\) each secant on such a ball has valuation \(v_{13}(ec_e)+(e-1)j\). Its contribution is \(O_G((X/13^{j+D})^\delta)\) until integer scale, and all deeper shells together give \(O_G(1)\). Sum geometrically and use finitely many regular balls elsewhere. The [detailed argument](THEORY_AGENT.md) also explains why this gives no uniform result in the entrance time.

### Exact ordinary-density law from the eight phases

Condition on \(E_N\) for fixed \(N\ge1\), sampling positive ordinary denominators by natural density. All finite probabilities follow by CRT. Independence is used across local input coordinates only. The onto properties in §6 make the previous phase-7 denominator uniform odd at 2, the previous phase-6 denominator uniform at 11 and the current phase-zero denominator uniform at 13.

Other primes now matter **when the numerator word changes**. The full return modulo \(3,5,7\) sends every residue to zero. At 19 the first images \(0,3,17\) have multiplicities \(8,7,4\), and at 29 the first images \(0,7,25\) have multiplicities \(2,19,8\). The nonzero images go to nonzero fixed points. Thus the proportions remaining units when tested are always \(11/19\) and \(27/29\). Zero is absorbing modulo these primes on the word. This is why the same probabilities hold at every depth.

Classify a new attempted period at its **first** departure. The [derivation and complete table](experiments/README.md) and [enumerator](experiments/departures.py) use all odd classes modulo \(2^{15}\), and all classes modulo \(11^2,13^2\), consuming digits only at divisions. The only upward exits are

| Phase | New numerator | Conditional mass in one attempt |
|---:|---:|---:|
| 2 | 29 | \((5/22)(1/4)(27/29)=135/2552\) |
| 3 | 22 | \((1/8)(3/13)(47/121)=141/12584\) |
| 4 | 19 | \((1/32)(2/13)(5/11)(11/19)=5/3952\) |

The \(47/121\) includes \(4\cdot9\) regular lifts and 11 critical lifts at 11. Other departures leave 1 or at most 4 with 5 and 7 still in the denominator. At 4, only defect 3 with \(3\nmid b\) can survive. Its new denominator is 1 modulo 3, forcing \(3\to2\). Any \(3\to2\) leaves denominator 1 modulo 4, forcing \(2\to1\). The options \(2\to3\) and \(3\to4\) therefore create no cycle. A numerator of 1 terminates at the next subtraction.

The probability of another complete cycle is \(\rho=1/40898\). Completing it conditions precisely on \(E_{N+1}\), so summing over the first departing cycle is justified without an independence assumption. The unresolved mass after \(k\) attempts is at most \(\rho^k\), proving that the natural density of **ever exceeding 16 before termination** under this conditioning exists and equals
\[
 \frac{135/2552+141/12584+5/3952}{1-\rho}
 =\frac{11784721}{180273976}\simeq0.06537117.
\]
This says nothing about termination after the upward exit, or about exceptional individual inputs with no exit.

### What happens at the least ordinary lifts

There are two different minima in this question. The following are the least \(b_0>8\) over **all branches** giving the specified \(8N\) steps. The CRT search sums the 11 and 13 contributions, sorts, and binary searches the least admissible sum for each dyadic contribution. Each row refers to complete eight-step periods.

| \(N\) | Least \(b_0\) | \(r_{8N}\) | \(g_{8N}\) | \(a_{8N+1}\) |
|---:|---:|---:|---:|---:|
| 1 | 121229 | 3 | 3 | 1 |
| 2 | 24292165005 | 11 | 11 | 1 |
| 3 | 509540867355661 | 3 | 3 | 1 |
| 4 | 11928032086596799197 | 3 | 3 | 1 |

For the first seed \(b_0=121229\) is prime. The first three choices factor as \(5\cdot7\cdot433,\ 61\cdot199\cdot13759,\ 83\cdot231065001976561\). Their factors accumulate in the denominators, with \(3^4\) appearing at \(b_4\). The next attempted phase zero has defect 3 and that factor cancels. For \(N=2\), 11 enters precisely at \(b_{16}\), then cancels the full defect 11.

The narrower **prior row itinerary** fixes branch residues. Its least parameter is obtained by exact backward inversion of the eight supplied quadratics modulo the consumed product \(P_*^N\). At \(N=1\) its least \(b_0=10828032349\) gives the subsequent numerators \(11,16,13,16,1\). At \(N=8\) the subsequent numerators are \(11,16,29\) with no cancellation. This refutes automatic downward exit for those minima. See [orbits.py](experiments/orbits.py) and [verify.log](verify.log) for the seeds, valuation changes through prime 47 with exponent cap 10, and exact cancellation counts on 30759 small reduced inputs. Only the stated early factorizations are complete. Modular tracing retains enough precision for every division and is cross-checked by direct integer steps.


## 8. A one-prime quantitative target for excluding the integer

An integer solution to (16) would supply **many** ordinary integers at each sufficiently large resolution. This gives a sufficient criterion involving a signed exponential sum at just one prime, with a specific threshold. It permits some small representatives at every depth.

Let \(R_k\subseteq\mathbb Z/13^k\) be the phase-zero 13-adic tree after \(k\) four-step blocks, independent of conditions at all other primes. Set \(Q=13^k,\ H=2^k=|R_k|\), and let \(\|t\|\) denote distance to the nearest integer. Define
\[
 T(k)=\sum_{x\in R_k}(1-H\|x/Q\|)_+,\qquad
 B_k(h)=\sum_{x\in R_k}\exp(2\pi i h x/Q).
\]
The triangular kernel is the convolution of two intervals on the circle, normalized to height 1. With \(\operatorname{sinc}(u)=\sin(u)/u\) it gives the absolutely convergent identity
\[
 T(k)=1+\frac{2}{H}\sum_{h\ge1}\operatorname{sinc}^2(\pi h/H)\Re B_k(h).
 \tag{20}
\]
The mean of the translated statistic, integrated over the center on the real circle, is 1. The center 0 is the one we need. The exact tree relation \(B_k(13h)=2B_{k-1}(h)\) removes frequencies inherited from the preceding depth.

**Theorem H.** If there is a nonterminating rational eventually bounded by 31, then
\[
 \liminf_{k\to\infty} \frac{T(k)}{\log k}\ \ge\ \frac{2}{\log256}.
 \tag{21}
\]
Indeed take the integer \(b\) from (16). All \(b_j^*=F^j(b)\) are distinct ordinary integers in the local tree at every depth, and \(\log b_j^*\le C_b256^j\). At least \(\log k/\log256-O_b(1)\) of them satisfy \(b_j^*+11\le Q/(kH)\). Each gives two residues \(b_j^*\) and \(-11-b_j^*\) since the first quadratic is invariant under this reflection and its 13-adic input conditions allow both. For large \(k\) the two lists are disjoint modulo \(Q\), internally distinct, and each term contributes at least \(1-1/k\). This proves (21). In particular a bounded subsequence of \(T(k)\), or cancellation to \(o(H\log k)\) in the signed sum in (20) along any subsequence, would rule out *every* such rational. There are order \(H\) frequencies with appreciable weight, so a bound \(|B_k(h)|\le H^{1-\varepsilon}\) for small fixed \(\varepsilon>0\) would be insufficient by the triangle inequality alone.

[diagonal.py](experiments/diagonal.py) computes \(QT(k)\) as an integer. For each parent \(x\bmod13^k\) the output after \(k\) blocks at \(x+13^k t\) is affine in \(t\bmod13\). This follows by (3) since the inputs agree modulo 13 up to the final division. The slope is the product of derivative numerators and inverses of the unit parts of the input numerators, nonzero by §6. The two prescribed next residues determine both child digits. Direct all-digit tests cross-check this through depth 9. At depths \(4,6,8,9,11,15,16\) the statistic is zero. At depth 18 it is between 0.919 and 0.920. These are checks of the observable. **No asymptotic cancellation has been proved.**

## 9. What broke and what survived

| Idea | Audit |
|---|---|
| Finite semigroup | The alphabet at fixed \(B\) is finite. The composition semigroup of the underlying polynomials is infinite by degree growth. Admissible edges have partial domains and require phase data. |
| Every polynomial fails to be integer-valued | The legal step \(2/7\to3/35\) with \(d=5\) gives \(x(x+3)/2\), integer-valued on all integers. Conversely \(ag\) would have to divide the second difference 2 for a generator to be integer-valued. For \(a>1\) the only exception is \(a=2,g=1\) with odd \(r\). Even a non-integer-valued polynomial can have a wandering integral orbit, for example \((x^2+1)/2\) on odd integers \(>1\). |
| Discriminant tower and genus | For a fixed word the affine equations over \(\mathbb Q\) eliminate successively to one free variable \(b_0\). The graph is an affine line. The nested squares concern the inverse projection. They do not give a high-genus obstruction to forward integrality. |
| Fixed rational-map coding | The earlier obstruction compares one fixed map at **each** step with low-height relations. A periodic sequence of eight maps gives one polynomial only after eight steps. Its degree 256 matches the subsampled height growth. Applying the earlier degree-two argument directly to \(F\) would change the time scale. |
| Finiteness of integral points by dynamical Siegel | Silverman’s rational-map theorem requires the second iterate to be nonpolynomial, as explained in [Benedetto et al., Current trends and open problems in arithmetic dynamics, Theorem 21.2](https://www.ams.org/journals/bull/2019-56-04/S0273-0979-2019-01665-6/S0273-0979-2019-01665-6.pdf). Our return is polynomial. |
| Primitive divisors and freezing alone | On the cancellation-free word each \(d_i>1\) is already coprime to \(b_i\), so a fresh prime occurs at every step. Future numerators can still avoid these primes. What helps in the unbounded case is a compulsory crossing and a quantified cost of an exponent loss. |
| Global contraction from a mean defect | Uniform sampling on \((0,2)\) has the advertised negative log mean. On a complete period here \(\prod s_i=1\) exactly. Drift cannot be imposed on the conditioned process. Equations (2), (9) and (12) give a deterministic comparison instead. |
| Periodic numerator implies periodic local choice | The independent full branches in §6 invalidate this inference on profinite paths. Equation (17) gives the opposite necessary behavior for ordinary integer survivors at the three relevant primes. |
| Small dimension excludes integers | A zero-measure expanding survivor can contain an integer. For instance \(x(x+1)/3\) fixes 2, and its integral tree over \(\mathbb Z_3\) has two full branches of expansion 3. Counting or measuring alone misses the issue of wandering integers. |
| Complexity or automata | A deterministic finite-state stream without external input would eventually repeat, excluded by Theorem F. This gives no obstruction to a nonperiodic automatic sequence read from index digits. No transcendence criterion for such nonlinear inverse compositions was established. |
| Farey geometry | Consecutive fractions satisfy \(a_i b_{i+1}-a_{i+1}b_i=b_i^2/g_i\). The determinants are generally huge. Farey-neighbor arguments requiring determinant 1 cannot be applied. |

The main novelty relative to the supplied work is the quantitative first-loss comparison with **two weights per prime**, the resulting growth and primality theorems, and the use of the complete local trees to classify individual residue streams, control critical pullbacks and isolate (21). The CRT, secant identity, tree dimensions and transfer-operator notation in isolation are standard tools. The paper [Pihko, Remarks on the “Greedy Odd” Egyptian Fraction Algorithm II](https://www.fq.math.ca/Papers1/48-3/Pihko.pdf) and the local Wang note provide background on prescribing finite behavior. We use the supplied upstream convention throughout.

## 10. Verification and Round 2

The [complete log](verify.log) was generated by `bash verify.sh` at the workspace root. The Lean checkout is `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. [check.sh](proofs/check.sh) serializes each invocation with `flock /tmp/math-sprint-lean-build.lock lake env lean` and uses a temporary directory for local modules. The target type is checked explicitly. The printed proof dependencies contain only `propext`, `Classical.choice` and `Quot.sound`, or a subset. No proof uses the open declaration.

| Scope | Verification |
|---|---|
| Prime-power retention, sharp two-prime trap for jumps \(\le3\), weighted transfer and doubling | [growth_core.lean](proofs/growth_core.lean). [root_growth.py](experiments/root_growth.py) tests both CRT orientations, valuation cases and the weighted identities with integer inputs. |
| General pair identity, 2 and 13, critical exclusion at 11 | [framework_core.lean](proofs/framework_core.lean) and [eleven.lean](proofs/eleven.lean) |
| Eventual bound 16 forces the word for the actual upstream function. Denominator periodicity spectrum and conditional termination | [forced_word.lean](proofs/forced_word.lean) and [upstream.lean](proofs/upstream.lean) |
| Graph through 31, critical exclusion on transients, local classes, minima, valuation traces, conditional exits | Exhaustive finite subclaims and numerical checks in [experiments](experiments/README.md). The extensions to all lengths use the arguments above. No Lean certificate at 31. |
| Asymptotic A–C, dimensions, choice spectrum, counting passage, density limit and (21) | Mathematical proofs in this report, with [additional details](THEORY_AGENT.md). Only the specified constituent lemmas are formalized. |

**Priorities for the next session**

1. **Attack the signed sum (20) at zero.** Prove \(\liminf T(k)/\log k<2/\log256\). The terms with \(13\mid h\) have an exact recursive description. The unresolved part is cancellation of the real parts for primitive frequencies, up to and beyond \(2^k\). A magnitude estimate that discards their phases faces a much larger target. A negative test would be a fixed positive integer whose 13-adic iterates alone produce many near-zero representatives without being integral at 2 and 11. If that occurs, use two local trees jointly.
2. **Push prime propagation past the quotient three.** Does bounded rise three already force boundedness with no hypothesis on \(g_i\)? The last inequality in (15) still controls the total contribution of smaller weights when \(g_i=O(a_i^{2/3})\). Larger constants permit a cofactor 5 or a longer succession of cofactors. Determine whether those sequences can reach a required old prime at the loss time. For larger rise bounds the analogue of (15) needs to account for \(J-1\) primes simultaneously.
3. **Test rigidity beyond the classified language.** For general \(B\), find a theorem for recurrent components with several possible successor words. The exact local problem is whether each indefinitely admissible path has enough controllable secants at a common prime, including passages near critical points. A proof that bounded tails eventually enter the eight phases, combined with a proof of the first hypothesis, would settle bounded numerators. It would still leave the unbounded case.
4. **Verify the asymptotic argument in Lean.** Start with (6) and the uniform exceptional count using (9). Dependence on \(Y\) instead of the horizon \(n\) is necessary in the second application at time \(t\) in §4. The next target is the induction from a prime \(d_k\) to \(d_t\), paying special attention to the possible large power of three.

No `OMA.solution` or `OMA.disproof` is declared.

