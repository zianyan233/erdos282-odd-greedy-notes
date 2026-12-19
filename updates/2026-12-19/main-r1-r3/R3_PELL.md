# A uniform restriction for every pair in the eight-cycle

Suppose **one ordinary integer** \(b_0>16\) survives the entire legal word \(A=(8,11,16,13,16,11,8,13)\), with cyclic subscripts. Thus
\[
 d_i=(b_i+A_{i+1})/A_i,\quad b_{i+1}=b_i d_i,\quad
 H_i=\log b_i=\kappa 2^i+O(1),\quad\kappa>0 .
\]
Use \(S=\{2,11,13\}\) and let \(\mathcal D\) contain exactly the primes dividing any \(b_i\) or \(d_i\), past or future. These sets are disjoint. Put \(D=256,\ j=i+8r\), with \(i\ge0,\ r\ge1\). Consider both
\[
                   L=b_j-b_i,\qquad L=b_j+b_i+A_{i+1}.
\]
The first includes each individual factor of the Vandermonde from [Round 2](R2_GLOBAL.md) at \(i\equiv0\bmod8\). The second is the raw secant factor at which two orbits merge after one more step.

**Theorem.** Write \(R(L)=\prod_{\ell\mid L,\ \ell\notin S\cup\mathcal D}\ell\), taking each prime once. For either choice of \(L\),
\[
                \log R(L)\gg r\qquad (r\to\infty)
                                                                    \tag{1}
\]
**uniformly in the starting phase and index**. In fact
\[
             \log R(L)\gg r+\log(i+2)\qquad(i+r\to\infty).          \tag{2}
\]
Constants can depend on \(b_0\). There is no exceptional set of pairs and no radical conjecture in these bounds. The primes in (1) may have smaller periods than \(r\) modulo the prime. This is a restriction on the entire complement of the orbit's prime support, without claiming a primitive divisor of each period.

## 1. Separating primes that ever enter the orbit

At \(p\in\mathcal D\) let \(s_p\) be the first raw index with \(p\mid b_{s_p}\) and \(e_p=v_p(b_{s_p})\). The exponent stays fixed thereafter since \((d_i,b_i)=1\). For either choice of \(L\),
\[
       (L)_{\mathcal D}=B^2 E,\qquad
       B=b_i\ \text{for the difference},\quad B=d_i\ \text{for the sum},
       \qquad 1\le E\ll r.                                         \tag{3}
\]
Here the left side takes complete prime powers. In particular in the split phase of [the previous factorization](repo-latest/docs/R2_ADELIC.md), both factors \(u,v\) of \(d_i\) contribute their full squares to the sum.

To prove this, write \(F_i\) for the return at phase \(i\). In normalized coordinates \(z=b_i/A_i\) each map is \(z\mapsto z+(A_i/A_{i+1})z^2\). Consequently at every \(p\notin S\)
\[
 F_i(X)=X+\frac{2439}{286 A_i}X^2+O(X^3)
                      \quad\text{in }\mathbb Z_p[X],\qquad 2439=3^2\cdot271 .
\]
This uses \(\sum_{h=0}^7 A_h/A_{h+1}=2439/286\). At \(u\in p\mathbb Z_p\) on the orbit, \(\lambda=v_p(F_i(u)-u)\ge2v_p(u)\), with equality unless \(p=3,271\). The valuation is finite by strict growth. It is unchanged by advancing both inputs by one raw step, whose secant is a unit on this ball. In particular once \(p\) enters, the excess \(\lambda-2e_p\) is constant, say \(c_p\).

At every such start
\[
               v_p(F_i^r(u)-u)=\lambda+v_p(r).
\]
Indeed for a return or an iterate \(T\) with \(w=T(u)-u\), \(v_p(w)\ge2\), expansion gives \(T^k(u)-u\equiv w\sum_{a=0}^{k-1}T'(u)^a\bmod w^2\). Since \(T'(u)\equiv1\bmod p\), the sum is a unit for \(p\nmid k\), and for \(k=p\) is \(p\bmod p^2\) as \(p\) is odd. Iteration proves the claim.

A prime of \(\mathcal D\) cannot divide \(b_j-b_i\) before it divides \(b_i\). Otherwise the return orbit is periodic modulo \(p\) starting at a nonzero residue and eventually hits the fixed zero, impossible. For the sum use
\[
 A_i(b_{j+1}-b_{i+1})=(b_j-b_i)(b_j+b_i+A_{i+1}).
\]
A prime of \(\mathcal D\) in the sum must already divide \(b_{i+1}\) and cannot divide \(b_i\), so it divides \(d_i\). Conversely every such prime divides the sum, with precisely the valuation of the next difference. Thus in both cases
\[
 E=\prod_{p\mid B}p^{c_p+v_p(r)}
      \le r\prod_{p\in\mathcal D\cap\{3,271\}}p^{c_p}.
\]
This proves (3).


## 2. A quadratic estimate with a moving right side

Suppose \(Z,Y\) are positive integers, \(d>1\) squarefree and
\[
             Z^2-dY^2=M\ne0,\qquad
             h=1+\log|M|,\qquad T=1+\log(Z+Y\sqrt d).
\]
For every prime \(\ell\) we use
\[
         v_\ell(Y)\log\ell\ \ll\
          (2\ell d)^{C} h\,\big(1+\log^+(T/h)\big)^2              \tag{4}
\]
with an absolute \(C\) and \(\log^+x=\max(0,\log x)\). In particular the term involving \(T\) uses the **ratio** of heights.

Here are details of the external input. For multiplicatively independent \(\ell\)-adic units \(\alpha_1,\alpha_2\) in a number field of degree \(n\le2\), take \(L_j\ge\max(1,h_{\rm abs}(\alpha_j),\log\ell)\), using absolute logarithmic Weil height. For positive integers \(b_1,b_2\), [Bugeaud's survey, Theorem H, p. 6](https://www.birs.ca/workshops/2012/12ss131/files/bugeaud_LFL.pdf#page=6) gives, with \(v_\ell(\ell)=1\), a weakened form of the Bugeaud–Laurent bound, namely
\[
 v_\ell(\alpha_1^{b_1}-\alpha_2^{b_2})\log\ell\ll
 \ell^C L_1L_2\big(1+\log^+(b_1/L_2+b_2/L_1)\big)^2.             \tag{5}
\]
The factors depending on degree are bounded and all powers of \(\log\ell\) and \(\ell\) have been absorbed in the polynomial. The coefficient \(b_1\) is divided by the height parameter of the *other* number. We use the theorem as a published result, without a local formalization.

For clarity, a unit \(\varepsilon>1\) of norm one generating the positive norm-one units of \(\mathbb Q(\sqrt d)\) can be taken with \(\log\varepsilon\ll d^2\). Here is an elementary bound. For each \(Q=(10d)^j\), \(j\ge1\), take \(1\le y\le Q\) and integral \(x\) with \(|x-y\sqrt d|\le1/Q\) by pigeonholing fractional parts. The nonzero integer \(m=x^2-dy^2\) has \(|m|\le3\sqrt d\), and \(y\ge Q/(3\sqrt d)\). The positive values \(x+y\sqrt d\) strictly increase with \(j\). There are \(O(d^{3/2})\) triples \((m,x\bmod|m|,y\bmod|m|)\), so two coincide among that many initial indices with a large enough constant. Dividing the larger quadratic integer by the smaller then gives an element of \(\mathbb Z[\sqrt d]\) of norm one, greater than one and of logarithm \(O(d^{3/2}\log(2d))\). The least such positive unit above one in the full ring of integers exists by discreteness of its integral trace \(\varepsilon+\varepsilon^{-1}\ge3\). Reduction by its powers proves the generation claim and gives \(\log\varepsilon\gg1\).

Set \(W=Z+Y\sqrt d\), let a prime denote conjugation, and choose \(k\ge0\) so that \(\gamma=W\varepsilon^{-k}\in[1,\varepsilon)\). Thus \(k\ll T\) and \(|\gamma'|=|M|/\gamma\). The algebraic integer \(\gamma\) has height \(O(h+d^2)\), and so does \(\gamma'/\gamma\). At a place over \(\ell\), if \(v_\ell(Y)\le v_\ell(M)\), (4) follows at once. Otherwise \(W-W'=2Y\sqrt d\) has larger valuation than \(M\). Since both factors of \(WW'=M\) are integral, they have the same valuation, and \(W/W'\) is a unit. Then
\[
   v_\ell(Y)\le v_\ell(M)+v_\ell(W/W'-1),\qquad
   W/W'=\varepsilon^{2k}/(\gamma'/\gamma).
\]
If \(k=0\), then \(\log Y\le\log W<\log\varepsilon\). Otherwise, in the independent case apply (5) to \(\varepsilon,\gamma'/\gamma\), with exponents \(2k,1\) and \(L_1=C_1(d^2+\log\ell), L_2=C_1(h+d^2+\log\ell)\) for a sufficiently large absolute \(C_1\). This proves (4).

In the dependent case \(\gamma'/\gamma\) must itself be a global unit, since a nonzero power is a unit. Hence \(W/W'=\pm\varepsilon^m\) for some \(0<m\ll T\) by its absolute value. To bound its proximity to 1, put \(a=\ell^2-1\). The residue field has degree at most two, so \(\varepsilon^a\equiv1\) in the residue field. The valuation of \(\varepsilon^{2a\ell^2}-1\) is strictly above \(1/(\ell-1)\), by the binomial expansion and ramification index at most two. Its valuation times \(\log\ell\) is \(O(\ell^4\log\varepsilon)\) by the nonzero integer norm. Raising this unit power to the \(m\)-th power adds \(v_\ell(m)\) to the valuation of its difference from one, again by binomial expansion. Since \(W/W'-1\) divides \((W/W')^{2a\ell^2}-1\) locally, this gives (4) also in this case, using \(\log T\le\log h+\log^+(T/h)\).


## 3. Uniformity in both indices

Write \(L=b_j-t\) with \(t=b_i\) or \(-b_i-A_{i+1}\), and put \(a=A_{j-1}\). Completing the last square gives
\[
 Z=2b_{j-1}+A_j,\qquad
 Z^2-4aL=A_j^2+4at=M,\qquad 4aL=dY^2
\]
where \(d\) is squarefree. The sign of \(M\) is positive for the difference and negative for the sum, since \(b_i>16\), \(A_j\le16\) and \(a\ge8\). Thus \(h\asymp H_i\). If \(d=1\), the factorization \((Z-Y)(Z+Y)=M\) implies \(Z+Y\le|M|\), impossible for \(r\) sufficiently large since \(\log L=H_j+O(1)\), \(H_j/H_i\asymp D^r\). For \(d>1\) we have \(T\asymp H_j\).

In fact the proof gives a slightly more informative alternative. Set
\[
 U(L)=\prod_{\ell\notin S\cup\mathcal D,\ v_\ell(L)\text{ odd}}\ell,\qquad
 K(L)=\max\big(\{1,U(L)\}\cup\{\ell:\ell\mid R(L)\}\big).
\]
By (3) the squarefree part \(d\) is at most a constant times \(rU(L)\), since \(B^2\) is a square and \(S\) is fixed. Also the total log contribution to \(L\) of \(\mathcal D\) is at most \(2\log B+O(1+\log r)=O(H_i+\log(2r))\). Every other prime belongs to \(S\) or divides \(R(L)\), and hence is at most \(13K(L)\). At each such prime,
\[
            v_\ell(L)\le 1+2v_\ell(Y).
\]
Apply (4) and sum over these primes. There are at most \(3+K(L)\) of them, and \(1+\log^+(T/h)\ll1+r\). Enlarging the absolute polynomial exponent as needed gives
\[
                 D^r\ll H_j/H_i\ll\big((1+r)K(L)\big)^{C'} .
\]
Thus at every sufficiently large lag, either the outside primes of odd valuation have product at least \(\exp(cr)\) or one outside prime alone is at least \(\exp(cr)\), for a common \(c>0\). The claim allows that one large prime to have even valuation. As \(K(L)\le R(L)\), this proves (1). In particular the conclusion also supplies a prime outside \(S\cup\mathcal D\) of size \(\gg r\) by the elementary Chebyshev upper bound for the product of small primes.

For (2) use (1) whenever \(r\ge (\log_D(i+1))/6\) and \(i+r\) is large. In the remaining range \(i\) tends to infinity. The [reflected polynomial argument of Round 2, §7.1, equation (9)](R2_GLOBAL.md#71-the-polynomial-recording-a-reflected-return) gives a log product \(\gg iD^{-4r}\gg i^{1/3}\) for the sum at \(i\), using [Bérczes, Evertse and Győry, Theorem 2.2](https://arxiv.org/pdf/1301.7168#page=4). Its primes have a nonzero eventual cycle, hence never occur in a choice or denominator. For the difference use the sum at \(i-1\) and the secant identity in §1. The slightly smaller index still falls in the range of (9) since \(1/6<1/5\). This proves (2).

In particular for each \(n>m\), taking \(i=8m,\ r=n-m\) controls the prime support of \(x_n-x_m\) separately, simultaneously for all pairs as \(n\) grows. The bound tolerates reuse of the same primes at many different pairs. It does not increase the log size required beyond the available \(H_j\) or contradict the known log lcm. The existence of a single integer survivor remains unresolved.

[The finite check](experiments/r3_pell.py) verifies the return coefficient and tests both valuation identities and square completions at all eight phases, including the two exceptional primes. The uniform estimates are paper proofs.

