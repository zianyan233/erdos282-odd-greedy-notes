# Integral returns, inverse factors and the scale of the adelic tests

This note supplements [the main Round 2 report](THEORY_REPORT_R2.md) and uses [Round 1, §§5–8](THEORY_REPORT.md). The sharp distinction is between a wandering integral orbit and one satisfying the local conditions in (16). The first exists. The second remains unresolved. The proofs below are mathematical arguments. The linked scripts check specified finite assertions. The separate Lean work is indexed in the main report.

## 1. A criterion with just one return value per period

Use cyclic indices on \(A=(8,11,16,13,16,11,8,13)\), and put
\[
 B_0(X)=X,\qquad B_{i+1}(X)=f_i(B_i(X)),\qquad
 f_i(X)=X(X+A_{i+1})/A_i,\qquad F=B_8 .
\]
Write \(b_i=B_i(b)\), \(x_j=b_{8j}=F^j(b)\), \(S=\{2,11,13\}\), \(P_*=2^{10}11^2 13^2\). A **legal** start is an integer \(b>16\) with \(\Delta b\in E_\infty\) as defined in Round 1. On a legal orbit, all \(b_i\) and \(d_i=(b_i+A_{i+1})/A_i\) are units at every \(p\in S\). Indeed every \(d_i\) is an integer, so any prime acquired by \(b_i\) persists, contradicting coprimality at a later phase with numerator divisible by that prime. In particular \(x_0,x_1,\ldots\) are distinct and increasing.

**Proposition 1.** With \(b>16\) odd, each of the following is equivalent to legality.

1. Infinitely many \(x_j\) are integers coprime to 286.
2. For arbitrarily large \(j\), \(x_j\) is integral and the reduced positive denominator of \((F^j)'(b)\) is \(P_*^j\).

The integrality condition alone fails. In fact, for \(L=\operatorname{lcm} A_i=2288\) and \(y_i=b_i/A_i\),
\[
 y_{i+1}=y_i+(A_i/A_{i+1})y_i^2 .
\]
The lattice \(L\mathbb Z\) is forward invariant. Every \(b=8Lm,\ m\in\mathbb Z_{>0}\), has strictly increasing integral returns. The [Lean example](proofs/r2_integral.lean) also tests a family with a legal beginning.

**Proof of the first criterion.** At any prime, \(v_p(b_i)<0\) implies \(v_p(b_{i+1})=2v_p(b_i)-v_p(A_i)<0\). Infinitely many integral returns imply every intermediate \(b_i\) is integral. We prove that no \(b_i\) can be a nonunit at any of the three primes.

* At \(p=11,13\), the only step that could remove a last factor is one with \(A_i=p\). Here \(i>0\) and \(b_i=b_{i-1}(b_{i-1}+p)/A_{i-1}\). If \(p\mid b_i\), then \(p\mid b_{i-1}\) and \(v_p(b_i)\ge2\). Thus a factor once acquired persists.
* At 2 examine odd *indices* \(j\), with \(m=v_2(b_j)\), \(e=v_2(A_{j+1})\). Successive \(e\)'s are \(4,4,3,3\). When \(m>0\), the intervening \(b_{j+1}\) is even, and at the next odd index
  \[
  m'=v_2(b_{j+2})=
  \begin{cases}
  2m-e & m<e,\\
  \ge m+1 & m=e,\\
  m & m>e.
  \end{cases}
  \]
  Thus \(m=1\) fails integrality, \(m\ge4\) persists, \(m=3\) either reaches 2 or persists above 3, and \(m=2,e=3\) leads to 1. The sole possible recovery is \(m=2,e=4\). Write \(b_j=4u\), \(u\) odd. Then
  \[
  b_{j+2}\equiv u(u+4) A_{j+2}/A_j\equiv3\bmod8.
  \]
  If \(j+2\) is phase 3, then \(b_{j+3}+11\equiv8\bmod16\), so the next division fails. If it is phase 5, then \(b_{j+3}+13\equiv0\bmod16\), forcing positive \(m\) at phase 7 with \(e=3\). That case leads to a failed division or \(m\ge4\) forever. In the latter case even-index returns are also even. This excludes every positive \(m\). All subsequent even indices are odd-valued as well, since the preceding numerator is odd and the following one even. The starting value is odd by hypothesis.

Thus \(v_p(b_i)=0\) for every \(p\in S\), with no claim about their prime factors outside \(S\). Since \(b_{i+1}\) is integral and \((b_i,A_i)=1\), each \(d_i\) is integral and odd. These are exactly the required domain tests. The converse follows from the observation preceding the proposition.

**Proof of the derivative criterion.** The ordinary chain rule gives
\[
 (F^j)'(b)=\prod_{i<8j}(2b_i+A_{i+1})/A_i .
\]
The denominator product has \(2\)-valuation \(14j\) and valuations \(2j\) at 11 and 13. The numerator contributes at least \(4j\) factors of 2, one at each odd index. Equality at 2 forces each odd-index input to be odd because \(8\mid A_{i+1}\) there. Equality at \(p=11,13\) means each derivative numerator is a unit. At \(A_i=p\) this forces \(b_{i-1}\) to be a unit by inspection of the preceding derivative numerator, hence also \(b_i\). Integrality follows as in the first proof. This yields the required domain tests through arbitrarily many periods. Conversely legal starts have exactly the minimal dyadic factors. At odd primes every derivative numerator is a unit by [Round 1, §6](THEORY_REPORT.md), including the exclusion of the critical phase-6 class at 11 by the next block. This proves both directions. The finite exceptional dyadic residues are checked in [r2_adelic_galois.py](experiments/r2_adelic_galois.py).

## 2. Factorization over \(\mathbb Q\) at every inverse depth

Set \(c_0=1,\ c_{i+1}=A_i c_i^2,\ U_i=c_i B_i,\ V_i=U_i+A_{i+1}c_i\). Then
\[
 U_0=X,\quad U_{i+1}=U_i V_i,\quad U_{8N}=X\prod_{i<8N} V_i .
\]
These are monic integral polynomials and \(\deg V_i=2^i\).

**Theorem 2.** Each \(V_i\) is irreducible over \(\mathbb Q\) except when \(i\ge9,\ i\equiv1\bmod8\). In this case write \(m=i-2\). Its factorization consists of exactly the two irreducibles
\[
 c_m^2 g_-(B_m),\quad c_m^2 g_+(B_m),\qquad
 g_-(X)=X^2-5X+104,\quad g_+(X)=X^2+21X+208.
\]
In particular the numerator of \(F^N(X)\) is squarefree with exactly \(9N\) irreducible factors for \(N\ge1\). This locates the individual Galois orbits of its roots. It gives no description of the full splitting-field group.

**Proof.** To invert a layer, suppose a tail equation at its output has a root \(\alpha\) of degree equal to the tail degree \(d\). Solving \(f_j(X)=\alpha\) doubles this degree if
\[
 D=A_{j+1}^2+4A_j\alpha
\]
is a nonsquare in \(\mathbb Q(\alpha)\). The new root generates a field containing \(\alpha\) by evaluation, proving irreducibility by degree. For the innermost inversion of the target \(-A_{j+2}\) this follows from \(A_{j+1}^2<4A_j A_{j+2}\), checked for the eight phases.

For the other inversions, let \(\Phi=f_{i-1}\circ\cdots\circ f_{j+1}\) have length \(k=i-j-1\). Set \(z_{j+1}=-A_{j+1}^2/(4A_j)\), \(z_{t+1}=f_t(z_t)\), so \(z_i=\Phi(z_{j+1})\). If the monic minimal polynomial of \(\alpha\) is \(M\) of even degree \(d\), then
\[
 N_{\mathbb Q(\alpha)/\mathbb Q}D=(4A_j)^d M(z_{j+1}).
\]
Consequently any nonsquare residue of \(M(z_{j+1})\) at an odd prime away from \(S\) suffices. There are two types of test.

* For the target \(-A_{i+1}\) and \(k\ge1\), the polynomial \(M\) is \(\Phi+A_{i+1}\) made monic. Its scaling factor is \(A_{i-1}\) times a rational square, by the leading-coefficient recurrence for the last map. Test
  \[
  A_{i-1}(z_i+A_{i+1}).
  \]
* For target equation \(g_\pm=0\) at \(i\equiv7\bmod8\) and \(k\ge0\), the monic scaling factor of \(g_\pm\circ\Phi\) is a square. Test \(g_\pm(z_i)\).

Here is the entire finite certificate, with executable checks in [r2_adelic_galois.py](experiments/r2_adelic_galois.py). For \(j=0,\ldots,7\) and \(p=3,19,29,37,71,89\), iterate
\[
 (t,z)\longmapsto(t+1\bmod8,\ z(z+A_{t+1})/A_t\bmod p)
\]
from \((j+1\bmod8,z_{j+1})\). In all 48 runs the states after 29 and 77 transitions agree. Hence from transition 29 on, the whole tuple of states repeats with period dividing 48. Among \(0\le k<77\) every required test has a nonsquare witness in this list of primes, except the linear-target test \(j=7,k=1\). The successful counts are 607 linear and 77 for each quadratic. These counts and the repeating states cover **all** \(k\).

For the exception one has the exact identity
\[
 13^2\,8\left(f_0(f_7(X))+16\right)=g_-(X)g_+(X).
\]
Each quadratic has discriminant \(-391\). Apply the second type of norm test to every earlier inversion of these two factors. In all other cases the first type suffices throughout, since its exception requires the last two maps to have phases 7 and 0. This proves the factorization by induction. Different layers share no roots because a root of \(V_i\) maps to 0 at the next step and remains there, and \(V_j(0)\ne0\). The \(8N\) layers have \(N-1\) extra factors in total, giving the stated count after including \(X\).

**Toy counterpart.** For \(q(X)=X(X+1)/3\), put \(C_i=3^{2^i-1}\). Each \(C_i(q^i+1)\) is irreducible. The first discriminant is \(-11\), and the critical orbit from \(-1/12\) alternates between 17 and 20 modulo 41. Both values \(3(z+1)=13,22\bmod41\) are nonsquares. The same norm proof applies. For the larger family \(q(X)=X(X+r)/p\), \(p\ge3\), \(p\nmid r\), the critical point \(-r/2\) has a first image of valuation \(-1\), followed by strictly decreasing valuations. Thus 0 is never a critical value of any iterate and all its inverse layers are simple. Irreducibility of all layers is not claimed in this family.

## 3. A strict margin for a class of spectral height tests

The [absolute spectral height preprint, Theorem 1.1, pp. 1–2](atg-ref/spec-height.pdf#page=1) requires a nonrational mark \(x\). Its coordinate proximity is \(c_v=|\nu_v(x)|\), \(d_v=\min(c_v,\nu_v(\partial t_v))\) in the indicated integral chart, \(\nu_v(p)=\log p\). The function
\[
 b_T(c,d)=d-\frac{(\sqrt{T d_+}-\sqrt{2c-d})_+^2}{T-1}
\]
satisfies \(\sum n_v b_2<2h_2(x)-0.8588\), with the alternative \(b_3\) and \(1.3753\) for totally real \(x\). At an unramified simple zero or pole the second layer is zero. Ramification can give negative \(d_v\). A rational \(x_j\) is outside this theorem. Its coordinate proximity at \(S\) would in any event vanish for the legal word.

The [same preprint, Theorem 2.1, pp. 7–9](atg-ref/spec-height.pdf#page=7) does allow rational marks. Over a finite Galois field \(E\), with a common \(L\in\mathrm{SL}_2(\mathbb R)\), choose at each finite place \(v\) a \(\mathrm{GL}_2(\mathbb Z)\) flag basis, first row \(\alpha_v\), and a finitely supported nonnegative weight \(w_v\). Use a compactly supported nonnegative integer order profile \(a\) and projective marks \(P\) on finitely many intervals in \((0,\infty)\), with \(dR=du/u^2\). Distribute \(a\,dR\) equally to the Galois conjugates of the marks and add \(n_vw_v\) to each target line, \(n_v=[E_v:\mathbb Q_p]/[E:\mathbb Q]\). No line may carry more than half the total. The inequality is
\[
 \sum_v n_vG_v\ \le\ \sum_v n_vw_v h_L(\alpha_v)+
 \int a h_L(P)\,dR+\tfrac12(C_P(a)+D_P(a)).
 \tag{A}
\]
The gains use shared slots at \(u,pu,\ldots\) and subtract the overlap in (2.2). For one isolated slot in the chart \(P=[\alpha_v+t\beta_v]\), \(c=\nu_v(t)\ge0\), \(d=\min(c,\nu_v(\partial t))\), \(x=uw_v\), [Lemma 2.4, pp. 12–13](atg-ref/spec-height.pdf#page=12) gives the exact gains
\[
 I_1(x)=\min(x/2,c-x/2)\le c/2,\qquad
 I_2(x)=\min(x,d,2c-x)\le c .
\]

**Theorem 3.** Suppose \(b\) is legal. In (A) use the standard metric \(L=1\), finitely many arbitrary nonzero roots of arbitrary \(F^k(X)=0\) as marks \([1:\alpha]\), orders 1 or 2, and arbitrary marked subintervals within \([u_0,2u_0]\). At each \(p\in S\) take target \([1:x_{j(p)}]\), with the same choice for every \(v\mid p\). The three choices may be different. Give no other primes weight and use \([1:0]\) there. Use \([0:1]\) as second basis vector. Then the right side of (A) exceeds the left by at least
\[
 \left(\frac54\log2-\frac{\gamma+\log(2\pi)-\log(2\sqrt 2)+\tfrac12\log(3/2)}{2}\right)\!R(a)
 >0.076\,R(a)
\]
for any nonempty profile. The stated gap bound does not require stability, though invoking (A) does. This rules out contradiction via this whole family of two-layer comparisons. No restriction on the degrees or number of marks enters the gap.

**Proof, finite places.** Write \(M\) for the monic irreducible polynomial of \(\alpha\), \(d=\deg M\). Algebraic integrality and the norm identity give
\[
 \mathcal C(\alpha):=\sum_{p\in S}\sum_{v\mid p} n_v\nu_v(\alpha-x_{j(p)})
   =\frac1d\sum_{p\in S}v_p(M(x_{j(p)}))\log p,\qquad
 h_2(\alpha)\ge d^{-1}\log|M(0)|.
\]
Every term in the proximity sum is nonnegative. For \(M=V_i\), legality gives
\[
 \mathcal C(\alpha)=d^{-1}\log(c_i A_i),\qquad
 h_2(\alpha)\ge d^{-1}\log(c_i A_{i+1}).
\]
Indeed \(B_i(x_j)+A_{i+1}=A_i d_{8j+i}\) and every \(d_{8j+i}\) is a unit at the three primes. Since \(c_i\ge8^{d-1}\), \(A_i\le16\), \(A_{i+1}\ge8\),
\[
 h_2(\alpha)-\mathcal C(\alpha)/2
 \ge \tfrac12(\log 8-d^{-1}\log 2)\ge\tfrac54\log 2
 \qquad(d\ge2).
\]
At \(i=0\) the bound follows from \(\log 11-\tfrac12\log 8\). In a split layer take \(m=i-2\), \(d=2\cdot2^m\), and \(\mu=104\) or 208. The product of the two monic factors is \(V_i\), both values are integral, and \(|M(0)|=\mu c_m^2\). Hence
\[
 h_2(\alpha)-\mathcal C(\alpha)/2
 \ge \frac{\log c_m+\log\mu-\tfrac12\log(13^2\cdot8\cdot11)}{2\cdot2^m}
 >1
\]
using \(m\ge7\). In particular a selected close conjugate cannot account for the entire normalized weight over a prime.

All slots are isolated up to null endpoints since the frequency ratio is at most 2. Thus at \(S\) the gains sum to at most \(\int a\mathcal C(P)/2\,dR\). Elsewhere the weight is zero and the gains are nonpositive. Under the standard metric all the target heights are nonnegative.

**Proof, the two real quadratic forms.** Here are the signs and a bound uniform over the partitions. In reciprocal frequency \(s=1/u\), let \(J=[l,h]\) contain the support with \(h/l=T\le2\), and write \(a(s)\) for \(a(1/s)\). The measure becomes \(ds\). Set \(\Gamma=\gamma+\log(2\pi)\). In [equations (2.3)–(2.4), p. 9](atg-ref/spec-height.pdf#page=9), the smallest possible signs of both off-diagonal contributions are negative. Extend the partition over gaps with order 0. On a piece \(I=[r,t]\),
\[
 |I|H(t/r)=\int_I\left(\log s-\tfrac12\log((s-r)(t-s))\right)ds .
\]
The off-diagonal part of \(C\) is bounded below by
\(-\frac14\sum_I a_I^2\int_{I\times(J\setminus I)}ds\,ds'/|s-s'|\)
using \(2a_Ia_{I'}\le a_I^2+a_{I'}^2\) once per unordered pair. The inside integral over \(s'\) is \(\log((s-l)(h-s)/((s-r)(t-s)))\). It follows that
\[
 C+D\ \ge\ \frac12\int_J a(s)^2
 \left[\log\frac{s}{\sqrt{(s-l)(h-s)}}-\Gamma
              -\frac12\log\frac{s+h}{s+l}\right]ds .
\]
Here the last term follows by bounding \(D\) below by
\(-\tfrac14\int_J a(s)^2\log((s+h)/(s+l))ds\), this time on the entire ordered square. The first ratio is at least \(2\sqrt T/(T-1)\), by minimization at \(2lh/(l+h)\). The last ratio is at most \((1+T)/2\). Take \(T=2\), use \(a^2\le2a\), and divide the bound by 2 as in (A). Combining with the finite-place calculation gives the result.

**Corollary 3a, allowing dyadic overlaps.** Keep the data of Theorem 3 but allow \([u_0,3u_0]\). The gap in (A) is at least \(0.045 R(a)\) for every such profile.

First sharpen the finite-place bound to
\[
 h_2(\alpha)-\mathcal C(\alpha)/2\ge1.114
\]
with lower bound \(1.358\) for the only real mark \(-11\). Indeed after the linear layer every root is nonreal since the innermost quadratic inversion has negative discriminant. For nonsplit layers \(i=1,2,3\) the lower bounds from the exact constants above are \(1.306,1.114,1.179\), respectively. For \(i\ge4\) use
\[
 K=\sum_{j=0}^3 2^{-j-1}\log A_j + 2^{-4}\log8,\qquad
 2^{-i}\log c_i\ge K-2^{-i}\log8.
\]
This gives \(K/2-(\log2)/32>1.116\). For the split formula use \(2^{-m}\log c_m\ge K-2^{-m}\log8\) and \(m\ge7\), giving a lower bound \(>1.12\).

Rescale the reciprocal interval to \([1,3]\). All the quadratic-form terms, the contact terms, and \(R(a)\) scale by the same factor, so we work in those units. Let \(a_0(s)\) equal \(a(s)\) on the real mark and zero elsewhere. Then
\[
 D/2\ge -\tfrac14(\log2)\int_1^3 a_0(s)\,ds .
\]
To check this, use \(1/(s+s')=\int_0^\infty e^{-t(s+s')}\,dt\). For nonreal marks the negative signs of the reflection form occur only between disjoint pairs of distinct marks. Indeed the rule requires *every* complex conjugation to exchange the pair. If \(X_i\ge0\) is the integral of \(a(s)e^{-ts}\) on mark \(i\), the nonreal part of the sign sum is \((\sum_i X_i)^2-4\sum_{\text{pairs}}X_iX_j\ge0\). The mixed signs are positive. For the real part use \(2a_0(s)a_0(s')\le a_0(s)^2+a_0(s')^2\), \(a_0^2\le2a_0\) and \(\int_1^3 ds'/(s+s')\le\log2\). The extra margin \(1.358-1.114\) on the real mark pays for this entire loss.

By [equations (2.2) and (2.7), pp. 8 and 12](atg-ref/spec-height.pdf#page=12), after summing with the local weights, the excess of the actual gains over isolated gains is at most
\[
 \tfrac12 C^0_2(a)=\tfrac12\log2\int_1^{3/2}a(s)a(2s)\,ds .
\]
Only one dyadic pair can overlap, and there is no other overlap off null endpoints. For the difference kernel the earlier bound gives
\[
 -C/2\le\tfrac14\int_1^3 a(s)^2 U(s)\,ds,\qquad
 U(s)=\left(\Gamma-\log\frac{s}{\sqrt{(s-1)(3-s)}}\right)_+ .
\]
The unpaired middle interval costs at most \(\max U/2<0.934\) per unit of order. In a pair let \(x=a(s)\), \(y=a(2s)\). The two costs combined, per unit of order, are bounded by
\[
 \frac{x^2 U(s)+2y^2 U(2s)+2(\log2)xy}{4(x+2y)} .
\]
For \(0\le x,y\le2\) this is bounded by the maximum at the three nonzero corners. To see this, subtract a proposed constant times the denominator from the numerator and use separate convexity on the square, including the zero corner. A single nonzero corner coordinate gives at most \(0.934\). At \((2,2)\) the expression is \((U(s)+2U(2s))/6+(\log2)/3\). The function \(U\) increases to \(s=3/2\) and decreases afterwards. For \(s\le9/8\) use \(U(9/8),U(2)\) as the two upper bounds, and for \(s\ge9/8\) use \(U(3/2),U(9/4)\). Substitution gives \(<1.068\) in both cases. Thus \(1.114-1.068>0.045\) remains after all terms.

**Limits of these tests.** The estimates give no bound for widely separated frequency groups, higher orders, arbitrary metrics, or flags varying between places over a prime. Using a different \(L\) can decrease the height of a target. Theorem 3.3 of the preprint adjusts flag costs when every mark is nonrational, so one cannot apply that relaxation to rational orbit marks.

**Toy test.** On a hypothetical wandering integral \(q\)-orbit from a fixed \(b\), for the mark with polynomial \(C_i(q^i+1)\), target \([1:b]\) at 3, the exact proximity and height estimates are
\[
 \mathcal C(\alpha)=
 \left(1-2^{-i}+2^{-i}v_3(q^i(b)+1)\right)\log 3,\qquad
 h_2(\alpha)\ge (1-2^{-i})\log3 .
\]
The last valuation is \(o(2^i)\). Apply [Hsia–Silverman, Theorem 11(b), pp. 333–334](https://msp.org/pjm/2011/249-2/pjm-v249-n2-p04-p.pdf#page=14) with \(\varphi=q,\ K=\mathbb Q,\ A=-1,\ S=\{3\}\). The target has infinitely many inverse images by the toy factorization. The local chordal proximity is exactly the displayed valuation times \(\log 3\) and the canonical height is \(2^i\widehat h_q(b)\). Finiteness for every fixed positive relative threshold gives the assertion. Thus the finite-place margin per order is at least \((\log3)/2-o(1)\). Taking \(T=3/2\) in the real-form bound costs at most
\[
 \tfrac12\left(\Gamma-\log(4\sqrt{3/2})+\tfrac12\log(5/4)\right)<0.47
\]
per order, proving strict slack for all sufficiently deep toy marks with this fixed target. The same theorem of Hsia–Silverman cannot be used with the target \(\infty\) for a polynomial, since that point has just one inverse image.

## 4. Placed matrices and tensors with explicit losses

[Simultaneous adelic comparison, Definition 1.2 and Theorem 1.3, pp. 2–3](atg-ref/sim-adelic.pdf#page=2) gives a geometric functional \(\mathcal H\) and probability laws of pairs \((v,\mathcal P_1)\) over each prime. The geometric and local functionals evaluate the same nonzero placed tensor with algebraic integer entries. For every \(\lambda>0\), the local functional uses valuation \(-\lambda\log|\cdot|_v\) and \(\mathcal P_\lambda(T;x)=\lambda\mathcal P_1(T;x/\lambda)\) for placement \(x\). For every sample in the support, \(\mathcal P_\lambda\le\mathcal H\), and
\[
 \sum_p \mathbb E[\mathcal H(T)-\mathcal P_\lambda(T)]
 \le \lambda\,\operatorname{avg}_{\sigma}\log\|\sigma T\|_F .
 \tag{B}
\]
The mean width \(W\) is half the convex hull perimeter, the length for a segment. A vertex with coordinate labelled 11 is still a point in the same Euclidean plane at *every* place. The law at 11 acts on the entire array. Placements alone cannot assign separate local conditions to tensor legs.

**Proposition 4.** On the legal word, and also on a hypothetical wandering integral toy orbit after discarding an initial segment, the losses in (B) for the following natural tensors have the indicated bounds. The constants are independent of \(\lambda\). Let \(H_j=\log x_j\), \(D=256\) or 2 as appropriate. Then \(H_j=\kappa D^j+O(1)\), \(\kappa>0\). This follows by summing \(H_{j+1}=DH_j+O(1)\) with geometric weights, starting sufficiently far out on the increasing real orbit.

For any integer matrix of rank \(r\), place the two indices one unit apart. With \(d_1,\dots,d_r\) the nonzero Smith factors,
\[
 L_p=\log\frac r{\sum_{t=1}^r p^{-\lambda v_p(d_t)}}\le
 \frac{\lambda\log p}{r} \sum_{t=1}^r v_p(d_t).
 \tag{C}
\]
This is the direct-sum rule after unimodular operations and Jensen's inequality. The product of the Smith factors divides every nonzero \(r\)-rowed minor, even when the matrix is rectangular.

* **Vandermonde matrix.** For \(V=(x_i^j)_{0\le i,j<m}\), \(\log\|V\|_F\ge(m-1)H_{m-1}\). Since \(\log|\det V|\le\sum_{i<m}iH_i\), (C) gives a total loss \(O(\lambda\log\|V\|_F/m)\) over all primes. For any fixed finite set of primes the ratio is actually \(O(m^{-2})\). To see this, fix \(j\) and order the \(j\) valuations \(v_p(x_j-x_i)\), \(i<j\), nonincreasingly. For position \(k\), the \(k+1\) numbers comprising \(x_j\) and its \(k\) closest predecessors are congruent to that precision. Among them two have indices at most \(j-k+1\). Their positive difference is at most \(x_{j-k+1}\). Hence the \(k\)-th valuation times \(\log p\) is at most \(H_{j-k+1}\), and
  \[
  v_p(\det V)\log p\le\sum_{j<m}\sum_{i=1}^{j}H_i=O(H_{m-1}).
  \]
  Thus even extremely long common symbolic prefixes at one prime are covered.
* **Hankel matrix.** For \(M=(x_{i+j})_{0\le i,j<m}\), \(\log\|M\|_F\ge H_{2m-2}\). The rank is \(m-O(1)\). Indeed scale both rows and columns by \(x_{2i}^{-1/2}\) at index \(i\). The diagonal is one and the logarithm of the \((i,j)\) entry off it is
  \[
  -\frac\kappa2(D^j-D^i)^2+O(1).
  \]
  For \(i<j\) this is \(\le-c D^{2j}\) for large \(j\) with fixed \(c>0\). The tail block is strictly diagonally dominant since \(\sum_{j\ge j_0}2j\,\exp(-cD^{2j})<1\) for sufficiently large \(j_0\). Each nonzero maximal minor has log absolute value at most \(\log(m!)+\sum_{i<m}H_{i+m-1}=O(H_{2m-2})\) by the permutation expansion. Equation (C) gives total loss \(O(\lambda\log\|M\|_F/m)\).
* **Coefficient matrices.** The rows of coefficients of \(U_{8j}\), \(0\le j<m\), have a unit triangular minor at their distinct leading degrees. There is zero loss at every prime. For the rows of their derivatives the analogous determinant is \(\prod_{j<m}256^j\), so there is zero loss at 11 and 13 and at most \(4(m-1)\lambda\log2\) at 2. For the word the derivative matrix has log norm at least \(\log c_{8(m-1)}\) from the constant coefficient because \(F'(0)=1\). For the toy rows \(C_j q^j\) replace 256 by 2. The diagonal minor for their derivatives has no loss at 3.
* **Three-site diagonal.** On any triangle of width \(W>0\), put \(T=\sum_{j<m}t_j e_j\otimes e_j\otimes e_j\) with nonzero integer \(t_j\). The exact loss is
  \[
  W\log\frac{m}{\sum_{j<m}p^{-(\lambda/W)v_p(t_j)}}
  \le\frac{\lambda\log p}{m}\sum_{j<m}v_p(t_j).
  \]
  For \(t_j=x_j\) on the legal word there is zero loss at \(S\). For \(t_j=c_{8j}x_j\) all the loss there comes from the clearing factor. Both families give a total over all primes of \(O(\lambda\log\|T\|_F/m)\), independently of the shape or size of the triangle. The same asymptotic bound holds for the toy \(t_j=x_j\) and \(C_jx_j\). The scalar \(c_{8j}x_j\) alone has total loss \(\lambda\log(c_{8j}x_j)\) by the product formula, of which the fraction at \(S\) is \(\log c_{8j}/\log(c_{8j}x_j)<1\). Tensor powers multiply both sides by the same factor.

These are upper estimates on the actual losses for particular arrays. They do not preclude a different tensor with a better ratio. For general odd greedy, boundedness of denominators of coefficients at three fixed primes and a common return map are unavailable. The matrix estimates involving only \(H_j=\kappa D^j+O(1)\) generalize to growth \(H_j\asymp 2^j\) for the Vandermonde upper bounds, but the specific diagonal and coefficient cancellations require the word.

### Polynomial readings on intervals

[Theorem 13.7, equation (13.12), p. 131](atg-ref/sim-adelic.pdf#page=131) concerns independent fresh full-ring variables in a common sector \(I\), tapped at zero, in the rescaled limit system. The polynomial has a fixed finite set of possible exponents. For a floor-zero window \(W_0\) and \(\beta\) the least rescaled valuation of the nonconstant coefficients,
\[
 C_P(W_0)=\int_{I\times(0,\infty)}(W_0-\beta/r)_+\, d\omega(n)\frac{dr}{r}.
\]
The order of the two limits and the full-ring hypothesis are explained on [pp. 6–7](atg-ref/sim-adelic.pdf#page=6). At any fixed depth the monic \(U_{8k}\) and toy \(C_k q^k\) have \(\beta=0\), hence full capacity. The uncleared rational maps have nonintegral coefficients at the primes dividing their leading denominators. Conditioning one input on survival in a tree changes its distribution from a fresh variable. Consecutive orbit entries are also dependent, and growing the iterate degree inside the rescaled limit violates the fixed-exponent hypothesis. The \(r\) in this capacity formula is a radius in a limiting local measurement. No identity here converts it to the signed Fourier frequency in (20).

### The dyadic approximation hypotheses

[Arithmetic tensor geometry, Theorem 1.1 and Corollary 1.2, pp. 2–3](atg-ref/atg.pdf#page=2) starts with a product \(Y\) of shared indices, \(Y=Z+G+L\), where \(Z\) is entrywise in \(2^{-b}\mathbb Z\), \(G\) in \(2^q\mathbb Z\), \(b\ge0,\ q\ge1\). For \(\alpha=\log(1+3\|L\|_F/\|Y\|_F)\), \(\beta=b/(b+q)\), \(\alpha+\beta<1\),
\[
 (1-\alpha-\beta)(P(Y)-P(Z))
 \le (\alpha+\beta)\operatorname{diam}(S_{\rm plane})\log D_Y+
            \Delta(S_{\rm plane})\log3.
\]
Here \(P\) is the supplied supremum over complex spectral functionals and \(D_Y\) counts entries. For \(Y^{\otimes n}\) the asymptotic conclusion uses \(b_n/q_n\to0\) and vanishing relative norm error. A single congruence on \(x_j\) gives no low-value tensor approximating such a shared index.

More precisely, [§§16.1–16.2 and Definition 16.1, pp. 75–78](atg-ref/atg.pdf#page=75) use base-two logs. Their precision \(P\) is superpolynomial in the parameter \(J\), with \(\log P\le\operatorname{poly}(J)\). The target \(X\) is a product of shared labels with \(1\le\Delta\le3\), \(\log D_X\le\operatorname{poly}(J)\), value \(w\). The varying number fields have polynomial bounds on log degree and log root discriminant. Size is the largest archimedean log sup norm truncated at zero plus the weighted finite log denominator cost. A polynomial certificate bounds the spectral value at **every** complex assignment, with polynomial bounds on degrees and log coefficient norms and the specified bound on the given parameter sizes.

* [Theorem 16.4, p. 79](atg-ref/atg.pdf#page=79) needs \(1/\operatorname{poly}\le g=o(1)\), \(P\le H\le 2^{\operatorname{poly}}\), size \(\le H\), certificate bound \(w+1\) at every embedding, a special embedding within \(2^{-P^{1/5}}\) of \(X\) or the stated dyadic alternative, and **other** archimedean places of weight \(\rho>0\) approximated to \(Q\) bits by certificates of bound \(w-g\), with \(\rho Q\ge H/g^4\), \(Q\le 2^{\operatorname{poly}}\). An integer orbit over \(\mathbb Q\) provides no other archimedean places.
* [Theorem 16.7, pp. 82–83](atg-ref/atg.pdf#page=82) fixes one prime, a parameter variety and a generic local point. It requires \(P\le H\le P\operatorname{poly}\), \(Q/P\) superpolynomial, \(\log Q\le\operatorname{poly}\), hence \(Q/H\) superpolynomial. Besides the special embedding and size bound, it requires places of total weight at least \(1/\operatorname{poly}\) with \(h_v(T)\le H\), approximations there to \(Q\) bits by polynomial tensors of degree at most \(P\) and joint coefficient size at most \(Q\operatorname{poly}\), and complex approximations with bound \(w-g\) to \(QJ^C\) bits for arbitrarily large fixed \(C\), on every sheet over at least half the base measure. The fixed-point and chart conventions are on pp. 81–82. The local branch labels alone give none of these complex certificates.

For scale, \(N\) legal returns specify an input residue of \(10N+2\) bits at 2 and \(2N\log_2 p\) bits at each odd prime. These are precision levels of the input, with many choices, and are not already tensor approximations. Arrays containing \(x_N\) have size at least \(\log_2 x_N=\Theta_b(256^N)\). The precision to size ratio from that direct encoding is \(O_b(N/256^N)\), and the toy ratio is \(O_b(N/2^N)\). Even clearing a full iterate costs \(\log c_{8N}=\Theta(256^N)\). Keeping only a fixed small \(b\) removes this height comparison, but then one still needs approximating polynomial tensors and a spectral gap on their complex specializations. No such construction follows from membership of \(b\) in a residue class.

## 5. Signed short representatives and the toy map

For any one of the three finite sets \(R\) below take \(Q\) to be the modulus, \(H=|R|\), and
\[
 T_R=\sum_{x\in R}(1-H\|x/Q\|)_+ .
\]
The signed formula in [Round 1, equation (20)](THEORY_REPORT.md) applies to each. Our computations use the equivalent integer numerator \(QT_R=\sum (Q-H|y|)\) over the centered representatives \(|y|<Q/H\).

* At 13 take \(Q=13^k,\ H=2^k\) as in (20). A legal start implies \(\liminf T_R/\log k\ge 2/\log256\) by Theorem H.
* Jointly take \(R=E_N\bmod Q,\ Q=4P_*^N,\ H=512^N/4\). A legal start implies \(\liminf T_R/\log N\ge 1/\log256\), by counting \(x_j\le Q/(NH)\) using the same growth argument. Only one copy is available. Reflection \(b\mapsto-11-b\) produces an even integer from an odd one. The same bound applies to the sum over positive centered representatives alone.
* For \(q(X)=X(X+1)/3\), \(R=\{x\bmod3^k:q^i(x)\in\mathbb Z_3,\ i\le k\}\), \(H=2^k\), \(Q=3^k\). Each of \(0,-1\bmod3\) maps onto \(\mathbb Z_3\) with expansion 3 by the unit secant. More generally \(X(X+r)/p\), \(p\ge3,\ p\nmid r\), has exactly the two branches \(0,-r\bmod p\), with the same argument. In the toy example the only preperiodic integral starts with all iterates integral are \(0,-1,2,-3\). The image of any integer is nonnegative, 1 fails integrality, 0 and 2 are fixed, and integers greater than 2 increase strictly. The four initial preimages follow directly from the two fixed point equations. Remove their contributions from \(T_R\) to get \(T_R^*\). A wandering integral orbit would imply \(\liminf T_R^*/\log k\ge2/\log2\) by the growth bound and reflection \(x\mapsto-1-x\).

A fixed input in the 13-tree alone need not supply all the ordinary \(F\)-iterates used by Theorem H. The other two primes matter to that argument. The [exact sieve](experiments/r2_adelic_trees.py) runs with the option **--deep**. For one prime, choose the shallowest \(d\) with \(p^d>\lfloor(Q-1)/H\rfloor\). Each residue at that depth has at most one representative of each sign in the required interval, so direct testing of those two integers suffices. For the joint sieve use full precision at 11 and 13 and at most three periods at 2. The product modulus still exceeds twice the search radius through \(N=6\). Sort sums of two CRT terms and search the short cyclic intervals for the third term. Verify the remaining dyadic digits directly. Brute comparisons cover the small cases. The tables below report floors, with exact numerators and hits in the verification log.

| Joint depth | \(\lfloor1000T_R\rfloor\) | Positive hits | Negative hits |
|---:|---:|---:|---:|
|1|1897|1|2|
|2|92|1|0|
|3|2614|2|2|
|4|1854|2|2|
|5|590|0|1|
|6|905|1|1|

The 13-adic mass is zero at \(k=4,6,8,9,11,15,16,19,20,21\) through 23. At \(k=22,23\) the floors are 1700, 869. Among ordinary \(17\le b\le10^{10}\), the counts surviving depths 9 through 13 are \(487,72,8,1,0\). The lone depth-12 survivor \(4317704077\) is 5 modulo 11, so fails even the first 11-adic block. In the toy scan \(3\le b\le10^6\), the longest survival is 33 steps, attained only by \(326637\). The corrected toy statistic vanishes for depths 39 through 46. The uncorrected one still sees four persistent contributions.

A subsequence of bounded masses would settle the corresponding exclusion. These finite observations establish no asymptotic bound. A useful sharpening for the joint tree is to estimate the positive centered count directly. A sufficient target is a subsequence with fewer than \((1/\log256-\epsilon)\log N\) positive representatives below \(16\cdot40898^N/N\) for some fixed \(\epsilon>0\). The existence of that subsequence is unresolved.

## 6. A sharp spacing bound for the radical argument

The following abstract lemma sharpens the separation needed to recover one dominant prime per step. The output is exact for a model which only records masses and pairwise separation. Its sharpness example has real numbers as entries. It says nothing about realizability by odd greedy.

**Lemma 5.** Let \(\mathcal X_i\), \(i\in\mathbb Z\), be countable multisets of positive real numbers with sum \(2^i\) at each \(i\). Require any two distinct entries in the whole array, including distinct occurrences, to have larger-to-smaller ratio \(\ge\beta\), where
\[
 \beta>\beta_0=\frac{1+\sqrt{129}}8 .
\]
Then every \(\mathcal X_i\) consists only of \(2^i\). The result is sharp at \(\beta_0\).

**Proof.** It suffices to consider \(\beta_0<\beta<2\), by weakening the hypothesis. In any subcollection of finite total mass \(M>0\), its maximum exists and is at least \((1-1/\beta)M\) by the geometric series bound. The mass through time \(i\) is \(2^{i+1}\), so its maximum is at least \(m2^i\), \(m=2(1-1/\beta)>1/2\). Earlier times have every entry at most \(2^{i-1}\). Thus \(w_i=\max\mathcal X_i\) is strictly increasing, \(m2^i\le w_i\le2^i\), and the gaps \((w_j,w_{j+1})\) cover all entries other than the \(w_i\). Each such gap contains at most one entry since \(\beta^3m>2\). Call its index occupied if it contains one, and let \(G\) be the occupied indices. Writing \(\delta_i=1-w_i/2^i\), we have
\[
 j\in G \quad\Longrightarrow\quad
 \delta_j\ge d=1-2/\beta^2>1/(4\beta)
\]
by \(w_{j+1}\ge\beta^2 w_j\) and the threshold on \(\beta\).

Choose a sufficiently small fixed \(0<\epsilon<d-1/(4\beta)\). Let \(h_i\) count entries of \(\mathcal X_i\) other than \(w_i\) of size at least \(\tau 2^i\), where \(\tau=(1-1/\beta)\epsilon\). Those below this cutoff have sum less than \(\epsilon 2^i\). Consequently \(h_i\ge\mathbf1_G(i)\). Every counted entry belongs to a distinct occupied gap \(j<i\) with \(i-j\le C\) for a fixed \(C\), because \(\tau2^i<w_{j+1}\le2^{j+1}\). Summing over a finite interval gives
\[
 \sum_{i=u}^v\big(h_i-\mathbf1_G(i)\big)\le
 |G\cap[u-C,v-1]|-|G\cap[u,v]|\le C .
\]
Thus equality \(h_i=\mathbf1_G(i)\) holds outside a finite set of indices. If \(G\ne\varnothing\), every occupied index requires an earlier occupied index by \(h_i\ge1\). Choose an occupied \(i\) so far to the left that equality holds there and at every earlier index. The unique counted entry \(r\) at \(i\) belongs to gap \(j\in G\) and satisfies
\[
 \beta m 2^j\le\beta w_j\le r\le w_{j+1}/\beta,\qquad
 r\le (1-m)2^i,\qquad
 \delta_i<r/2^i+\epsilon .
\]
A lag \(i-j=1\) would give \(\beta m/2=\beta-1>1-m\). If \(i-j=2\), the intervening maximum satisfies
\[
 w_{i-1}/2^{i-1}\ge\beta^2 m/2=\beta(\beta-1)>2/\beta^2,
\]
where \(\beta_0^3(\beta_0-1)>2\). Hence \(i-1\notin G\), so \(h_{i-1}=0\) and \(w_{i-1}>(1-\epsilon)2^{i-1}\). But then
\[
 1\ge\frac{w_i+r}{2^i}>
 \frac{\beta(1-\epsilon)}{2}+\frac{\beta-1}{2}>1
\]
for sufficiently small \(\epsilon\), since \(\beta>3/2\). In the remaining case \(i-j\ge3\), the upper bound on \(r\) gives \(\delta_i<1/(4\beta)+\epsilon<d\). All cases contradict occupancy.

At \(\beta=\beta_0\), for \(i\equiv0\bmod3\) take entries \(t2^i,(1-t)2^i\) with \(t=1-1/(4\beta_0)=2/\beta_0^2\). At other times take only \(2^i\). The gap following \(t2^i\) contains \((1-t)2^{i+3}\), and both adjacent ratios there are exactly \(\beta_0\). Other ratios are \(2t\) or 2 and suffice.

**Passage to a sequence of prime logarithms.** Suppose \(L_i\sim\kappa2^i\) with \(\kappa>0\) and finite lists of nonnegative numbers at step \(i\) have total mass \(L_i\). Assume that for every sequence \(n\to\infty\) and every fixed \(K\), in steps \(n-K,\ldots,n+K\) one can discard \(o(2^n)\) total mass so that the remaining positive entries have pairwise ratios at least a common \(\beta>\beta_0\). Then the largest entry at \(i\) has size \((1-o(1))L_i\).

Indeed if this failed take offending central times \(n\) and use a diagonal selection with window radii tending to infinity and discarded mass \(o(2^n)\). Divide the retained entries by \(\kappa2^n\). At each relative index \(j\), sort decreasingly and pad by zeros. Pass to a diagonal subsequence along which every coordinate converges. At fixed \(j\) the mass after the first \(r\) coordinates is \(O_j(\beta^{-r})\) uniformly by geometric separation. Thus the positive limits have exactly the sum \(2^j\), and ratios between distinct occurrences are preserved. Lemma 5 contradicts the loss of a fixed fraction of the central mass.

For application with a cancellation exponent \(\alpha\), the inequality \(2/\alpha-1>\beta_0\) becomes
\[
 \alpha<\frac{16}{9+\sqrt{129}}=0.7859388972\ldots.
\]
This passage requires a radical mass asymptotic and separated simultaneous prime logs in the finite windows. It alone does not establish either hypothesis, exclude small cofactors, or rule out the loss of an old prime.

**Application conditional on [the radical estimate, main report §3](THEORY_REPORT_R2.md).** Suppose the reduced infinite path is unbounded in numerator, has eventual rises at most three, and \(g_i\le C a_i^\alpha\) at high numerator values with \(0<\alpha<16/(9+\sqrt{129})\). Then each sufficiently late \(d_i\) has a prime \(P_i\) with
\[
 \log P_i=(1-o(1))\log d_i.
\]
In fact one may take \(P_i\) the largest prime factor. The bound \(D_i=\log d_i=\Theta(2^i)\) and recurrence \(D_{i+1}=2D_i+O(i+1)\) make \(D_i/2^i\) converge to a positive \(\kappa\), since the consecutive differences are absolutely summable. The input from §3 is that the lists of \(\log p\), one occurrence for each distinct \(p\mid d_i\), have mass \(L_i=\log\operatorname{rad}d_i\sim D_i\).

Fix \(\beta_0<\beta<\min(2,2/\alpha-1)\). For any fixed \(K\), in the window centered at \(n\) discard all primes \(\le n^2\). This costs at most \((2K+1)n^2\log(n^2)=o(2^n)\). Each retained prime is larger than every numerator and cancellation through time \(n+K+1\) since \(a_i=O(i+1)\). Its arrival in \(d_i\) puts it into \(b_{i+1}\), where it persists to the common horizon \(n+K+1\). It cannot occur in two choices through the horizon since a repeated occurrence would force divisibility of the cancellation. For two retained primes \(p<q\), the [Round 1, §4](THEORY_REPORT.md) two-prime obstruction supplies a first loss at a numerator below \(pq\), costing \(g\ge p^2\). The assumption on cancellation applies there since \(a>g\). Consequently
\[
 \log q\ge (2/\alpha-1)\log p-(\log C)/\alpha\ge\beta\log p
\]
for large \(n\). The window hypothesis is satisfied, proving the claim.

One can also exclude *any* further prime \(r\) between \(P_i,P_{i+1}\) when the three are simultaneously present in some denominator at a numerator below \(P_i\). Otherwise the same comparison gives \(\log P_{i+1}\ge\beta^2\log P_i\), contradicting \(\log P_{i+1}/\log P_i\to2<\beta^2\). The simultaneous-presence condition matters for this last inference.

## 7. A forced factorization of individual greedy choices

For the additional words from [the graph audit, §3](R2_AUDIT.md), set
\[
 C=(19,20,29,20,19,34,25,34),\qquad
 D=(16,19,32,29,26,23,34,29).
\]
As for \(A\), all cancellations on these words are 1. For a word \(W\) write \(F_W\) for the period return with the displayed phase 0, and define \(c_i,U_i,V_i\) as in §2 with \(W\) in place of \(A\).

**Theorem 6.** For positive \(N\) the numerator of \(F_C^N\) has \(8N+1\) distinct irreducible factors, and that of \(F_D^N\) has \(9N\). On either \(A\) or \(D\), every sufficiently late choice \(d_i\) at phase 1 on a legal infinite path has a factorization \(d_i=uv\) with \(1<u<v,\ \gcd(u,v)=1\), both factors of order \(\sqrt{d_i}\). More precisely
\[
 \operatorname{dist}(v/u,\mathcal R_W)=O(d_i^{-1/4}),\qquad
 \mathcal R_A=\{22,11/2\},\qquad \mathcal R_D=\{76,19/4\}.
\]
The assertion about choices uses only one local polynomial identity and three short modular checks. It does not depend on any spectral height or radical inequality.

**The identity.** In this section write \(a=W_0,\ b=W_7,\ c=W_1\) and denote the ordinary phase-7 input by \(z\) to avoid confusion with \(b\). For both \(A,D\), one has \(c=3a-b,\ W_2=2a\). Put
\[
 g_-(X)=X^2+(a-b)X+ab,\qquad
 g_+(X)=X^2+(a+b)X+2ab.
\]
Multiplying gives
\[
 g_-(X)g_+(X)
  =X(X+a)(X(X+a)+bc)+2a^2b^2
  =b^2 a\left(f_0(f_7(X))+2a\right).
 \tag{D}
\]
The discriminants agree and are \(-391\) for \(A\), \(-1687\) for \(D\).

**Inverse factors.** The proof and notation of Theorem 2 apply verbatim to the norm tests. Here is the full additional certificate. The critical states are the pairs of phase and residue after the displayed numbers of transitions from the initial critical image. Both entries in a pair agree at the two offsets for every prime and every \(j\). Thus it suffices to check the indicated initial range \(0\le k<\) second offset. The last inversion has negative discriminant in all phases of both words.

| Word | Witness primes | Equal offsets | Successful linear tests | Tests per quadratic |
|---|---|---:|---:|---:|
| \(C\) | \(13,163,89,61,167,181,7\) | 74, 90 | 712 | no split |
| \(D\) | \(53,67,151,173,71,61,31,11\) | 61, 69 | 543 | 69 |

The [additional script](experiments/r2_adelic_split.py) verifies those assertions. At \(C\) all linear-target tests succeed. At \(D\) the only omitted linear test is \(j=7,\ k=1\), handled by (D). Thus every \(V_i\) is irreducible at \(C\). At \(D\) the exceptional layers and their degrees are exactly those of Theorem 2, with factors from (D). The disjointness argument at the end of that proof is unchanged.

**Ordinary factors.** The chosen \(d_i\) two steps after \(z\) satisfies \(g_-(z)g_+(z)=b^2ac\,d_i\). The primes dividing the word cannot divide any choice on the legal infinite tail since they would then persist into a denominator at a phase having that prime in its numerator. Here \(a=2^e\) with \(e=3\) or 4, and \(b,c\) are distinct odd primes. The complete allocation of the factors of \(b^2ac\) to the two integers is forced up to order.

* Both are divisible by \(b\) since \(z\equiv-a\bmod b\). Each has exactly one such factor by the product identity.
* Both are even, and their difference \(b(2z+a)\) has 2-valuation one. Therefore their two valuations are \(1,e-1\) in some order.
* One has a single factor of \(c\), the other none.

Strip those factors. The remaining positive integers multiply to \(d_i\). A common prime \(p\) would be prime to \(2bc\) and divide \(2z+a\). Substituting \(z=-a/2\) gives \(4g_-(z)=a(6b-a)\bmod p\). This leaves only \(p\in\{5,7\}\) at \(A\) and \(p=79\) at \(D\). All are prime to the corresponding word. The script evaluates one whole period starting at phase 7 on **all** residues at each such prime. The image never contains \(-a/2\), excluding a common prime once a period has elapsed.

Finally \(g_+(z)/g_-(z)=1+O(1/z)\) and \(d_i\asymp z^4\). The ratio of the larger to the smaller stripped factor is therefore within \(O(1/z)\) of \(c\,2^{e-2}\) or \(c/2^{e-2}\), since \(c>2^{e-2}\). Both stripped factors tend to infinity as the ordinary phase-7 inputs increase. This proves the claim. The forced composites limit possible prime patterns on these tails. Their presence is consistent with the radical estimate, since two coprime large factors can both be squarefree.
