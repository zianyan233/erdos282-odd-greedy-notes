# OPEN_PARTIAL

I did not prove or disprove `Erdos282.erdos_282`. The [Lean file](proofs/Erdos282.erdos_282.lean) contains partial results about the exact upstream function. It does not declare `OMA.solution` or `OMA.disproof`, and is not a completed Left to Solve submission.

## Round 2 · The main target is still open here

I found neither a proof of termination nor a single nonterminating rational input. The strongest obstruction I found concerns constructing a counterexample from a simpler dynamical system. It covers bounded and unbounded numerators. It allows different algebraic relations at different steps, without assuming any repeating pattern.

**No fixed rational map can give the following kind of formula for the odd choices.** Let \(n_i\) be the odd denominators chosen in the run, and let \(w_{i+1}=R(w_i)\) be an infinite orbit of distinct rational numbers under any fixed \(R\in\mathbb Q(X)\). There cannot be nonzero \(H_i\in\mathbb Z[X,Y]\) of uniformly bounded degree with
\[
 H_i(w_i,n_i)=0,\qquad \log\max|\operatorname{coeff} H_i|=o(2^i)
\]
for all sufficiently large \(i\), **provided the relations genuinely involve the orbit**. More precisely, require an irreducible factor vanishing at the pair that depends on both variables. This qualification excludes writing down the value of a slowly growing \(w_i\) alone. For maps of degree at least two it is automatic by the height estimates below. For example, this excludes encoding all the choices by bounded-degree rational expressions in the iterates of squaring, even if the coefficients vary with the step within the stated height bound.

This is an obstruction to formulas for a counterexample. I have no argument that an arbitrary infinite run must admit such a formula. A separate agent reviewed the two mathematical arguments below. Neither has been formalized in Lean. The existing Lean work and its log are unchanged. I make no priority claim.

### Equations common to both arguments

Discard a finite prefix so that previously used choices no longer affect the minimum, as in the Lean file. Write \(a_i/b_i\) in lowest terms for the positive remainder **before** choice \(n_i\), with \(b_i\) odd. Put \(y_i=b_i/a_i\), \(s_i=n_i-y_i\). In an infinite run \(0<s_i<2\). With \(g_i\) the positive cancellation factor we have
\[
 a_i n_i-b_i=g_i a_{i+1},\qquad b_i n_i=g_i b_{i+1},
 \qquad s_i=\frac{g_i a_{i+1}}{a_i}.
\]
The last fraction is reduced since \(\gcd(a_i,b_i)=1\). In particular \(a_i>1\), since \(a_i=1\) would allow the exact odd unit fraction. We have \(a_{i+1}<2a_i\), so the logarithmic heights of \(s_i\) are \(O(i+1)\). The product of the first \(k\) gaps is \(a_k\prod_{j<k}g_j/a_0\ge 1/a_0\). Direct subtraction gives
\[
 y_{i+1}=y_i+y_i^2/s_i,\qquad
 n_{i+1}=n_i^2/s_i-n_i+s_{i+1}.
\]
In particular \(\log n_i=\Theta(2^i)\). Indeed \(y_i>2\) eventually, \(y_{i+1}/2\ge(y_i/2)^2\), and \(\log y_{i+1}\le 2\log y_i+O(i+1)\). Center the quadratic by putting
\[
 z_i=2n_i/s_i-1,\quad A_i=s_i/(2s_{i+1}),\quad D_i=1-A_i,\qquad
 z_{i+1}=F_i(z_i)=A_i z_i^2+D_i.
\]
We may replace \(n_i\) by \(z_i\) in the asserted relation by an affine substitution and clearing denominators. The cost in logarithmic height is \(O(i+1)\). Crucially, \(D_i\le 0\) cannot hold eventually. It would imply \(s_{i+1}\le s_i/2\), violating the product bound.

### Why the fixed rational map is impossible

**1. The relations give maps of curves.** Use the logarithm of the maximum of absolute numerator and denominator for rational height \(h\). Take primitive irreducible factors through the pairs, still denoted \(H_i\). They retain the size bound. For instance substitute \(X=T,Y=T^{m+1}\) for degree bound \(m\). This separates all monomials of every factor. The univariate root bound and the bound on the leading coefficient of an integral factor give the claim in bounded degree.

Specializing \(H_i\) in either variable and using the rational root theorem gives
\(h(z_i)\le m h(w_i)+o(2^i)\) and \(h(w_i)\le m h(z_i)+o(2^i)\).
Neither specialization is identically zero by irreducibility and dependence on both variables. Thus \(h(w_i)=\Theta(2^i)\). A fixed degree \(d\) rational map satisfies \(h(R(w))=d h(w)+O_R(1)\). To see this, use coprime homogeneous defining forms. The maximum of their absolute values on the boundary of the real sup-norm unit ball is bounded above and away from zero, and the gcd on coprime integer inputs divides a fixed nonzero integer by the homogeneous resultant identities. For \(d\le1\) heights grow at most linearly, and for \(d>1\) an orbit of distinct rationals has height \(\Theta(d^i)\) by iterating the estimate from a sufficiently large value. So \(d=2\).

The curve \(H_i=0\) maps into \(H_{i+1}=0\) by \((R,F_i)\). Otherwise the resultant in \(Y\) of \(H_i\) and the cleared pullback of \(H_{i+1}\) is nonzero, of bounded degree and log coefficient size \(o(2^i)\), with rational root \(w_i\). This contradicts the rational root theorem. The same test with \(\partial_Y H_i\) shows the rational point is smooth for all large \(i\). Each curve is then geometrically irreducible, since conjugate components of a split irreducible curve would all contain that rational point.

On the smooth projective models over \(\mathbb C\), let \(p_i,q_i\) be the two coordinate functions and \(\phi_i:C_i\to C_{i+1}\) the induced maps. Thus
\[
 p_{i+1}\phi_i=R p_i,\qquad q_{i+1}\phi_i=F_i q_i
\]
where juxtaposition here means composition. Projection degrees are bounded. If \(d_i=\deg q_i\), then the map from \(i\) to \(j\) has degree \(2^{j-i}d_i/d_j\). This tends to infinity with \(j\) for fixed \(i\).

**2. The target has a single pole.** By [Riemann–Hurwitz](https://stacks.math.columbia.edu/tag/0C1B) on these long compositions, the genera are eventually at most one. After any genus zero term all later genera are zero. A genus one tail would have unramified maps and the full inverse image of the nonempty pole set of \(q_j\) would have unbounded size in \(C_i\), although it equals the pole set of \(q_i\). Hence eventually \(C_i=\mathbb P^1\). For any nonempty uniformly bounded sets \(S_i=\phi_i^{-1}S_{i+1}\), their sizes are nonincreasing and eventually at most two. Indeed a degree \(m'\) composition has total ramification \(2m'-2\), so \(|S_i|\ge m'|S_j|-2m'+2\).

Here is the reason two points are impossible whenever \(S_i\) contains the poles of \(q_i\). Orient them as zero and infinity, choosing the orientation successively so that \(\phi_i(X)=k_i X^{\deg\phi_i}\), and \(q_i\) has a pole at infinity. Then \(q_i\) is a Laurent polynomial. More generally the following argument applies to any Laurent polynomials \(Q_i\) with a pole at infinity satisfying
\(Q_{i+1}(k_i X^{m_i})=F_i(Q_i(X))\) with products of successive \(m_i\) tending to infinity.

If the top exponent is \(r>0\), all exponents of \(Q_i\) are congruent to \(r\bmod 2r\). Otherwise take the smallest positive deficit \(b\) from \(r\) violating this congruence. In the composition of \(j-i\) target steps of degree \(N=2^{j-i}\), the coefficient at exponent \(rN-b\) is nonzero. Only the leading power can contribute, using one term of deficit \(b\) and all other terms leading. Smaller deficits are multiples of \(2r\), and the outer polynomial is even. But the same expression is \(Q_j(kX^{m_i\cdots m_{j-1}})\). Its leading exponent and that exponent cannot both be divisible by a product exceeding \(b\). Applying the argument at zero too if it is a pole yields equal pole orders, since their sum is divisible by twice each order. Thus \(Q_i=C X^r+E X^{-r}\), allowing \(E=0\). Comparing constants gives \(2A_iCE+D_i=0\). At the next step the product of the two coefficients is \(A_i^2 C^2 E^2\). Hence \(D_{i+1}=-A_{i+1}D_i^2/2\le0\), impossible on a tail.

**3. Both projections become polynomials.** Apply the preceding argument first to the poles of \(q_i\), leaving a unique pole \(\xi_i\). Its image \(\beta_i=p_i(\xi_i)\) satisfies \(\beta_{i+1}=R(\beta_i)\). If \(e_i\) is the local degree of \(p_i\) there, total ramification of \(\phi_i\) at \(\xi_i\) gives
\[
 \frac{e_{i+1}}{d_{i+1}}=\frac{e_R(\beta_i)}2\frac{e_i}{d_i}.
\]
These positive ratios are bounded away from zero. Thus eventually \(\beta_i\) is always critical for \(R\). A quadratic map has two critical points, so the tail is fixed or cycles between both. The cycle is impossible. Adjoining the inverse images under \(p_i\) of both cycle points to the pole sets gives full inverse-image sets with at least two points, already excluded. In the fixed case the point is rational because the unique pole is Galois invariant. Send it to infinity by a fixed rational change of coordinates and center and scale the resulting polynomial to \(W\mapsto W^2+c\) over \(\mathbb Q\). Adjoining the poles of the transformed \(p_i\) gives the same unique pole as for \(q_i\). Use this pole as infinity.

The map \(\phi_i\) is now a polynomial because the full inverse image of infinity is infinity. It has degree at most two. Indeed a generic fiber on the plane curve consists of sign changes of a pair of coordinates which preserve the curve. A sign change not preserving it intersects it in only finitely many points. Thus the degree is the size of a subgroup of the sign group acting faithfully on the normalization and fixing infinity. Distinct nonidentity commuting affine involutions are impossible, since each is \(X\mapsto b-X\). Now \(\deg\phi_i=2d_i/d_{i+1}\) forces \(d_i\) nondecreasing and eventually constant, so \(\deg\phi_i=2\) eventually. Center the critical points of these transitions and successively scale to \(\phi_i(X)=X^2+c_i\).

**4. Odd projection degrees must be one.** Both projection degrees are now constant. Each polynomial projection \(P_i\) satisfies an equation
\[
 P_{i+1}(X^2+c_i)=a P_i(X)^2+b,\qquad a\ne0,
\]
where \(a,b\) can vary. Hence \(P_i\) is even or odd. At least one projection is odd, since two even functions cannot generate \(\mathbb C(X)\). For odd degree \(m\ge3\), write \(P_i=\lambda_i(X^m+\rho_i X^{m-2}+\cdots)\). Comparing coefficients gives \(\rho_i=m c_i/2\). Oddness also gives
\(P_{i+1}(T)-b=K(T-c_i)L(T)^2\) with \(K\ne0\).
If \(b=0\), the unique odd-multiplicity root must be zero by reflection, so \(c_i=0\). Conversely \(c_i=0\) implies \(b=0\). For \(c_i\ne0\), reflecting gives the corresponding factorization for \(P_{i+1}+b\). These fibers are disjoint. Each square factor contributes its square root to the derivative, so \(L(T)L(-T)\) divides \(P'_{i+1}\) and has the same degree. Leading coefficients now give
\[
 P_{i+1}^2-b^2=(T^2-c_i^2)(P'_{i+1}/m)^2 .
\]
The coefficient of \(T^{2m-2}\) gives \(\rho_{i+1}=-m c_i^2/4\), hence \(c_{i+1}=-c_i^2/2\). Once nonzero, this propagates forever. Then \(X=-(c_{i-1}/2)(U+U^{-1})\) carries squaring of \(U\) to the transitions \(X^2+c_i\), contradicting the Laurent argument applied to the target projection after this substitution. If all \(c_i=0\), the target projection already satisfies the excluded Laurent equation.

A linear projection makes the curve a polynomial graph \(V_i=P_i(U_i)\). For transitions \(f_i,g_i\) of \(U_i,V_i\), an even degree forces \(P_i=Q_i\circ f_i\) by parity. Cancelling \(f_i\) gives \(Q_{i+1}\circ f_{i+1}=g_i\circ Q_i\). This advances the input by one step and halves the degree. Repeating leaves an odd degree, which must be one by the same argument on the graph, centering and scaling its quadratic input transitions as before. The odd-greedy coordinate in that argument may be shifted a fixed number of steps, which preserves the product obstruction.

**5. The last linear relation contradicts oddness.** Up to fixed shifts \(r,s\), the transformed source and target obey \(W_{i+r}=L_i z_{i+s}\). The constant term vanishes by parity. Here \(L_i\in\mathbb Q\) and \(h(L_i)=o(2^i)\). Indeed on the original curve the two fixed-length compositions defining these functions have bounded degrees and log heights \(O(i+1)\). Clear denominators in their difference with multiplier \(L_i\), and equate it to \(H_i\) times a polynomial of bounded degree. The multiplier is unique because the target is nonconstant. Solving this fixed-size rational linear system by minors proves the height claim independently of the coordinates on the normalization.

The identities give \(L_{i+1}A_{i+s}=L_i^2\) and \(L_{i+1}D_{i+s}=c\), hence \(L_{i+1}=L_i^2+c\). The height estimate from step 1 forces a finite orbit. It is eventually positive and squaring plus \(c\) is strictly increasing there, so it is eventually constant. Then \(A_{i+s}=L_i\) is constant. Bounded gaps and their product lower bound force \(A_{i+s}=1/2\). Thus \(s_i=u/v\) is eventually constant in lowest terms. Integrality of \(n_i^2/s_i+s_i=n_i+n_{i+1}\) implies \(v\mid u^2\), hence \(v=1\), contradicting \(a_i>1\).

### A separate test for formulas using several previous choices

Fix a lag \(\ell\ge1\) and a degree bound. Suppose a monic polynomial in \(n_t\) vanishes, with lower coefficients rational polynomials in \(n_{t-\ell},\ldots,n_{t-1}\), all degrees bounded and log heights \(o(2^t)\). For every sufficiently late such identity the common denominator of those coefficients **must be divisible by \(a_t\)**. This excludes even time-dependent monic integer polynomial rules of this size.

Indeed put \(N_{t-\ell}=X\) and \(N_{j+1}=N_j^2/s_j-N_j+s_{j+1}\). After substitution the equation is a polynomial identity in \(X\), since its degree is bounded, its log height after clearing denominators is \(o(2^t)\), and \(n_{t-\ell}\) is too large to be a root of a nonzero such polynomial. For each \(p\mid a_t\) specialize \(N_{t-1}=0\) in an algebraic closure of \(\mathbb Q_p\), so \(N_t=s_t\) has valuation \(-v_p(a_t)\). All earlier \(N_j\) can be chosen integral there. Given integral \(N_{j+1}\), solve
\[
 N_j^2-s_jN_j+s_j(s_{j+1}-N_{j+1})=0.
\]
If \(s_j\) is integral, so is \(s_js_{j+1}=g_jg_{j+1}a_{j+2}/a_j\). Otherwise \(s_{j+1}\) is integral, and the valuation of the root product is at least that of their sum, so at least one root is integral. If the coefficient denominator had valuation less than \(v_p(a_t)\), the leading monic term would have uniquely smallest valuation, an impossibility.

This argument needs a fixed window. Allowing arbitrarily many earlier variables loses the height comparison. The actual quadratic recurrence already includes the constant \(s_t\) with denominator \(a_t\), so the test is consistent with every legal step.

### What is still missing

The local searches did not find an invariant family of congruences giving a counterexample. Excluding a family of residue classes does not exclude a single integer in an infinite nested sequence of classes. Conversely, arbitrarily long prefixes give no guarantee of an ordinary integer in that intersection. Neither the bounded-numerator case for unrestricted bounds nor the case of unbounded jumps has been settled here.

---

## Earlier Lean results

### Exact cutoff for a termination test

Write \(r_i\) for the remainder after \(i+1\) odd greedy subtractions and \(u_i\) for the absolute value of its reduced numerator. The function removes the chosen denominator at each step.

**The largest integer bound for the following test is 15.** Fix a block length independently of the starting fraction. For every starting fraction in the problem and every block beginning at index \(k\ge6\), require that if all the numerators in the block are at most the bound, then the very next remainder is zero.

* [`window_deadline`](proofs/Erdos282.erdos_282.lean#L968) proves that length 18 works at bound 15. If \(u_k,\ldots,u_{k+17}\le15\), then \(r_t=0\) for all \(t\ge k+18\). In particular a counterexample would visit 16 or higher in every such block. This does not assert that 18 is the shortest length.
* [`arbitrarily_long_at_sixteen`](proofs/Erdos282.erdos_282.lean#L1191) gives a proper fraction with odd denominator for each finite length \(L\). The first \(L\) remainders have numerators between 8 and 16. The phases starting with the input numerator are \(8,11,16,13,16,11,8,13\), repeated. The input can vary with the length. This differs from the earlier 43 and 26 construction and uses its secant argument for finite lifting.
* [`window_cutoff`](proofs/Erdos282.erdos_282.lean#L1204) combines the two directions into an equivalence for every natural bound. A fixed input that realizes the eight phases forever has not been found.

The upper bound propagates possible denominator residues modulo 16, 9, 25, 7, 11 and 13. Every actual transition in a run with reduced numerators from 2 through 15 survives the filter once all eligible choices are available. Lean checks the resulting finite exclusions with `decide +kernel` and proves that the transition equations apply to the upstream recursion, including the initial choices where exclusions can matter.

### Growth restrictions

The following statements use the same \(u_i\) and allow a finite initial segment before their hypotheses hold.

* [`bounded_of_unit_rises`](proofs/Erdos282.erdos_282.lean#L872) proves that \(u_{i+1}\le u_i+1\) forces bounded numerators. There is no restriction on downward jumps. The proof traps the numerator below a multiple of a prime once a sufficiently large prime power divides the denominator.
* [`bounded_of_limits`](proofs/Erdos282.erdos_282.lean#L667) proves boundedness under \(u_{i+1}\le u_i+K\) and \(u_i\le R u_{i+1}\) for fixed natural numbers \(K,R\). If the exponent of a prime in the denominator exceeds its maximum exponent in any later cancellation factor, that denominator exponent stays constant. The Chinese remainder theorem then gives consecutive forbidden numerators. Bounded absolute differences also imply boundedness.
* [`terminates_of_monotone_tail`](proofs/Erdos282.erdos_282.lean#L902) proves termination when the numerators are eventually nondecreasing with bounded increments.

Boundedness alone does not establish termination. The proofs still allow a bounded infinite run visiting 16 or higher frequently, or an unbounded one with jumps outside the proved restrictions. No priority claim is made.

### Verification

The checkout is pinned at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The file checks the target type with `#check type_of% @Erdos282.erdos_282`. No proof invokes the upstream open theorem. The requested locked Lean command exited with status 0. All nine results listed in the [verification log](verify.log) depend only on `propext`, `Classical.choice` and `Quot.sound`. The proof file contains no `sorry`, axiom declarations or `native_decide`. A separate arithmetic check reproduced the residue exclusions and the coefficients of all eight lifting rows.

```bash
cd $FORMAL_CONJECTURES_DIR
flock /tmp/math-sprint-lean-build.lock lake env lean ./proofs/Erdos282.erdos_282.lean
```
