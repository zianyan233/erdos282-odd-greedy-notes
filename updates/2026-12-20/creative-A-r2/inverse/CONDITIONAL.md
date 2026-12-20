# A stronger obstruction conditional on truncated Vojta

This is a conditional paper argument. The extra hypothesis is the truncated Vojta inequality for rational points on smooth projective pairs over each fixed number field, as stated in [Theorem A, p. 2 of the December 11 preprint](https://raw.githubusercontent.com/openai/math/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf#page=2). I checked the statement and have not verified the preprint's proof. The [spacing theorem](REPORT.md) is independent of this assumption.

## Even isolated sparse labels disappear

For a fixed number field \(K\) use the cost
\[
 \rho(x)=\frac1{[K:\mathbb Q]}\sum_{\mathfrak p:\,v_{\mathfrak p}(x)\ne0}\log N\mathfrak p,
 \qquad x\in K^* .
\]
Only finite primes occur, each once. In particular \(\rho(x^m)=\rho(x)\) for nonzero integers \(m\), \(\rho(xy)\le\rho(x)+\rho(y)\), and \(\rho(x)\le 2h(x)\) for absolute logarithmic height \(h\).

**Conditional theorem.** For every fixed \(K\) and total term bound \(\ell\), on any infinite odd-greedy trajectory as in the spacing theorem, there is a constant \(\delta>0\) such that, at every sufficiently late index \(t\), every quotient of sums of nonzero elements of \(K\) with at most \(\ell\) terms altogether representing \(b_t\) or \(d_t\) has some summand of cost at least \(\delta 2^t\).

This excludes even isolated labels of bounded digit weight in an integer base. It allows freely moving primes and arbitrary powers in the putative formula. More generally, it rules out bounded arithmetic formulas assembled from arbitrarily powered bases of logarithmic height \(o(2^t)\) by a bounded number of additions, multiplications, subtractions and divisions. Expand the formulas to quotients of sums first. The base of each free exponent must itself have small height.

The proof has two ingredients. They are stated for sequences with scale \(T\to\infty\), always over the same \(K\). A quotient of sums of bounded total length whose terms all have \(\rho=o(T)\) will be called a representation of small cost. Here the bound may depend on the sequence. Any fixed number of field operations preserves existence of such a representation when the result is nonzero. In a sum representing zero, zero coefficients can simply be omitted.

### The external hypothesis and conventions

The assumed inequality on a smooth projective integral variety \(Y/K\), reduced normal crossings boundary \(D\), and ample \(A\) gives
\[
  h_{K_Y+D}(P)\le N^{(1)}(D,P)+\epsilon h_A(P)+O_\epsilon(1)
\]
for \(K\)-points outside a proper closed subset. The discriminant term is fixed. In \(N^{(1)}\) one counts each finite prime of reduction into \(D\) once with the weights of \(\rho\), outside a fixed finite set. We use the inequality only along sequences eventually outside every proper closed subset. Such a subsequence on some irreducible closed subvariety can always be chosen by minimizing the dimension of a closed set supporting infinitely many terms, then selecting an irreducible component. Standard logarithmic heights are used up to bounded errors.

We use characteristic-zero projective resolution of singularities and [embedded resolution of a boundary](https://www.maia.ub.edu/~sombra/publications/PSH_envelope/envelope.pdf#page=16). For maps to products of projective lines one can first close the graph and then resolve. At good primes, a point on a model whose image under such a map lands on a coordinate zero or pole must have the corresponding coordinate of nonzero valuation. Conversely any contact with the support of the inverse image of the coordinate boundary maps into that boundary. Thus the truncated count on this support is at most the sum of the coordinate costs, up to a bounded error. This assertion follows by spreading out the morphism and the containment of closed subsets away from finitely many primes.

We will also use two elementary height comparisons. A fixed rational map between projective varieties has output height at most a fixed multiple of input height plus a constant on a dense open set, by writing it in homogeneous coordinates. If the poles of finitely many rational functions are all bounded by the same effective divisor \(E\), their joint projective height with a coordinate 1 is at most \(h_E+O(1)\) off the base locus. Indeed multiplying the functions and 1 by the canonical section gives sections of \(\mathcal O(E)\), whose local evaluations are bounded in the associated norms, by 1 at almost all places. The same comparison applies to ratios of sections of any line bundle.

## 1. Additive relations of small cost

Suppose a fixed number of nonzero coordinates satisfy a nondegenerate relation \(x_0+\cdots+x_l=0\), meaning no proper nonempty subsum vanishes. If \(\rho(x_j)=o(T)\) for all \(j\), then
\[
                       h(x_j/x_m)=o(T)\quad\text{for all }j,m.       \tag{A}
\]
The variant with \(O(T)\) throughout follows by rescaling to the maximum ratio height along any subsequence on which that maximum divided by \(T\) tends to infinity.

For the proof divide by \(x_0\), and write \(z_j=x_j/x_0\). On a countersequence \(H=\max h(z_j)\gg T\). Pass to a subsequence generic in an irreducible subvariety \(X\subset\mathbb G_m^l\). It has positive dimension \(m\) and lies in \(1+\sum z_j=0\). No positive-dimensional subtorus stabilizes \(X\). Otherwise restriction of this equation to the translate of that subtorus through a sequence point would give vanishing subsums grouped by equal characters. The distinct characters are linearly independent. Nondegeneracy and the presence of 1 would make all coordinate characters trivial on the subtorus.

The **logarithmic Gauss map**, sending a smooth point to its tangent space translated to the identity of the torus, is generically finite on \(X\). Here is an argument over \(\mathbb C\). The generic sequence of \(K\)-points rules out several geometric components, since a rational point on one conjugate component lies on all conjugates. If the Gauss map has positive-dimensional general fibers, the fixed translated tangent space \(L\) along such a fiber contains the Lie algebra of a positive-dimensional subtorus. To see this, take an irreducible curve in the smooth part of a fiber. The closure of its pairwise quotients contains 1, is irreducible and stable under inversion. Its successive product closures increase and eventually stabilize by dimension, giving an algebraic subgroup. Translated differentials of these product and quotient maps are sums and differences of translated tangent vectors. By generic smoothness in characteristic zero the Lie algebra of the resulting subgroup lies in \(L\). In particular \(L\) contains a nonzero integral vector. There are only countably many such vectors, and the condition that a plane contains each specified vector is closed. An irreducible complex variety cannot be a countable union of proper closed subsets, so one vector \(a\ne0\) is tangent after translation on a dense open subset of \(X\). The derivation \(\sum a_jz_j\partial_{z_j}\) then preserves its Laurent ideal. Polynomial interpolation in the derivation separates the finitely many weights of each Laurent polynomial in the ideal. Consequently its weight components are also in the ideal, making \(X\) invariant under \(t\mapsto(t^{a_j})\), a contradiction.

Take a smooth projective model \(Y\) of \(X\) mapping to \((\mathbb P^1)^l\), with reduced inverse coordinate boundary \(D\) of normal crossings. The lifted sequence is generic and has ample height \(O(H)\), by the rational inverse on a dense open. The forms
\[
        \bigwedge_{j\in J} dz_j/z_j,\qquad |J|=m,
\]
are sections of \(K_Y+D\) and give the Gauss map in Plücker coordinates. Vojta makes the height of that image at most \(o(H)\), since \(N^{(1)}(D)\le\sum \rho(z_j)+O(1)=o(H)\) and \(\epsilon\) is arbitrary. Generic finiteness gives \(H\ll 1+h(\text{Gauss image})\) on a dense open. Indeed each coordinate is algebraic over the image's function field, so specialization of a fixed polynomial equation and the elementary root height bound give this inequality. This contradicts \(H\to\infty\), proving (A).

As a result the proof of the spacing theorem works with \(\rho=o(T)\) on the summands. Replace (2) in [the lifting argument](REPORT.md#turning-endpoint-values-into-an-identity) by (A). Nothing else changes.

## 2. Taking a square root inside the fixed field

**Lemma.** Suppose \(y_i\in K^*\), \(h(y_i)=O(T)\), and \(y_i^2\) has a representation of small cost. On an infinite subsequence \(y_i\) itself has a representation of small cost.

**Preparing independent coordinates.** Cross-multiply \(y_i^2\) into the denominator of its representation. Split the resulting equation into nondegenerate groups, passing to a subsequence to fix the groups. At least one group meets both sides, since the original numerator is nonzero. Such a group gives another representation with nonzero denominator. By the \(O(T)\) version of (A), all ratios between its terms have height \(O(T)\), because \(\rho(y_i^2)=O(T)\). Removing the factors \(y_i^2\) preserves this bound. Divide the two sums by one of their summands, obtaining a list \(x_i\in(K^*)^n\) with individual heights \(O(T)\) and costs \(o(T)\).

Pass to a diagonal subsequence along which \(h(x_i^v)/T\) converges for every \(v\in\mathbb Z^n\), using monomial notation. Those with limit zero form a saturated subgroup. Lift a basis of the free quotient to integer vectors, and let \(u_i\in(K^*)^r\) be the corresponding monomials. Then
\[
  \rho(u_{i,j})=o(T),\quad h(u_{i,j})=O(T),\qquad
                 h(u_i^v)\gg_v T\quad(0\ne v\in\mathbb Z^r).
\]
Each \(x_{i,j}\) is a fixed Laurent monomial in \(u_i\) times a coefficient of height \(o(T)\). If \(r=0\) the result follows from \(h(y_i)=h(y_i^2)/2=o(T)\).

Put the small coefficients on a smooth projective model \(W\) of their irreducible closure, taking a generic subsequence as above. The corresponding \(c_i\in W(K)\) have height \(o(T)\). We obtain
\[
                      y_i^2=R(c_i,u_i),\qquad R\in K(W)(U_1,\ldots,U_r)^*.
\]
The pairs \((c_i,u_i)\) are generic on \(X=W\times(\mathbb P^1)^r\). Otherwise a fixed Laurent equation with distinct powers and nonzero coefficients in \(K(W)\) holds infinitely often. These coefficients evaluate to nonzero elements of height \(o(T)\) eventually. A minimal vanishing subsum and (A) would give \(h(u_i^v)=o(T)\) for some fixed nonzero \(v\), a contradiction.

**The branch divisor argument.** We claim
\[
       R(c,U)=L(c)U^a H(c,U)^2,\qquad L\in K(W)^*,\quad
       a\in\mathbb Z^r,\quad H\in K(W)(U)^*.                    \tag{B}
\]
Otherwise an irreducible nonunit Laurent polynomial \(F\) over \(K(W)\) has odd order in \(R\), by unique factorization. Its support contains at least two distinct monomials. Take a smooth projective model \(p:Y\to X\) of the double cover adjoining \(\sqrt R\), with \(D\) the reduced inverse image of the torus boundary of normal crossings. This is a generically finite morphism of degree two since the odd order precludes a rational square. The values \(y_i\in K\) give generic lifts \(P_i\in Y(K)\) after discarding finitely many terms. Indeed on a dense open the graph and the model agree, and a proper closed subset of \(Y\) cannot dominate \(X\). Their ample height is \(O(T)\) by the rational graph coordinates \((c_i,u_i,y_i)\).

Write \(p_W:Y\to W\) for the projection. The determinant of the logarithmic differential is a nonzero section with effective divisor
\[
              J\sim K_Y+D-p_W^*K_W .
\]
Locally it is given by the pullback of
\[
               \omega_W\wedge d\log U_1\wedge\cdots\wedge d\log U_r
\]
for a local generator \(\omega_W\) of the canonical bundle on \(W\). The pullback has at worst simple logarithmic poles along \(D\) since each coordinate is a unit times a monomial in local boundary equations. Vojta, together with the small base height, now gives
\[
                    h_J(P_i)=o(T),                                  \tag{C}
\]
since \(N^{(1)}(D,P_i)\le\sum_j\rho(u_{i,j})+O(1)\). Effectivity bounds this height below away from the support.

For each exponent \(\alpha\) of \(F\) consider the rational function \(U^\alpha/F\) on \(Y\). Every pole is either vertical over \(W\) or supported on \(J\). To verify this, take a prime divisor \(E\) dominating \(W\) with zero coefficient in \(J\).

* Off the boundary, \(p\) has invertible differential at the generic point of \(E\), so is étale there. If \(F\) vanished there, its order would be 1, and \(R\) would have odd order at \(E\), impossible for the square \(p^*R\).
* On the boundary the valuation vector of the \(U_j\) is nonzero. By a unimodular change of characters choose \(V_1,\ldots,V_r\) with \(v_E(V_1)=d>0\) and \(v_E(V_j)=0\) for \(j>1\). The residue of the displayed top form along \(E\) is, up to sign,
\[
             d\,p_W^*\omega_W\wedge d\log\bar V_2\wedge\cdots\wedge d\log\bar V_r .
\]
It is nonzero because the coefficient of \(J\) is zero. Thus the last \(r-1\) residues are algebraically independent over \(K(W)\). After factoring out the smallest power of \(V_1\) in \(F\), its constant coefficient in \(V_1\) is a nonzero Laurent polynomial in these residues. Hence no cancellation occurs at the minimum valuation. In particular \(v_E(F)\le v_E(U^\alpha)\).

There are finitely many poles. A fixed effective divisor \(B\) on \(W\) can absorb all vertical poles by pullback, choosing hypersurfaces containing their proper closed images and allowing multiplicities. Thus the poles are bounded by \(M J+p_W^*B\) for a fixed \(M\). By (C) and the height comparison, each function \(U^\alpha/F\) evaluates to height \(o(T)\). Taking two distinct exponents and dividing contradicts \(h(u_i^{\alpha-\beta})\gg T\). This proves (B).

Finally set \(w_i=y_i/H(c_i,u_i)\in K^*\). Since \(w_i^2=L(c_i)u_i^a\), its cost equals the cost of this square and is \(o(T)\). Expanding the fixed rational expression \(w_i H(c_i,u_i)\) gives a representation of small cost for \(y_i\). This avoids adjoining varying fields of square roots. The lemma is proved.

## 3. Applying the lemma backwards

If the conditional theorem fails, take \(t\to\infty\) with a representation of small cost at scale \(T=2^t\), of fixed total length at most \(\ell\). Select one endpoint type. The affine relation between choices and denominators gives a representation of small cost for \(b_t\). At each previous step one has
\[
              (2b_j+r_j)^2=4a_jg_j b_{j+1}+r_j^2.
\]
All quantities except the two large denominators have height \(O(t+1)\), and \(h(2b_j+r_j)=O(T)\). Consequently the lemma gives a representation of small cost for \(b_j\) on a subsequence. Choose once and for all \(k\) with \(2^{k-3}>2016\cdot5^\ell\). Repeating the argument just \(k\) times produces bounded-length representations for \(b_{t-k}\) on an infinite subsequence, of cost \(o(2^{t-k})\). The bound on their length may be enormous. The spacing theorem with (A) uses only the **end** bound \(\ell\) on the right side of (1), giving a contradiction.

The result would force growing complexity of inverse formulas. It gives no universal sparse representation for the actual odd-greedy choices.
