# Why sparse exponential formulas cannot furnish an inverse series

This is a paper argument. I have no proof of termination and no infinite rational example. The result here uses the classical number-field Subspace Theorem and a theorem of Fuchs and Zannier. The [separate conditional note](CONDITIONAL.md) treats isolated indices.

## Statement

Suppose an infinite positive odd-greedy trajectory starts from an odd-denominator rational. Let \(d_i\) be its choices. Fix a number field \(K\), a finite set \(S\) of its places containing the infinite ones, and a scale \(T_i=2^i\). Write
\[
  w_S(x)=\sum_{v\notin S}|\log |x|_v|
\]
for nonzero \(x\in K\), using product-formula absolute values with local degree weights included. An \(S\)-unit has zero cost. Every product of an \(S\)-unit with a coefficient of absolute logarithmic height \(o(T_i)\) has cost \(o(T_i)\).

**Spacing theorem.** Fix \(k\ge4\). Suppose infinitely many pairs \(d_i,d_{i+k}\) are each expressible as
\[
  \frac{x_1+\cdots+x_m}{x_{m+1}+\cdots+x_{m+n}},\qquad x_j\in K^*,\qquad w_S(x_j)=o(T_i).
\]
Assume a uniform bound on the total term count at the first endpoint, and a bound \(\ell\) at the second. Then
\[
                   2^{k-3}\le 2016\cdot5^\ell.                 \tag{1}
\]
There is no bound on the heights of the \(S\)-units. Their exponents can be unrelated to one another or to time. The same conclusion holds with the reduced remainder denominator \(b\) in place of either or both choices.

In particular, for any fixed \(\ell\) and \(\epsilon_i\to0^+\), indices at which one of these integers has a representation with at most \(\ell\) terms of cost at most \(\epsilon_i2^i\) have **upper Banach density zero**. In fact put \(L=4+\lfloor \log_2(2016\cdot5^\ell)\rfloor\). For any fixed integer \(M\ge L\), all sufficiently late intervals of \(M\) consecutive indices contain at most \(L\) such indices, since all distances from \(L\) through \(M-1\) are eventually excluded. The finitely many initial exceptions have no effect on upper Banach density.

This excludes even positive-density formulas using bounded sums, products and quotients of fixed algebraic bases to arbitrary integer exponents, with coefficients of logarithmic height \(o(2^i)\) in a fixed field. Passing to a fixed splitting field allows traces or fixed-degree norms of such expressions. For instance one cannot build the desired inverse series by interleaving finitely many such rules in an arbitrary order. The theorem leaves open very sparse isolated occurrences and formulas whose complexity grows.

## Why there are many critical values

After a finite initial segment, previously used labels no longer affect the minimum. Indeed the positive choices increase strictly, a consecutive run must break by divergence of the odd harmonic series, and after a gap the preceding odd integer is ineligible. At a fresh choice \(d\ge5\), the next remainder is below \(2/[d(d-2)]<1/d\), preserving freshness.

Write \(a_i/b_i\) for each positive reduced remainder before the choice. Define
\[
 r_i=a_i d_i-b_i=g_i a_{i+1},\qquad b_{i+1}=b_i d_i/g_i,\qquad
 f_i(X)=\frac{X(X+r_i)}{a_i g_i}.
\]
Here \(g_i\) is the full positive cancellation. We have \(1<a_i\), since a numerator 1 ends at the next fresh choice, and \(0< r_i<2a_i\), \((r_i,a_i)=1\), \(b_{i+1}=f_i(b_i)\). Thus \(a_i,r_i,g_i\) have logarithmic heights \(O(i+1)\). Moreover
\[
                 \log b_i,\ \log d_i=\Theta(2^i).
\]
The lower bound follows by \(d_{i+1}>d_i^2/4\) once \(d_i\ge5\), and the upper bound by \(b_{i+1}\le b_i(b_i+2a_i)/a_i\le 3b_i^2\).

**Critical values lemma.** Every composition \(f_{i+k-1}\circ\cdots\circ f_i\) has exactly \(k\) distinct finite critical values, and no finite point has local degree greater than two. The same assertions hold after affine changes at input or output.

Indeed the only finite critical point at step \(j\) is \(-r_j/2\), of image \(c_j=-r_j^2/(4a_jg_j)\). Choose any prime \(p\mid a_j\). Then \(v_p(c_j)<-v_p(2)\). This strict inequality persists, since at such \(z\)
\[
 v_p(f_t(z))=2v_p(z)-v_p(a_tg_t)<-2v_p(2)-v_p(a_tg_t)\le v_p(c_t).
\]
A later critical point has valuation at least \(-v_p(2)\). For distinctness at even later times, the valuation map on this region is strictly increasing as a function of the input valuation. More explicitly, after any step, the old critical orbit has valuation strictly less than every younger critical orbit. This follows inductively from the formula above if the younger value has already entered the region, and from \(v_p(f_t(w))\ge-2v_p(2)-v_p(a_tg_t)\) when \(v_p(w)\ge-v_p(2)\). Thus the images stay distinct. The chain rule and surjectivity over the algebraic closure give the claim.

In particular the composition of any three successive steps has at least **four** critical values on the projective line, counting infinity. Its precomposition with any nonconstant rational function retains all four. A map of the form \(\lambda(A X^n+B X^{-n})\) with \(\lambda\) Möbius has at most three critical values. Its finite nonzero critical points before applying \(\lambda\) map to at most the two square roots of \(4AB\), and when \(AB=0\) it is a monomial followed by a Möbius map. Thus no such precomposition has the exceptional form.

The negative-valuation observation for a single critical orbit is also used in [the prior radical argument](../odd-repo/docs/THEORY_REPORT_R2.md#3-a-use-of-moving-divisors-that-survives-changing-symbols). The pairwise distinction and its application to sparse rational decompositions are the extra steps here.

## Rigidity of the generic inverse tree

A separate consequence uses only the critical values lemma. Write \(G=f_{i+k-1}\circ\cdots\circ f_i\). The geometric monodromy of \(G(X)-t\) over \(\mathbb C(t)\) is the **full automorphism group of the depth-\(k\) binary tree**, of order \(2^{2^k-1}\). Thus every decomposition \(G=A\circ B\) into complex rational functions is an initial block of the given quadratics followed by the remaining block, up to a Möbius transformation between them. This concerns a free parameter \(t\). It gives no assertion of maximality after specializing \(t\) at a particular integer.

For context, compare the [wreath-product criterion for iterates of a single map in Juul, Kurlberg, Madhu and Tucker](https://people.math.rochester.edu/faculty/ttucker/Papers.dir/JKMT.pdf#page=8). The varying-map argument here is direct. The inverse choices have their natural rooted tree, working backwards from \(t\). Continuation around loops off the branch locus preserves the tree. The action on the tree with its deepest leaves removed is full by induction, since this is the inverse problem with the innermost step \(f_i\) omitted. A loop for this shorter problem can avoid the one extra branch value by perturbation. The critical value contributed by \(f_i\) has exactly one ramified point in its entire fiber, of local degree two, by distinctness and the chain rule. A small loop around it therefore swaps just one sibling pair. Conjugation by lifts of the shortened tree's group swaps every sibling pair individually, generating the entire kernel. This proves fullness starting from the degree-two case.

Any rational decomposition partitions a generic fiber into blocks of equal \(B\)-value, invariant as a partition under monodromy. In a full binary tree such a partition is exactly the partition at a fixed level. Indeed the stabilizer of a leaf acts transitively on all leaves whose common ancestor with it is at a specified level. In a nonsingleton block containing this leaf, take the shallowest such ancestor occurring. Its entire opposite child subtree must belong to the block. Fix a leaf there and use its stabilizer to get the entire first child subtree as well. Transitivity gives the same level everywhere. Thus \(B\) has the same generic fibers as the indicated prefix \(P\) and the same degree. As a function over \(\mathbb C(P)\), all conjugates of \(B\) agree, so \(B\in\mathbb C(P)\) by separability. Equality of degrees gives \(B=\lambda\circ P\) with \(\lambda\) Möbius.

The decomposition constraint applies even to a proposed rational shortcut known only along infinitely many input values, if the lag and degrees are fixed and the descriptions have logarithmic height \(o(2^i)\) over \(\mathbb Q\). For each such index suppose \(A_i(B_i(b_i))=b_{i+k}\) with all evaluations defined. Clearing denominators in \(A_i(B_i(X))-G_i(X)\) gives a polynomial of bounded degree and logarithmic coefficient height \(o(2^i)\), with root \(b_i\). A nonzero such polynomial cannot have a root this large by the elementary root bound. Thus the proposed maps decompose the formal composition at every sufficiently late such index and must have the indicated form.

## A consequence of the Subspace Theorem

Let \(T\to\infty\) along a sequence of tuples in \(K^*\) of fixed length satisfying \(x_0+\cdots+x_l=0\), with no nonempty proper vanishing subsum. If each \(w_S(x_j)=o(T)\), then
\[
                       h(x_j/x_m)=o(T)\qquad(0\le j,m\le l).        \tag{2}
\]
Here \(h\) denotes absolute logarithmic height. This consequence needs no bound on the full tuple height.

Proof by induction on length. Two terms are immediate. Otherwise put \(Y=(x_1,\ldots,x_l)\), and let \(H(Y)\) be multiplicative projective height. A countersequence has \(\log H(Y)\gg T\) after passage to a subsequence, since adjoining \(x_0\) costs at most \(\log l\). At each place in \(S\) omit a largest of the \(l+1\) coordinates, using the others as linear forms in \(Y\). Their determinant is a unit up to sign. The choices may be fixed on a subsequence. By the product formula and the outside cost,
\[
 \prod_{v\in S}
 \frac{\prod_{j\ne j(v)}|x_j|_v}{\|Y\|_v^{l}}
 \le e^{o(T)} H(Y)^{-l-1}.
\]
Here \(\|\cdot\|_v\) is the maximum coordinate norm. The [projective number-field Subspace Theorem, Theorem 2.13](https://dmg.tuwien.ac.at/drmota/DiplomarbeitLanz.pdf#page=23) gives a fixed nontrivial linear relation on \(x_1,\dots,x_l\) along a further subsequence.

Split its nonzero terms into minimal vanishing groups, fixing the partition on a subsequence. The grouped ratios have small height by induction, since the coefficients are fixed and \(x_0\) is absent. Leave the indices with zero coefficient as singletons. Replace each group in the **original** relation by the unweighted sum of its coordinates. These sums are nonzero and have ratios of height \(o(T)\) to their individual entries by the triangle and product height inequalities. The shorter equation therefore has the required outside cost and remains nondegenerate. Induction again gives (2), a contradiction. This proof also gives the variant with \(O(T)\) throughout, by arguing on a subsequence with \(\log H(Y)/T\to\infty\).

## Turning endpoint values into an identity

For either choice of endpoints \(u_i,v_i\) at distance \(k\) the dynamics gives \(v_i=G_i(u_i)\) with \(G_i\) the above \(k\)-fold composition, including the input or output affine change \(b_i=a_i d_i-r_i\) as needed. For fixed \(k\) the degree is \(2^k\) and each coefficient has logarithmic height \(O_k(i+1)\).

On an infinite subsequence fix the two term counts. Arrange all endpoint summands in a list \(x_{1,i},\ldots,x_{m,i}\). Clear the two denominators in \(v_i=G_i(u_i)\) and distribute to obtain a vanishing sum of bounded length of terms
\[
              C_i\prod_{j=1}^m x_{j,i}^{\alpha_j}.
\]
The exponents belong to a fixed finite set and the nonzero \(C_i\) have height \(o(T_i)\). Pass to a subsequence on which zero coefficients and a partition into minimal vanishing groups are fixed. Within each group (2) gives
\[
 h\left(\prod_j x_{j,i}^{\alpha_j-\beta_j}\right)=o(T_i).
\]

Let \(U\subset\mathbb Q^m\) be the span of all such within-group differences. Every integer vector in \(U\) gives the same small-height conclusion by clearing the fixed rational denominators and using \(h(x^e)=|e|h(x)\). Choose \(w\in U^\perp\cap\mathbb Z^m\) with \(w_j\ne w_l\) whenever \(e_j-e_l\notin U\), where \(e_j\) are standard basis vectors. This avoids only finitely many proper rational subspaces. Replace each term in the two endpoint expressions by \(x_{j,i}X^{w_j}\), obtaining rational functions \(P_i,Q_i\) respectively. Their denominators are nonzero at 1. The cleared relation becomes an identity
\[
                         Q_i(X)=G_i(P_i(X)),
\]
because each vanishing group acquired a common monomial.

For all large \(i\) the input \(P_i\) is nonconstant. Otherwise take a nonzero denominator coefficient and the corresponding numerator coefficient. Their ratio is \(u_i\), yet all their summands with that weight have pairwise ratios of height \(o(T_i)\). Dividing both coefficients by one summand gives \(h(u_i)=o(T_i)\), impossible. This also shows that \(U=\mathbb Q^m\) cannot occur along the putative subsequence.

Factor the first three steps into the inner function, together with \(P_i\) and the input affine change. The outer degree is \(2^{k-3}\). The inner function avoids the exceptional form by the critical values lemma. Clearing Laurent powers in \(Q_i\) gives a quotient of polynomials with at most \(\ell\) terms altogether, without requiring coprimality. The [Main Theorem of Fuchs and Zannier, JEMS 14 (2012), p. 177](https://ems.press/content/serial-article-files/31810?nt=1#page=3) gives (1).

## Scope

The proof lifts exact endpoint relations. It makes no assumption of independence of consecutive choices, of periodicity of the numerators, or of bounded cancellations. No step shows that every infinite trajectory would admit these endpoint descriptions. In particular the integer \(d_i\) itself is generally too expensive to count as a small-height coefficient.

## Verification

[CriticalValues.lean](../proofs/CriticalValues.lean) proves \(X=2b\) transforms a denominator step into \(X(X+2r)/(2D)\) for \(D=ag\), and proves that the forward images of the rational starting points \(-r_i\) at their respective phases never collide. These are the two statements `OddCriticalValues.doubled` and `OddCriticalValues.no_collision`. The chain rule, critical-value count, heights, decomposition theorem and spacing theorem are paper arguments. [check.py](check.py) replays exact rational identities and compares the critical orbits on finite inputs. Its coverage is recorded in [check.log](check.log).
