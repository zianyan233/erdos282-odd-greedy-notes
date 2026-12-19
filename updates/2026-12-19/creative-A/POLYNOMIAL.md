# Which odd greedy tails can a polynomial dynamical system generate?

This is a paper proof. The statements concern hypothetical infinite positive trajectories and do not establish existence or termination. Throughout, a polynomial system means a fixed map \(F\) on a finite-dimensional affine space, one starting vector \(z\), and a polynomial observable \(h\). At time \(j\) its output is \(h(F^j(z))\). There is no degree or dimension limit, but the system is fixed as time varies. Division, rounding and tests depending on the current state are outside this definition.

## Two characterizations

Discard the initial segment where the unused-denominator rule can matter. Write \(a_i/b_i\) in lowest terms before choosing \(d_i\), and set
\[
 y_i=b_i/a_i,\quad s_i=d_i-y_i=r_i/a_i,\quad
 r_i=g_i a_{i+1},\quad b_{i+1}=b_i d_i/g_i .
\]
Here \(g_i\) is the full cancellation. We have \(0<s_i<2\) and \((a_i,r_i)=1\). The gaps \(s_i\) determine \(a_i,r_i\) by lowest terms and then \(g_i=r_i/a_{i+1}\). We use
\[
 y_{i+1}=y_i+y_i^2/s_i,\qquad
 d_{i+1}=d_i^2/s_i-d_i+s_{i+1}.                         \tag{1}
\]
Since \(a_{i+1}<2a_i\), the logarithmic height of \(s_i\) is \(O(i+1)\). The positive initial reciprocal can be taken above 2. Then \(y_{i+1}/2>(y_i/2)^2\), so \(\log y_i\gg 2^i\). Also
\[
                       \prod_{i<n}s_i=\frac{a_n}{a_0}\prod_{i<n}g_i\ge 1/a_0.       \tag{2}
\]

**Theorem A.** A tail of the actual odd choices \(d_i\) is the output of a polynomial system over \(\mathbb C\) if and only if the gaps \(s_i\) are eventually periodic. When this holds a polynomial system over \(\mathbb Q\) suffices. In particular, unbounded reduced numerators exclude all such systems.

**Theorem B.** A tail is the output of a polynomial system with integer coefficients and integral starting vector if and only if, after a shift, the gaps are periodic and the following finite certificate exists.

Take any whole number of periods as a length \(l>0\). Write
\[
 P_0(X)=X,\qquad P_{j+1}=P_j^2/s_j-P_j+s_{j+1},\qquad s_l=s_0.
\]
We ask for some such \(l\), an even integer \(M>0\), and the first label \(c=d_0\) of the shifted tail such that
\[
 \begin{split}
 P_j(c+MT)&\in\mathbb Z[T]\quad (0\le j<l),\\
 P_j(c+MT)&\equiv 1\pmod{2}\quad (0\le j<l)\qquad\text{coefficientwise},\\
 (P_l(c+MT)-c)/M &\in \mathbb Z[T].                    \tag{3}
 \end{split}
\]
The length in (3) may exceed the least period. A certificate gives an entire arithmetic progression of counterexamples. For a direct search, take any rational gaps in \((0,2)\), require \(c-s_0>2\) with odd reduced numerator of \(c-s_0\), and take \(M\) even. There is no requirement that the starting labels be bounded.

The variable in (3) is the first **chosen label**. The input fraction at parameter \(t\ge0\) is \(1/(c+Mt-s_0)\). If the reduced denominator of \(s_0\) is \(a\), those inputs have fixed numerator \(a\) and odd denominators in a progression of difference \(aM\).

### Sufficiency

With periodic gaps, (1) is a polynomial rule with rational periodic coefficients. A phase vector cycling through the coordinate vectors selects a coefficient by a linear form. This gives Theorem A in one direction. Under (3), store an integer parameter and a cycling phase vector of length \(l\). At phase \(j\) output \(P_j(c+MT)\). Keep the parameter until the last phase, then replace it by \((P_l(c+MT)-c)/M\). Both selection and update are integer polynomials in the vector and parameter. This gives sufficiency in Theorem B.

For a candidate certificate the resulting labels are odd. If \(D\) is the current label and \(y=D-s>2\), the next reciprocal is \(y+y^2/s>D\), since \(y>s\). The gap test is strict, the current choice is least, and the next label is fresh. The new remainder is exactly \(1/y-1/D\), still positive. This proves the assertion for all nonnegative starting parameters. For the real sum, the reciprocals tend to infinity by (1), so the remainders tend to zero.

## 1. Lifting output curves without losing the hidden state

We give the details because fitting an arbitrarily long finite word does not imply the existence of a single input realizing all of it.

First reduce a complex polynomial presentation of a rational sequence to a rational presentation. Keep the degrees and dimension fixed and use indeterminates for its coefficients and starting vector. All the conditions imposing the prescribed outputs are polynomial equations over \(\mathbb Q\). The ideal they generate is proper even over \(\overline{\mathbb Q}\), by the given complex solution. The weak Nullstellensatz gives one solution over \(\overline{\mathbb Q}\) to the entire ideal. The finitely many entries lie in a single number field. Expanding in a rational basis starting with 1 gives rational structure constants for multiplication, and the first output coordinate is the desired rational value. We retain the original system in the integral case.

Put \(h_j=h\circ F^j\). There is an integer \(m\ge1\) such that two states over any extension field that agree on \(h_0,\ldots,h_{m-1}\) agree on every future output. Indeed the ascending chain of ideals generated by the successive differences \(h_j(U)-h_j(V)\) in \(\mathbb Q[U,V]\) stabilizes. This argument does not assume a rational inverse for the observation map.

We will use an elementary lifting fact in characteristic zero.

**Local lifting fact.** Let \(X\) be an irreducible affine variety over a field \(k\) of characteristic zero and \(\pi:X\to Y\) a polynomial map with dense image in its affine closure \(Y\). There is a nonempty open subset of \(X\) on which the following holds. Through a \(k\)-point \(u\) in that subset, any formal curve \(v(t)\in Y(k[[t]])\) with \(v(0)=\pi(u)\) lifts to a formal curve \(U(t)\in X(k[[t]])\) through \(u\). For polynomial \(v(t)\) over \(\mathbb Q\) with integral \(u\), there is an integer \(M>0\) with \(U(Mt)\in\mathbb Z[[t]]^d\). Over \(\mathbb Q_p\) the corresponding dilation can be taken to be a power of \(p\) if \(u\) is integral there.

Here is a proof. Choose a transcendence basis \(w\) of \(k(X)/k(Y)\), followed by a primitive element for the finite separable extension of \(k(Y)(w)\). The minimal polynomial \(A(Y,w,Z)\), after clearing denominators, has nonzero derivative in \(Z\) at the generic point. The source is birational over \(Y\) to this hypersurface on a dense open set (localize at the coefficients needed to make the polynomial monic). Shrink the open set so the coordinates, inverse rational map, and nonzero derivative all specialize there. A trivial extension can use the equation \(Z=0\). Keep \(w=w(u)\) and solve \(A(v(t),w(u),Z(t))=0\) at the simple root above \(u\) by successive coefficients. All open conditions used by the inverse hold at the constant term. This yields the lift and all its defining identities.

For clarity on denominators, after translation of the root and division by the linear coefficient the equation is
\[
 Z=\sum c_{ij}t^i Z^j,
 \qquad (i,j)\ne(0,0),(0,1).
\]
Choose an integer \(B\) clearing all coefficients, or a sufficiently large power of \(p\) locally. Substitute \(Z=BZ'\), \(t=B^2 t'\). Every new coefficient is integral since \(2i+j-1\ge1\). The solution has integral coefficients recursively. In the finite list of inverse rational expressions one can enlarge the dilation again. Normalize each denominator to constant coefficient 1, clear the bounded denominators of all positive-degree coefficients by scaling, and invert the resulting integral series. The output constant terms were integral by hypothesis. This proves the fact.

Apply this to the output map \(\pi=(h_0,\ldots,h_m)\). We need only finitely many source varieties over \(\mathbb Q\) to cover all rational states by such open sets. Start with the full affine space, take the complement of the good open, split into irreducible components over \(\mathbb Q\) and repeat. Dimension strictly decreases on the complements. Each associated target closure is defined by finitely many fixed polynomials.

For a fresh index \(i\) use a variable \(Y\) and define
\[
 Y_{i,0}=Y,\qquad Y_{i,j+1}=Y_{i,j}+Y_{i,j}^2/s_{i+j},\qquad
 D_{i,j}(Y)=Y_{i,j}+s_{i+j}.                              \tag{4}
\]
In particular \(D_{i,j}(y_i)=d_{i+j}\) and \(D_{i,j}(0)=s_{i+j}\). Every fixed polynomial relation on the first \(m+1\) outputs at an actual state holds identically on the corresponding curve for all sufficiently late \(i\), provided the relation is taken from the finite list above. Indeed substitution gives a polynomial of bounded degree with logarithmic coefficient heights \(O(i+1)\). If nonzero, clearing the bounded number of denominators gives an integer polynomial with coefficients of absolute size \(\exp(O(i+1))\). Its roots have absolute value at most \(1+\exp(O(i+1))\), too small for \(y_i\).

Thus for every sufficiently late \(i\), the curve of \(m+1\) outputs at \(Y=y_i+t\) lifts to a state \(U_i(t)\) over \(\mathbb Q[[t]]\) through the actual state. By (4) the last \(m\) outputs agree with the first \(m\) outputs of
\[
                 U_{i+1}(Y_{i,1}(y_i+t)-y_{i+1}).
\]
The substitution has zero constant term. The finite determination property, applied to this state and \(F(U_i(t))\) over the Laurent series field, makes **all** their future outputs agree. Iterating this argument to each fixed depth proves simultaneously
\[
                h_j(U_i(t))=D_{i,j}(y_i+t)\quad(j\ge0).             \tag{5}
\]
Only the finite list of equations for \(m+1\) outputs needed the height argument. There is no unproved height bound uniform in \(j\) here.

## 2. A finite set of primes for all the gaps

Fix one such index \(i\). The coordinates of \(U_i(t)\) are power series over \(\mathbb Z[S^{-1}]\) for some fixed finite set of primes \(S\). This follows by the simple-root construction, adding the finitely many constant denominators to \(S\). Enlarge \(S\) to contain the denominators of \(F,h,y_i\). Since a polynomial system uses only addition and multiplication at every iteration, (5) implies that all \(D_{i,j}(Y)\) have coefficients in \(\mathbb Z[S^{-1}]\), after translating back by \(y_i\). Their constant terms show that all \(s_{i+j}\) lie in this same ring.

In fact each gap is a **unit** there. For any \(p\notin S\), the coefficient of \(Y\) in every \(Y_{i,j}\) is 1 and the constant term is zero. The quadratic coefficient changes by exactly \(1/s_{i+j}\) from one step to the next. It is integral at \(p\) at both steps. Hence \(1/s_{i+j}\) is also integral there. This proves the claim for every future index, even if cancellations vary.

## 3. From finite prime support to periodicity

Here one needs that gaps are observations of a fixed rational system. Finite support alone is a different question. Adjoin one variable to the given system and iterate
\[
 (z,y)\longmapsto \left(F(z),\frac{y h(z)}{h(z)-y}\right),
 \qquad s=h(z)-y .
\]
Every actual iteration is defined. This is the dynamical \(S\)-unit setting of [Bell, Chen and Hossain](https://arxiv.org/abs/2005.04281). We include the short argument for the needed recurrence using the [finite-rank unit equation theorem of Evertse, Schlickewei and Schmidt, Theorem 1.1](https://arxiv.org/pdf/math/0409604#page=2).

Take the stabilized Zariski closure over \(\mathbb C\) of the tails of the enlarged state orbit. Closed sets satisfy the descending chain condition. On the open set of definition the orbit is dense and the next-state map has dense image in the same closure. Each irreducible component meets this open set densely. The closure of its image is irreducible, and these finitely many images cover the closure. Thus the map permutes the components dominantly, since each target component needs one source. An orbit point in an intersection would stay in the union of intersections, contrary to the stabilized closure. The tail therefore visits a cycle of components, and the subsequence in each component is dense there.

On a fixed component, let \(u_n\) denote the subsequence of gaps along these visits. Sufficiently many successive gaps are algebraically dependent as rational functions on the component, because its dimension is finite. Choose a vanishing polynomial with the fewest nonzero monomials, evaluated at those rational functions. It has at least two monomials. Every proper nonempty subsum has nonzero value on a dense open subset. On this subset divide by one of the monomials. The unit equation theorem gives finitely many possible tuples of ratios at the orbit points, since all the values are in the same finitely generated multiplicative group before the fixed coefficients are inserted. A two-term relation already has a fixed ratio. Irreducibility and density imply that one tuple of ratios holds identically. In particular there are integers \(e_j\), not all zero, with
\[
                         \prod_{j=0}^k u_{n+j}^{e_j}=C
\]
for the entire subsequence. The identity of rational functions holds at all these points since their iterates are defined and the gaps are nonzero.

For each \(p\in S\), the integer sequence \(v_p(u_n)\) has size \(O(n+1)\) and satisfies a constant-coefficient linear recurrence, after differencing once to remove the constant. Such a sequence is eventually affine on progressions. Indeed the rational span of its shifts is finite-dimensional and embeds by the first sufficiently many coordinates. The subgroup generated by the shifts embeds into a finite-rank integer lattice and is finitely generated. The shift acts on it by an integer matrix. Powers of this matrix have size \(O(n+1)\), by evaluating the finitely many basis sequences at the shifted coordinates. Its eigenvalues have modulus at most 1. The characteristic polynomials of all powers have bounded integer coefficients, hence each nonzero eigenvalue is a root of unity. Jordan blocks at such eigenvalues have size at most 2 by the same growth bound. This gives the assertion.

Taking a common progression length for all primes and components, each gap progression now has the form \(A B^n\) with fixed positive rationals \(A,B\). Since every gap is below 2, each \(B\le1\). A strict inequality on even one progression would send the full product in (2) to zero, since the negative quadratic term in the logarithm dominates the linear terms. Thus every \(B=1\). This finishes Theorem A.

## 4. From an integral hidden state to a finite return certificate

For Theorem B assume that \(F,h\) and the starting vector are integral. Discard the transient in Theorem A, let \(r\) be a gap period, extend the \(P_j\) of (3) indefinitely by periodicity and put \(R=P_r\). Write \(z_n=F^{rn}(z)\) and \(x_n=h(z_n)=d_{rn}\). For all \(j,n\ge0\),
\[
          P_j(x_n)=h(F^j(z_n)),\qquad P_{kr+j}=P_j\circ R^k.           \tag{6}
\]
The following uniformity in the **center** of expansion is important. The single lift (5) would suffice for an open progression of labels. For a finite return certificate we must also compare different starting times on the same trajectory.

**Uniformity lemma.** For every prime \(p\) there exist integers \(A,N\ge0\) such that
\[
             P_j(x_n+p^A T)\in\mathbb Z_p[T]
             \qquad(n\ge N,\ j\ge0).                              \tag{7}
\]
One can take \(A=N=0\) outside the finite set of primes appearing in the numerators or denominators of the periodic gaps, by (1).

Fix \(p\) and let \(K\subseteq\mathbb Z_p^d\) be the compact set of subsequential limits of \(z_n\) with indices tending to infinity. Under \(F^r\) the sequence modulo each \(p^t\) is eventually periodic by finiteness and determinism. The reduction of \(K\) is the entire eventual cycle at that precision, and every element of \(K\) visits every point of this cycle modulo \(p^t\). In particular every orbit in \(K\) is dense there. Its continuous image under \(h\) evolves by \(R\), by (6).

*If \(h(K)\) is infinite*, choose an irreducible component of the Zariski closure of \(K\) over \(\mathbb Q_p\) on which \(h\) is dominant onto the line. The points of \(K\) on the component outside all the others are Zariski dense there. Thus some \(u\in K\) is in the good open set of the local lifting fact for \(h\). All the identities in (6) hold on this component as polynomial identities, since they hold on \(K\). Lift \(h(u)+p^a T\) to a formal curve through \(u\) with integral coefficients for some \(a\ge0\). Applying \(h\circ F^j\) to that curve gives
\[
                         P_j(h(u)+p^a T)\in\mathbb Z_p[T]
                         \qquad(j\ge0).
\]
Here integrality of the hidden system is used for every iterate, and the resulting power series are polynomials by (6).

The phase sequence visits \(h(u)+p^a\mathbb Z_p\) with bounded gaps eventually, because the state residues modulo \(p^{a+1}\) recur on a finite cycle. Let \(D\) bound the waiting time. For a late center \(x_n\), take \(0\le k\le D\) with \(R^k(x_n)\) in this ball. Increase \(A\) uniformly so that all \(P_j(x_n+p^A T)\) for \(0\le j\le Dr\) have nonconstant coefficients in \(p^a\mathbb Z_p\). This is possible by the binomial theorem for the finitely many rational polynomials at integral centers. Their constants are integral. In particular \(R^k(x_n+p^A T)=h(u)+p^a V(T)\) with \(V\in\mathbb Z_p[T]\). Substitution handles all later \(j\), giving (7).

*If \(h(K)\) is finite*, it is a cycle of \(R\), say of length \(q\). No point \(v\) on that cycle can have \(|(R^q)'(v)|_p>1\). Otherwise \(R^q\) would strictly expand small nonzero distances from \(v\). To see that this is impossible, take disjoint small neighborhoods of the cycle in which the phase of the next point, if it is again in their union, must be the next phase. This follows by continuity and separation of the finite cycle. All sufficiently late terms lie in the union by compactness. Thus the subsequence in each phase converges to its cycle point and cannot ever equal it, since the integer labels strictly increase. This contradicts strict expansion.

For each such \(v\), a sufficiently small disk \(v+p^a\mathbb Z_p\) maps into itself under \(R^q\) coefficientwise. The constant is fixed, the derivative is integral, and shrinking handles all higher coefficients. For \(0\le j<qr\) the constants \(P_j(v)\) are integral by (6) and continuity. Shrink the disks again to make all these polynomial images integral coefficientwise. Iteration proves the same for every \(j\). The late centers lie in the union of the disks, and translating the disk coordinates by integral constants preserves the property. This proves (7) in both cases.

**Closing the return.** Let \(S\) include 2 and all prime factors of the gap numerators and denominators. Choose \(A_p\) as in (7) and \(N\) common. Put
\[
                         M=\prod_{p\in S}p^{2A_p+1}.
\]
For \(n\ge N\) and all \(j\), the coefficients of \(P_j(x_n+MT)\) are rational and integral at every prime, hence integers. The nonconstant coefficients are even. For degree \(k\ge2\) they are moreover multiples of \(M\), since at each \(p\in S\) the valuation is at least \(k(2A_p+1-A_p)\ge 2A_p+1\).

It remains to control the linear and constant coefficients of a return. The derivatives \((R^m)'(x_N)\) are nonzero because every one-step derivative \(2d_i/s_i-1\) on the actual trajectory is positive. Their valuation vectors at \(p\in S\) are bounded below componentwise by \(-A_p\) from (7). Choose an infinite subsequence on which \(x_{N+m}\) has the same residue modulo \(M\). There exist \(m_1<m_2\) in it with every derivative valuation nondecreasing between them. In fact an infinite sequence of integers bounded below has an infinite nondecreasing subsequence, and this can be applied successively in each of finitely many coordinates.

Now set \(c=x_{N+m_1}\) and \(l=r(m_2-m_1)\). The constant \(P_l(c)\) equals \(c\) modulo \(M\). By the chain rule \(P_l'(c)\) is the quotient of the two derivatives, integral at \(S\), and elsewhere integral by (1). The linear coefficient of \(P_l(c+MT)\) is therefore also divisible by \(M\). This proves (3), completing Theorem B.

## 5. What this removes from the inverse search

A polynomial hidden state of arbitrary finite dimension cannot conceal a nonperiodic sequence of reduced numerators and cancellations. This conclusion goes beyond a single rational source variable related by a bounded-degree curve. A presentation over the integers further requires a checkable congruence return, even if it uses many hidden variables.

In particular, if a proposed periodic gap word has an odd prime at which every rational critical start fails the local test, it has no integral polynomial presentation. See [the critical point test](DISCOVERY.md). It can still have a rational-coefficient presentation if it occurs on an isolated integer trajectory. The gaps being periodic by itself gives no integral presentation.

No theorem here requires the actual greedy algorithm to admit such a presentation. Selection of the next odd denominator uses a rounding operation, and rational maps with divisions in their dynamics also fall outside the argument. Nor have I excluded (3) in all periods. Theorem B therefore describes a place to look for a disproof and a way to certify one if found.

## 6. Even a single arithmetic subsequence suffices

**Theorem C.** Both characterizations still hold if the system is only required to generate
\[
                          d_i,d_{i+q},d_{i+2q},\ldots
\]
for some sufficiently late \(i\) and some fixed stride \(q\ge1\). In the integral case the certificate still covers every intervening step. In either converse one can simply iterate the given polynomial update \(q\) times to sample it.

Here are the changes for necessity.

**Lift.** Use the polynomials \(D_{i,jq}\) from (4) in place of \(D_{i,j}\). They have bounded degree and coefficient heights \(O(i+1)\) for fixed \(j,q\). The overlapping lift uses time \(i+q\) and substitution \(Y_{i,q}(y_i+t)-y_{i+q}\). Hence
\[
                     h_j(U_i(t))=D_{i,jq}(y_i+t)\quad(j\ge0).
\]
All sampled polynomials have coefficients integral outside one finite set of primes, just as before.

**Recover the prime support between samples.** For \(p\) outside this set use the Gauss norm on \(\mathbb Q[Y]\), the largest \(p\)-adic absolute value of a coefficient. It is multiplicative by scaling each factor to integral coefficients with nonzero reduction and multiplying over the residue field. For \(V=Y_{i,j}\) the zero constant term gives
\[
       \|Y_{i,j+1}\|_p=\|V\|_p\max(1,\|V\|_p/|s_{i+j}|_p).
\]
The norms start at 1, never decrease and are at most 1 at every sampled time. Thus \(|s_{i+j}|_p\ge1\) for **every** \(j\), so no gap numerator is divisible by \(p\). Every subsequent reduced gap denominator divides the preceding gap numerator, by \(r_t=g_t a_{t+1}\). The initial denominator is covered by the sampled constant term. Thus all gaps are units outside the fixed set.

**Recover the hidden gaps by finitely many Taylor coefficients.** Put \(N=2^q\). At a sampled time \(t\) let \(B_t(X)\) be the degree-\(N\) polynomial giving label \(t+q\) from label \(t\) by (1). There is a fixed *rational* dynamical system whose observations give all coefficients of \(B_t\) at successive sampled times. The state is a vector \(Z(u)\) of power series truncated modulo \(u^{N+1}\), with \(h(Z(u))=d_t+u\). Initially take the lift \(U_i\) above. Form
\[
          W(u)=F(Z(u)),\qquad L(u)=h(W(u)).
\]
At each sampled time \(L(u)\) is exactly the Taylor polynomial \(B_t(d_t+u)\). Its constant term is the next label, and its linear coefficient is nonzero by the strictly positive derivatives on the actual orbit. Replace \(Z\) by \(W((L-L(0))^{\langle-1\rangle}(u))\), where the superscript denotes compositional inversion at zero. These operations on the first \(N+1\) coefficients are rational, with inversion requiring only divisions by the linear coefficient. To verify the assertion inductively, use the full initial formal lift. Every future output is the prescribed polynomial in the variable first label. Each reparametrization preserves these identities with the first block removed, by (1). Truncation commutes with all these operations because the substituted series has zero constant. No coefficient past order \(N\) can affect a later state. Translating \(L\) back gives \(B_t\).

For any block of \(k\ge1\) steps with leading coefficient \(b\), the coefficient of degree \(2^k-1\) is \(-2^{k-1}s_t b\), by the first quadratic and repeated squaring of the leading terms. This recovers \(s_t\). The block factors through \(R_t(X)=X^2/s_t-X\). The unique outer polynomial in \(R_t\) is recovered rationally by successively subtracting known multiples of its powers from highest degree down. If \(k>1\), the recovered polynomial is the next block evaluated at \(X+s_{t+1}\). Its next-to-leading coefficient divided by its leading coefficient is now \(+2^{k-2}s_{t+1}\), by translating a degree-\(2^{k-1}\) polynomial. This recovers the next gap, so translate back and continue. For \(k=1\) the original constant is \(s_{t+1}\). Thus every offset in the sampled block is a rational observation of the same finite-dimensional rational system.

Apply §3 to these finitely many observations, first obtaining geometric progressions for each. The size bound and the product (2) are applied to the full interleaving. This proves eventual periodicity.

**Integral case.** Increase the gap period \(r\) to a multiple of \(q\), and use \(z_n=F^{rn/q}(z)\) after the shift. Identity (6) for hidden states now concerns only \(P_{jq}\), with \(h(F^j(z_n))\) on the right. The proof of (7) works for these sampled polynomials. Between samples, each \(P_{jq+k}\) for \(0\le k<q\) is one of finitely many rational polynomials applied to \(P_{jq}\), by gap periodicity. Increase the dilation exponent by a fixed amount so all nonconstant coefficients of the latter are divisible by a common local denominator of that finite list. The binomial theorem gives integral nonconstant coefficients for every intermediate polynomial, and the constants are the actual integer labels. This recovers (7) in full. The return argument in §4 applies unchanged.


### An exact stride test for one-variable iteration

In the special case where each sampled label is the entire state, the least possible stride of a fixed rational iteration equals the least eventual period of the gaps, if that period exists. More precisely, a fixed rational function taking every sufficiently late sampled label to the next one forces the gaps to repeat with period dividing the stride.

For a rational function with complex coefficients one may first descend to rational coefficients. The equations on its numerator and denominator coefficients from all the sampled pairs are linear over the rationals. Their common kernel has a rational basis and it contains an element with nonzero denominator polynomial. That polynomial excludes at most finitely many of the distinct sampled labels. Clearing denominators in the equality with the block polynomial \(B_t\) then gives a fixed degree bound and coefficient heights \(O(t+1)\), while the root \(d_t\) has logarithm \(\gg 2^t\). Thus each sufficiently late block polynomial equals this same rational function identically. The coefficient recovery proved above makes all those blocks of gaps identical. Conversely a whole gap period gives a fixed rational-coefficient polynomial iteration by (1). In particular stride one is impossible, since the denominators of the gaps in lowest terms are consecutive reduced numerators, which alternate in parity.
