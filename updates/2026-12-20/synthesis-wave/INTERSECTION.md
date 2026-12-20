# One real parameter for the eight-cycle and an extension to arbitrary words

**The integer intersection is open.** The following gives an exact alternative arithmetic test and excludes every algebraic value of its real parameter. The equivalences, a finite denominator exclusion and the critical-value count under explicit hypotheses are checked in Lean. The exclusion of all algebraic parameters is a paper proof.

## 1. Independent square tests

Let \(a=(a_i)_{i\ge0}\) be any sequence of positive integers with \(a_{i+1}<2a_i\). Put
\[
 L_i=2^i a_0,\qquad Q_0=1,\qquad Q_{i+1}=2a_iQ_i^2,\qquad
 Z_i=\frac{t^{2^i}}{Q_i},\qquad K_i=2a_i a_{i+2}-a_{i+1}^2.
\]
For the word of interest \(a=(8,11,16,13,16,11,8,13)^\infty\), the offsets \(K_i\) repeat
\[
 (135,30,343,30,135,222,-41,222).
\]
Say a real \(t\ge0\) passes if for every \(i\) there is an odd integer \(b\ge128L_i^3\) satisfying
\[
 a_i\mid b+a_{i+1},\qquad
 \left| Z_i^2-K_i-(2b+a_{i+1})^2\right|\le1.                 \tag{1}
\]
The quantifiers here are \(\exists t\;\forall i\;\exists b\). Each test uses the specified word and the same real \(t\). There are no conditions relating the integer witnesses at different indices.

**Theorem 1.** For the eight-cycle, existence of such a \(t\) is equivalent to existence of a legal ordinary integer in the diagonal intersection. It is also equivalent to failure of termination on an upstream input with eventual reduced numerator at most 16. For arbitrary words, existence of some \(a,t\) passing (1) is equivalent to failure of the full upstream assertion.

| Checked theorem | File |
| --- | --- |
| `OddGreedy.PowerTest.hits_iff`, the local-to-global equivalence | [IntersectionNew.lean](proofs/IntersectionNew.lean) |
| `OddGreedy.PowerTest.Hits.no_small_denominator`, exclusion of \(qZ_i=p\) for \(0<q\le L_i\), \(p\in\mathbb N\) | [IntersectionNew.lean](proofs/IntersectionNew.lean) |
| `OddGreedy.PowerTest.sixteen`, the upstream equivalence for the fixed word | [IntersectionUpstream.lean](proofs/IntersectionUpstream.lean) |
| `OddGreedy.PowerTest.unrestricted`, the unrestricted equivalence | [IntersectionUpstream.lean](proofs/IntersectionUpstream.lean) |
| `OddGreedy.PowerTest.sixteen_explicit` and `unrestricted_explicit`, eliminating all integer witness sequences | [IntersectionDecode.lean](proofs/IntersectionDecode.lean) |

**Proof.** Take witnesses \(b_i\) in (1), write \(Y_i=2b_i+a_{i+1}\) and
\[
 H_i=Y_i^2+K_i=4b_i(b_i+a_{i+1})+2a_i a_{i+2}.
\]
Since \(a_i\le L_i\) and \(|K_i|\le8L_i^2\),
\[
 |Z_i-Y_i|\le\frac{9L_i^2}{Z_i+Y_i}\le\frac{9}{256L_i}.
                                                               \tag{2}
\]
The identity \(Z_i^2=2a_i Z_{i+1}\) and (2) imply \(|H_i-2a_iY_{i+1}|\le2\). This difference is divisible by four. Its vanishing gives
\[
 a_i b_{i+1}=b_i(b_i+a_{i+1}),\qquad d_i=(b_i+a_{i+1})/a_i,\qquad
 b_{i+1}=b_i d_i.                                               \tag{3}
\]
As both denominators are odd, \(d_i\) is odd. The positive gap \(a_{i+1}/a_i<2\) gives the least odd choice. Also \(b_{i+1}/a_{i+1}>d_i\) follows from \(b_i>2a_i\). The deleted choices stay below every later reciprocal, so this is the actual distinct-unused recursion. Reduction of \(a_i/b_i\) can only decrease its numerator.

Conversely suppose (3) holds with the size, parity and divisibility conditions in (1). For each \(i\), let \(S_i\subseteq[0,\infty)\) be the closed set cut out by \(|Z_i^2-H_i|\le1\). It is nonempty since \(t\mapsto Z_i\) is onto the nonnegative reals. From (3), \(H_i=2a_iY_{i+1}\), hence (2) gives \(S_{i+1}\subseteq S_i\). The first set is compact. Their intersection supplies the same \(t\) at all indices.

For the unrestricted implication, take the positive reduced trace \(u_i/v_i\) after the initial transient, with cancellations \(g_i\). Use the unreduced variables \(a_i=u_i\prod_{j<i}g_j\), \(b_i=v_i\prod_{j<i}g_j\). They satisfy (3), the strict gap bounds, oddness and \(a_i<b_i\). Then \(d_i\ge3\), so \((i+2)a_i<2b_i\) by induction. For \(i\ge32\) we obtain \(b_{i+1}\ge16b_i\), while \(L_{i+1}^3=8L_i^3\). Thus the size bound holds from a sufficiently late multiple of eight and persists when we restart there, as the new cap cannot exceed the old. With an eventual ceiling of 16 the prior kernel-checked [forced word](refs/main-odd/repo-latest/lean/forced_word.lean) supplies (3) directly with \(a\) equal to the eight-cycle. Restarting at a multiple of eight preserves the phases. For the fixed word each adjacent pair is coprime, so (3) also gives \(\gcd(a_i,b_i)=1\). This verifies the full legal intersection conditions. The size threshold discards only a finite prefix for the existential statements.

For the finite denominator exclusion, if \(qZ_i\in\mathbb Z\) with \(0<q\le L_i\), (2) forces \(Z_i=Y_i\). Now \(2a_i Z_{i+1}=Y_i^2\) is integral and \(2a_i\le L_{i+1}\), so the same argument repeats. Consequently \(K_i=K_{i+1}=0\). This makes both \(a_{i+1}\) and \(a_{i+2}\) even, contrary to \(a_{i+1}\mid b_{i+1}+a_{i+2}\). \(\square\)

### 1.1. One real parameter suffices even when the word varies

There is an equivalent test using only \(t\) and a finite search over initial symbols \(k\le\lfloor t\rfloor\). Start with \(a_0=k,Q_0=1\) and compute in order
\[
 Y_i=\left\lfloor\frac{t^{2^i}}{Q_i}+\frac12\right\rfloor,\qquad
 a_{i+1}=2a_i-(Y_i\bmod 2a_i),\qquad
 Q_{i+1}=2a_iQ_i^2,\qquad b_i=\left\lfloor\frac{Y_i-a_{i+1}}2\right\rfloor.
\]
Reject if \(a_i\le0\), \(a_{i+1}\ge2a_i\), or \(Y_i<a_{i+1}\). Check the size, parity, divisibility and inequality of (1) at these computed integers. In Lean the subtraction in the last formula truncates at zero, so a negative difference fails the size bound automatically. For the fixed eight-cycle use \(a_i\) as prescribed and just round \(Y_i\) and compute \(b_i\).

Indeed (2) determines \(Y_i\) by rounding. From (3), \(2a_i\mid Y_i+a_{i+1}\), which together with \(0<a_{i+1}<2a_i\) uniquely determines the next symbol. Finally \(a_0\le\lfloor t\rfloor\) follows already from (2) and \(b_0\ge128a_0^3\). Thus a failure of the unrestricted conjecture requires one real parameter passing this explicit test for some initial symbol in its finite search. No hypothetical infinite word needs to be supplied. All of this equivalence is checked in [IntersectionDecode.lean](proofs/IntersectionDecode.lean).

## 2. Any passing parameter is transcendental

**Theorem 2 (paper proof).** For every word in §1, any \(t\) passing (1) is transcendental over \(\mathbb Q\). This applies to nonperiodic words and arbitrary cancellations. The proof uses varying auxiliary polynomials, a resultant comparison and distinct critical values of the finite compositions.

Throughout this proof fix a passing word and parameter. A bound \(\exp(O_r(i+1))\) allows constants depending on \(r\), the fixed word and the parameter. Bounds for the height of rational coefficients mean bounds for the maximum of the absolute numerator and positive denominator separately. All polynomial degrees in such estimates are fixed before letting \(i\) grow.

### 2.1. Heights and the two maps

Set \(F_i(X)=X(X+a_{i+1})/a_i\). For a block of length \(r\), write \(m=2^r\), \(P_{i,r}=F_{i+r-1}\circ\cdots\circ F_i\), and
\[
 C_{i,r}=\prod_{h=0}^{r-1}(2a_{i+h})^{2^{r-1-h}},\qquad
 R_{i,r}(Z)=Z^m/C_{i,r}.
\]
Then \((Z_{i+r},b_{i+r})=(R_{i,r}(Z_i),P_{i,r}(b_i))\). For fixed \(r\) the coefficient heights of these maps are \(\exp(O_r(i+1))\), by a bounded number of operations on integers \(a_{i+h}\le2^{i+h}a_0\).

The product formula for \(Q_i\) gives
\[
 Q_i^{1/2^i}\le\prod_{h\ge0}(2^{h+1}a_0)^{1/2^{h+1}}=4a_0.
\]
By (2) and the lower bound for \(b_0\), \(t>4a_0\). Therefore
\[
 \exp(c2^i)\le Z_i\le\exp(C2^i),\qquad b_i\sim Z_i/2,           \tag{4}
\]
for fixed positive \(c,C\). In particular both coordinates outgrow all coefficient heights above.

### 2.2. Auxiliary curves if the parameter is algebraic

Assume \(t\) is algebraic. We first show there is a fixed \(N\) such that for every sufficiently large \(i\) there exists an irreducible \(A_i(Z,X)\in\mathbb Q[Z,X]\), of degree at most \(N\) in each variable, involving both variables, with integral coefficients of size \(\exp(O_N(i+1))\), and
\[
                         A_i(Z_i,b_i)=0.                         \tag{5}
\]

Fix a positive integer \(N\) for now. Take \(r\) so that \(m=2^r>N^2+2N\). The polynomial \(G_i=2C_{i,r}P_{i,r}\) has leading coefficient \(2^m\). Since \(G_i(b_i)=2C_{i,r}b_{i+r}\), (2) gives
\[
                    |G_i(b_i)-Z_i^m|\le\exp(O_r(i+1)).
\]
Form a finite Laurent polynomial
\[
 S_i(Z)=Z/2+s_0+s_1 Z^{-1}+\cdots+s_{m-2}Z^{2-m}
\]
such that \(G_i(S_i(Z))-Z^m\) contains only powers of exponent at most zero. Solve successively for the coefficient of \(Z^{m-1-j}\) by choosing \(s_j\). Its multiplier is \(2m\). Every coefficient is rational of height \(\exp(O_r(i+1))\). On the interval between \(b_i\) and \(S_i(Z_i)\) the derivative of \(G_i\) is bounded below by a positive constant times \(Z_i^{m-1}\) for large \(i\). Indeed both endpoints are asymptotic to \(Z_i/2\), and (4) dominates all lower coefficients. The mean value theorem gives
\[
 |b_i-S_i(Z_i)|\le\exp(O_r(i+1)) Z_i^{1-m}.                     \tag{6}
\]

Choose a nonzero polynomial \(H_i(Z,X)\) of degree at most \(N\) in each variable, killing the powers of \(Z\) from \(2N\) down to \(1-N^2\) in \(H_i(Z,S_i(Z))\). This is \((N+1)^2-1\) homogeneous rational equations on \((N+1)^2\) unknowns. Clearing denominators and using minors of a maximal rank subsystem gives integral coefficients of size \(\exp(O_N(i+1))\). By (6) the substitution error is at most \(\exp(O_N(i+1))Z_i^{2N-m}\). Thus
\[
                   |H_i(Z_i,b_i)|\le\exp(O_N(i+1))Z_i^{-N^2}.     \tag{7}
\]

For the opposite inequality, choose an integer \(e\ge1\) with \(et\) an algebraic integer. Then \(D_i=e^{2^i}Q_i\) clears \(Z_i\) to an algebraic integer. The numbers \(D_i,b_i\) and all conjugates of \(Z_i\) are bounded in absolute value by \(\exp(C_1 2^i)\) with \(C_1\) independent of \(N\). If \(H_i(Z_i,b_i)\ne0\), the absolute norm of \(D_i^N H_i(Z_i,b_i)\) in \(\mathbb Q(t)\) is at least one. Bounding its other conjugates by the preceding estimates yields
\[
                 |H_i(Z_i,b_i)|\ge\exp(-C_2 N2^i-O_N(i+1))
\]
with \(C_2\) independent of \(N\). Choose \(N\) so that \(cN^2>C_2N\). Comparing with (7) forces zero at every sufficiently large \(i\).

Choose a primitive irreducible factor \(A_i\) vanishing there. Its coefficients retain the bound \(\exp(O_N(i+1))\). To check this, substitute \(Z=s,X=s^{N+1}\), which keeps all coefficients separate for bidegrees at most \((N,N)\). By Gauss's lemma the specialized integral factor divides the specialized integral polynomial. Its leading coefficient is bounded by that of the polynomial in absolute value, and all its roots are bounded by the elementary root bound for the polynomial. Expanding the factor gives the claim. The same root bound and (4) exclude a factor in only one variable. This proves (5).

### 2.3. Propagating the curves

Fix a block length \(l\) and abbreviate \(A=A_i,\ B=A_{i+l},\ R=R_{i,l},\ P=P_{i,l}\). For every sufficiently large \(i\),
\[
                B(R(Z),P(X))=A(Z,X)U(Z,X)                       \tag{8}
\]
for some rational polynomial \(U\). Otherwise the resultant in \(Z\) of \(A\) and the left side is nonzero, by irreducibility, primitivity over \(\mathbb Q[X]\) and Gauss's lemma. By (5) it vanishes at \(X=b_i\). Its degree is bounded in terms of \(N,l\), and its coefficient heights are \(\exp(O_{N,l}(i+1))\) by the determinant formula. Clearing denominators and applying the root bound contradicts (4). The block length is fixed independently of \(i\) here.

### 2.4. The critical-value count

Every such \(P\) has at least \(l\) distinct finite critical values. To see this on an unreduced path, set \(G_j=\gcd(a_j,b_j)\), \(u_j=a_j/G_j\), \(v_j=b_j/G_j\). By (3), \(G_j\mid G_{j+1}\). Put \(g_j=G_{j+1}/G_j\) and \(r_j=g_j u_{j+1}\). Then \(u_jd_j=v_j+r_j\), so \(\gcd(u_j,r_j)=1\). Also \(u_j>1\), since \(u_j=1\) would force \(r_j=1\) and the odd numbers \(d_j,v_j\) would differ by one. The coordinate changes \(X=G_j x\) give the reduced maps
\[
 x\longmapsto x(x+r_j)/(u_jg_j).
\]
Their pushed critical values are distinct by [the prior Lean lemma](refs/main-odd/proofs/IntersectionCritical.lean), `OddGreedy.Critical.distinct_critical_images`. In brief, a prime dividing \(u_j\) gives the critical value at stage \(j\) valuation strictly below \(-v_p(4)\). Each next map sends a negative valuation \(v\) to \(2v-v_p(u_kg_k)\), staying strictly below its own critical value. Distinct ordered valuations of this kind remain distinct. Undoing the coordinate changes multiplies all final values by one common nonzero scalar. Each value belongs to a critical point of \(P\), since the preceding polynomial maps are surjective over \(\mathbb C\).

Equation (8) gives an incompatible upper bound. For all but at most \(2N^2+2N\) values \(x\in\mathbb C\) there exists \(z\ne0\) with \(A(z,x)=0\) and \(A_X(z,x)\ne0\). The exceptions are contained in the zeros of the leading and constant coefficients in \(Z\) and of \(\operatorname{Res}_Z(A,A_X)\). These are nonzero polynomials, using irreducibility in characteristic zero and positive degree in each variable. The degree of the resultant is at most \(2N^2\).

Take one critical input \(x\) for each of the \(l\) distinct critical values. At a nonexceptional input, differentiate (8) with respect to \(X\) and evaluate at \((z,x)\). As \(P'(x)=0\), this gives \(U(z,x)=0\). Differentiation with respect to \(Z\) then gives \(B_Z(R(z),P(x))=0\) since \(R'(z)\ne0\). Also \(B(R(z),P(x))=0\). Thus \(P(x)\) is a root of the nonzero polynomial \(\operatorname{Res}_Z(B,B_Z)\), of degree at most \(2N^2\). Altogether \(l\le4N^2+2N\). Choosing \(l=4N^2+2N+1\) contradicts (8) and proves Theorem 2. \(\square\)

**Scope of the Lean check.** [IntersectionBranch.lean](proofs/IntersectionBranch.lean), theorem `OddGreedy.PowerTest.Branch.bound`, works with the actual composition of reduced quadratics over \(\mathbb C\). It proves that every pushed value in the prior list is attained at a zero of the derivative, then checks the two differentiations of (8) and the finite count. The hypotheses supply the identity, separate differentiability, a nonzero univariate polynomial \(E\) whose nonroots give regular nonzero input fibers, and a nonzero univariate polynomial \(F\) vanishing at output branch values. The conclusion is \(l\le\deg E+\deg F\). In the paper proof take \(E\) to be the product of the three input polynomials and \(F\) the output resultant. Substituting the nonzero coordinate scalings at the two ends of the block into the curves and into \(E,F\) preserves the degree bounds and the regularity tests. The construction, nonvanishing and degrees of these polynomials, the height argument and the reduction to the scaled maps remain paper arguments.

## 3. Boundary of the result

The fixed-word test (1) concerns an ordinary integer following every phase. It preserves the odd-choice and divisibility conditions that integral returns alone can miss. Algebraicity of the new real parameter does not follow from integrality of an initial denominator. Theorem 2 therefore leaves the existence of a transcendental witness open.

The phase-1 split and the outside-prime estimates from [the earlier study](refs/main-odd/R2_GLOBAL.md) are compatible with (3). The outside primes come from return differences, so they cannot be assigned to the choices to charge a cancellation budget. The count \(9N\) over \(8N\) steps is a lower bound on support for a suitable late start. It does not give the upper bound that budget arguments require. Likewise the support classification in [R3_INTERSECTION.md](refs/main-odd/R3_INTERSECTION.md) concerns restricted numerator prime sets, while the eight-cycle uses precisely \(2,11,13\), with no factor 3. Neither count rules out a single integer in the intersection.
