# Projective rules and the exact two-cycle search

The classification concerns a hypothetical infinite odd greedy trajectory on its fresh tail. The inverse construction below works to arbitrary finite depth. The ordinary integer intersection is open.

## 1. A complete one-step Möbius classification

Let \(s_i=d_i-b_i/a_i\) be the gap for reduced remainder \(a_i/b_i\) and odd choice \(d_i\). Put \(r_i=g_i a_{i+1}=a_i d_i-b_i\), where \(g_i\) is the full cancellation. Suppose for every sufficiently late \(i\),
\[
       s_{i+1}=\frac{A s_i+B}{C s_i+D},\qquad AD-BC\ne0,
\]
with no poles. We can clear rational coefficients to integers. **Then necessarily \(s_{i+1}s_i=3\)**. Conversely this product law is itself a Möbius rule. It gives exact period two, since adjacent gaps have different reduced denominators. This result does not imply that any such infinite trajectory exists.

[MobiusR2.lean](../proofs/MobiusR2.lean) proves the forward assertion in `OddProjective.projective`.

* For \(D=0\) write \(s_{i+1}=x+y/s_i\). With \(T_i=(\prod_{j<i}g_j)a_i\) we get \(T_{i+2}=xT_{i+1}+yT_i\). Put \(D_i=T_i T_{i+2}-T_{i+1}^2\), odd by alternating parity. Since \(D_{i+1}=-yD_i\), every power of \(-y\) multiplied by the same nonzero integer is integral. Hence \(y\) is integral. For \(U_i=T_0T_{i+1}-T_1T_i\) the same second-order recurrence holds with \(U_0=0\), \(U_1=D_0\). By induction \(x^k U_i\) is integral for every \(k,i\), using \(xU_{i+1}=U_{i+2}-yU_i\). So \(x\) is integral too. The [integer recurrence theorem](../audit2/REPORT.md) forces \((x,y)=(0,3)\). Its exclusion of the arithmetic progression uses primes of the actual odd choices.
* For \(D\ne0\), the reduced denominator \(a_{i+1}\) divides \(Cr_i+Da_i\). It divides \(r_i\) and is coprime to \(a_i\), hence divides \(D\). Thus after the first step only finitely many gaps can occur. The rule is injective where defined, so the whole sequence is periodic.
* Assume that no gap repeats two steps later. The cross-ratio
  \[
  K=\frac{(s_{i+2}-s_i)(s_{i+3}-s_{i+1})}
           {(s_{i+1}-s_i)(s_{i+3}-s_{i+2})}
    =\frac{(A+D)^2}{AD-BC}
  \]
  is constant and nonzero. Take \(u_i=1/(s_{i+1}-s_i)\) and \(v_i=u_{i+1}-u_i\). Then
  \((u_i+u_{i+1})(u_{i+1}+u_{i+2})=K u_{i+1}^2\).
  Subtract adjacent equations and cancel the common nonzero sum. This gives \(v_{i+2}+v_i=(K-2)v_{i+1}\).
  The periodic sequence \(v\) cannot be identically zero since then \(s\) would be a nonconstant arithmetic progression. Scale all \(v_i\) to integers. The recurrence shows by induction that every power of \(K-2\) times each scaled term is integral, using periodicity at the left edge. Thus \(K-2\) is an integer. At a maximum of \(|v_i|\) its absolute value is at most two. Equality \(K=4\) would make \(v\) an arithmetic progression, hence constant, then zero by periodicity of \(u\).
* Consequently \(K\in\{1,2,3\}\). Clearing denominators with \(s_i=T_{i+1}/T_i\) makes both two-step difference numerators even and both adjacent difference numerators odd. It follows that \(4\mid K\), impossible. Two-step repetition propagates in both directions by injectivity, and the [period-two theorem](../proofs/AuditR2.lean) forces the stated product.

This also classifies complex-coefficient Möbius dynamics. If three distinct rational gaps occur, the three distinct rational images determine the transformation over the rationals. With at most two distinct gaps, alternation already gives period two. The complex-coefficient observation is a paper corollary.

For a general fixed rational function over \(\mathbb Q\) of one gap, every infinite trajectory following the rule has eventually periodic gaps. In degree at least two, \(h(R(s))=(\deg R)h(s)+O_R(1)\) forces either bounded height or exponential height, whereas \(h(s_i)=O(i+1)\). The homogeneous-form proof of the height estimate is in [the surface argument](SURFACES.md). A constant rule contradicts alternation. On a finite set, higher degree alone cannot bound the period as interpolation allows arbitrary cyclic permutations of distinct rational gaps.

## 2. The exact upstream statement obtained

[UpstreamR2.lean](../proofs/UpstreamR2.lean) defines the label directly from the absolute reduced remainders of the upstream function at indices \(m+i,m+i+1\), as the denominator of their difference. After termination this convention gives one. On an infinite trace it is exactly the odd choice by `label_eq`. For \(m\ge6\), the law is imposed only where the three relevant remainder numerators are positive.

Under the upstream input hypotheses and that law, `OddProjective.termination_iff` proves equivalence of eventual zero with the following condition.

> There exists a positive stride \(q\) such that for every positive modulus \(M\), some offset \(r\) gives eventually periodic residues \(d_{r+qj}\bmod M\).

The offset, onset and period may all depend on \(M\). The converse direction uses `no_sampled_period` from [AuditLocalR2.lean](../proofs/AuditLocalR2.lean). Thus even a finite-state model for one sampled progression at each modulus suffices for termination in this class. No such model is asserted for arbitrary integers under rational division. Finite range of the gaps alone gives no such implication.

## 3. Which two-cycles survive all finite local tests?

Here and below use \(A,C\) for **numerators**, independently of the matrix above. Shift to a step with cancellation one. A putative period-two orbit has the form
\[
          A\xrightarrow{\,1\,} C\xrightarrow{\,3\,} A.
\]
Indeed the paired cancellation product is three. The following conditions are necessary, and they suffice for ordinary starts of every finite length.
\[
  A,C\ge2,\quad \gcd(A,C)=1,\quad 3A<2C<4A,\quad AC\equiv2\pmod4,
  \quad p\mid AC/2\ \Longrightarrow\ p\equiv1\pmod3
\]
where \(p\) ranges over primes. Necessity follows from the gap bounds, the [period-two divisibilities](../audit2/REPORT.md), and the fact that \(-3\) is a quadratic residue at a prime \(p>3\) exactly when \(\mathbb F_p^\times\) has an element of order three. Indeed the polynomial \(X^2+X+1\) has discriminant \(-3\).

**Exact count.** Put \(K=AC/2\). For \(n\ge1\) require \(n\) complete cycles and the raw gap \(C/A\) at time \(2n\). Among odd \(d_0\ge5\) with starting remainder \(A/(A d_0-C)\), the valid labels form exactly
\[
                   2\cdot 2^{n\omega(K)}
         \quad\text{classes modulo}\quad 6 K^n.
\]
This is a paper theorem. The extra raw gap means that \(d_{2n}\) too must be an odd integer. No terminal cancellation is specified.

**Proof.** At each phase define \(b_i=a_i d_i-g_i a_{i+1}\). The two successive maps on labels are
\[
       F(X)=\frac A C(X^2+3)-X,\qquad
       H(X)=\frac C{3A}(X^2+3)-X .
\]
These are equivalent to \(g_i b_{i+1}=b_i d_i\). It suffices to obtain odd integral labels through \(2n\). Then the displayed \(b_i\) are odd and coprime to \(a_i\) since \(A,C\) are coprime and both prime to three. The exact cancellations follow. The initial reciprocal exceeds two. The identities with \(0<s_i<2\) force greedy choices, and each next reciprocal exceeds the preceding choice. Thus these give actual fresh odd-greedy starts.

At two, \(v_2(d^2+3)=2\) for odd \(d\), so both maps preserve oddness. At three the first map is integral, and \(3\mid b_1=b_0d_0\) is necessary and sufficient for the second map to be integral. This leaves the two residues \(d_0=0,C/A\bmod3\). From then on the odd-phase denominator \(b_1\) and label \(d_1=(b_1+3A)/C\) are multiples of three locally. The next denominator \(b_2=b_1d_1/3\) is also a multiple of three and the condition persists. All primes outside \(6K\) incur no divisions.

Fix \(m=p^e\parallel K\). Exactly one of \(F,H\) has coefficient of \(X^2+3\) of valuation \(-e\), and the other has valuation \(e\). The expanding map is integral on precisely two classes \(X\equiv\rho\bmod m\), the roots of \(X^2+3\). Each root modulo \(p\) is simple and lifts uniquely at each power by the linear congruence for the next digit. On either class the map is a bijection to \(\mathbb Z_p\) multiplying distances by \(p^e\). In fact substitute \(X=\rho+mZ\). The resulting polynomial in \(Z\) has unit linear term and quadratic term divisible by \(p\), so its secants are units. It permutes every finite quotient. The other map acts bijectively on \(\mathbb Z_p\) with unit secants by the same argument.

Over a full cycle either prescribed root choice at the expanding phase therefore cuts out one ball of radius \(p^{-e}\) at the start, mapped bijectively onto \(\mathbb Z_p\) with distance multiplier \(p^e\). Induction gives exactly one residue modulo \(m^n\) for each binary word of length \(n\). Different words are disjoint. Taking the independent product at every prime and combining with the two residues modulo six proves the count.

**An equivalent remaining question.** For each eligible pair let \(L_n(A,C)\) be the least valid \(d_0\ge5\). The sequence is nondecreasing. A period-two counterexample for this pair exists if and only if \(L_n\) is bounded, or equivalently eventually constant. An infinite assignment of local signs at the primes always exists. It gives a compatible profinite residue, which need not be an ordinary positive integer. The full code also shows that the infinite set has measure zero, since \(2^{\omega(K)}<K\). This gives no lower bound tending to infinity for \(L_n\).

## 4. Searches using both directions of the maps

[check.py](check.py) builds this inverse tree with exact integers. For each parent it evaluates the target residue on consecutive lifts to determine the affine bijection of the next digit modulo \(m\). This is valid because the scaled maps above have quadratic coefficients divisible by \(m\), including after substitution into a restricted input ball. Equivalently the unit secant modulo \(m\) of the normalized expanding branch is constant on each fixed root class, and the other branch has secant \(-1\bmod m\). The code also checks both returned children by direct modular iteration.

For the first three pairs the odd support consists of two primes. Compute each prime's contribution to the initial label by Chinese remaindering. To minimize a sum of two independently chosen contributions modulo \(6K^n\), subtract five, sort the second list, and test the first entry at or above the wraparound point for each entry of the first list, cycling to the least entry if needed. Then restore five. Try both residues at three. This computes the true minimum with lists of size \(2^n\) even when there are \(2\cdot4^n\) classes.

| \(A,C\) | Cycles | Smallest label | Smallest starting denominator |
|---|---:|---:|---:|
| 26, 43 | 1 | 357 | 9239 |
| 26, 43 | 6 | 11836390363727 | 307746149456859 |
| 26, 43 | 13 | 20700036116993234005324943681 | 538200939041824084138448535663 |
| 26, 49 | 6 | 11748401185463 | 305458430821989 |
| 37, 62 | 6 | 252216516242825 | 9332011100984463 |

The [log](check.log) includes every intermediate minimum. For each pair an independent ordinary greedy computation checks every class of the first cycle and the minimizing starts through six cycles. Longer runs use the exact modular proof and computation. No asymptotic conclusion is drawn from the numerical sizes.

