# Round 2 · What the height and the inverse search force

**Open.** No unrestricted proof or counterexample to `Erdos282.erdos_282` was obtained. The most restrictive new conditions here are a classification of projective gap rules, an obstruction to reversible generation of the choices, and a reduction of irreducible rational surface dynamics to polynomial numerators. The first has a Lean proof. The latter two have paper proofs, with a finite degree test checked in Lean.

## 1. Exact setting and proof boundary

Take any hypothetical failure of the pinned distinct-unused recursion. Start at the remainder after \(m+1\) choices for any \(m\ge6\). The fresh tail consists of positive reduced \(a_i/b_i\), odd choices \(d_i\) and cancellations \(g_i\) with
\[
 a_i d_i=b_i+g_i a_{i+1},\qquad b_i d_i=g_i b_{i+1},
 \qquad s_i=d_i-b_i/a_i=g_i a_{i+1}/a_i\in(0,2).
\]
The gap is in lowest terms. Write \(G_n=\prod_{i<n}g_i\) and \(T_i=G_i a_i\). Then \(T_{i+1}=s_iT_i\) and \(T_i\) are positive integers of alternating parity. The label recursion is \(d_{i+1}=d_i^2/s_i-d_i+s_{i+1}\).

[AuditR2.lean](proofs/AuditR2.lean) extracts this trace from the upstream definition. [UpstreamR2.lean](proofs/UpstreamR2.lean) reads each label from consecutive actual remainders, using one on a pair of zero remainders. No proof of the open theorem is invoked.

| Lean module | Scope of the checked results |
|---|---|
| [AuditR2](proofs/AuditR2.lean) | Upstream trace, periodicity equivalence, parity and period restrictions, classification of integer second-order recurrences, necessary two-cycle conditions |
| [MobiusR2](proofs/MobiusR2.lean) | Integrality of rational recurrence coefficients, bounded cyclic cross-ratio test, full fractional-linear gap classification |
| [AuditLocalR2](proofs/AuditLocalR2.lean) | Separation at one prime, obstruction for all strides and offsets, finite-state and integer polynomial exclusions in period two |
| [UpstreamR2](proofs/UpstreamR2.lean) | Conditional equivalence between eventual zero and a sampled residue condition for projective gap laws |
| [AuditSymbolR2](proofs/AuditSymbolR2.lean) | Jacobi symbol transport and divisibility by eight for returns under square cancellations |
| [HeightR2](proofs/HeightR2.lean) | Adaptive stopping equivalence on fixed intervals for rational weights, truncation inequalities for prime powers |
| [BudgetR2](proofs/BudgetR2.lean) | Weighted and support bounds on the trace, explicit horizon cutoff, three sufficient conditions for the upstream conclusion |
| [InverseR2](proofs/InverseR2.lean) | Block evaluation and degree, finite obstruction to reverse equations under explicit coefficient bounds |

The other theorems below are paper arguments unless marked as computational. The [verification log](verify_r2.log) separates the Lean rebuild from exact Python calculations. No finite experiment is used as proof of an infinite trajectory.

## 2. Sharp height bounds and a termination criterion

Without normalization there is no invariant best contraction factor. Taking powers changes the rate. Fix the numerator exponent to one and permit arbitrary positive denominator weights \(H=a/W(b)\). On the fresh \(0<x<1/2\) region, the infimum over \(W\) of the worst \(k\)-step ratio has the following values.

| \(k\) | Sharp block factor \(C_k\) | An extremal word approached at the boundary |
|---:|---:|---|
| 1 | \(2/5\) | 5 |
| 2 | \(1/15\) | 3, 9 or 5, 9 |
| 3 | \(6/1645\) | 3, 9, 35 |
| 4 | \(15/1197773\) | 3, 9, 35, 581 |

For \(k\ge2\) continue the word starting with \(3,9\) by \(d\mapsto(d^2-2d+7)/2\). If \(S\) is the sum of its unit fractions and \(d\) the last label then \(C_k=(1+d(d-2)S/2)^{-1}\). The sharp adaptive rate per step for a stop by \(k\) is \(C_k^{1/k}\). The key observation is that a perturbation can force **all** intermediate reduced denominators to be the same, regardless of the weights. The remaining real interval optimization is in [the height report](height2/REPORT.md). The optima are attained by \(W(b)=b\), so rapid shrinkage still permits an infinite descent towards zero.

If \(W(bp)\le\lambda W(b)\) at every sufficiently large new prime \(p\), the optimal tail rate becomes \(2/\lambda\). The lower bound survives a multiplicative correction between constant multiples of any fixed power of \(\log b\). It even allows adaptive horizons bounded by \(\log_2\log b-\Delta(b)\) with \(\Delta(b)\to\infty\). Long words of distinct primes give nearly maximal numerator growth while keeping the starting and subsequent log denominators comparable. Different lengths can require different starts. This obstruction does not cover arbitrary vector rankings.

**Verified budget.** Write \(W_L(t)=\prod_{p^e\parallel t}\min(p^e,L)\), \(\omega(t)=\#\{p:p\mid t\}\) for distinct primes, and \(M_n=\sum_{i<n}\omega(d_i)\). For any positive integer \(L\) and positive horizon \(n\), `OddBudget.weighted` proves the following strict inequality on a surviving trace.
\[
  2 W_L(b_0)\prod_{i<n}W_L(d_i)<2^n a_0 W_L(b_n).
\]
Indeed \(b_{i+1}\mid\operatorname{lcm}(b_i,d_i)\), and the truncated product transfers with cost at most \(g_i\). Multiply and use \(G_na_n<2^na_0\) with \(a_n\ge2\). A single failed test suffices for termination by `terminate_of_budget`. At \(L=3\) this gives \(3^{M_n}<2^n a_0\,3^{\omega(b_n)}\).

**Explicit cutoff.** For any natural \(r,s,C\) with \(s>0\) and \(2^s<3^r\), Lean proves
\[
 r n+s\omega(b_n)\le s M_n+C
 \quad\Longrightarrow\quad n< 2^s a_0^s 3^C
\]
on every positive horizon of an infinite run. The proof raises the preceding bound to power \(s\) and uses a linear lower bound for \((3^r/2^s)^n\). This gives `terminate_of_support` on arbitrarily late positive horizons. Taking \(r=2,s=3\) yields `terminate_of_two_primes`. If every late choice leading to another positive remainder has at least two distinct prime divisors and \(3\omega(b_n)\le4n+C\) at arbitrarily late horizons, the upstream remainder is eventually zero. There is no numerator ceiling, no bound on cancellations and no fixed prime set.

**Cofactors.** Removing the largest full prime power from \(d_i\) leaves \(h_i\). For \(d_i\ge L^2\), \(W_L(d_i)\ge L\min(h_i,L)\). The [cofactor argument](height2/REPORT.md#4-a-cofactor-constraint-with-no-restrictions-on-rises-or-cancellations) shows that if \(\omega(b_n)\le n+o(n)\) along a subsequence then at least \(1-\log_3 2-o(1)\) of the choices through those cuts must be prime powers. Only \(o(n)\) choices with all factors exceeding \(n\) can have two distinct prime factors there. The [other run's purity statement](../wsl-20261219-odd-max/R2_PURITY.md) concerns survival through a moving cutoff. It does not imply permanent survival or the upper bound on \(\omega(b_n)\) used here.


## 3. Periodicity and the remaining two-cycle

Periodic gaps with unbounded reduced numerators are impossible. The exact denominator of \(s_i\) is \(a_i\). In fact [the audit](audit2/REPORT.md) proves that a specified period of the gaps is equivalent to the same period of the pair \((a_i,g_i)\). Every period is even, and across a period \(2m\) the cancellation product is \((-1)^m\bmod4\).

**Square cancellations.** If every \(g_i\) on the tail is a square, the Jacobi symbol \(\left(\frac{a_{i+1}/2}{a_i}\right)\) at odd \(a_i\) changes sign after four steps. Hence any repeated odd-to-even numerator pair returns after a multiple of eight steps. [AuditSymbolR2.lean](proofs/AuditSymbolR2.lean) allows arbitrary square cancellations, even on a nonperiodic trajectory. The word \((8,11,16,13,16,11,8,13)\) with cancellations one meets this restriction. A single ordinary integer following it forever has not been established.

**Möbius gaps.** Suppose \(s_{i+1}=(A s_i+B)/(C s_i+D)\) on the tail with nonzero determinant and no poles. Then \(s_i s_{i+1}=3\) for every step there. When \(D=0\), the unreduced numerators obey a second-order recurrence whose coefficients are forced to be integers. When \(D\ne0\), \(a_{i+1}\mid D\) gives a finite orbit. A cross-ratio on a cycle longer than two would be an integer strictly between zero and four and simultaneously divisible by four. [Proof and extension to rational gap functions](dynamics2/REPORT.md).

**A finite-state exclusion even after sampling.** For the surviving product-three case, every positive stride \(q\) has a fixed modulus \(M\) for which every sampled progression \(d_{r+qj}\bmod M\) fails eventual periodicity, simultaneously for all offsets \(r\). The ingredients are a prime \(p>3\) dividing a numerator and the exact secant multiplier of the label update. Agreement on \(k\) consecutive visits to one phase costs at least \(k\) digits at \(p\). The result excludes every integral polynomial generator of the sampled choices in any fixed finite dimension. It excludes a [Round 1 certificate](proofs/Certificate.lean) with this gap law, since integer polynomial updates and outputs on finitely many phases give finite-state residue machines at every modulus. It leaves rational-coefficient division at bad primes available.

**Direct disproof attempt.** Write the successive reduced numerators and cancellations as \(A\xrightarrow{1} C\xrightarrow{3} A\). The exact local conditions are
\[
  \gcd(A,C)=1,\quad 3A<2C<4A,\quad AC\equiv2\pmod4,\quad
  p\mid K=AC/2\ \Longrightarrow\ p\equiv1\pmod3
\]
for \(A,C\ge2\) and prime \(p\). They suffice for starts surviving arbitrarily many cycles. With the initial odd choice \(d_0\ge5\), starting denominator \(Ad_0-C\), and a final specified raw gap after \(n\) cycles, there are exactly \(2\cdot 2^{n\omega(K)}\) classes modulo \(6K^n\). At each prime dividing \(K\) either square root of \(-3\) can be prescribed independently at every expanding phase. Each word gives exactly one residue by the [inverse branch proof](dynamics2/REPORT.md#3-which-two-cycles-survive-all-finite-local-tests).

For the first pair \((26,43)\), the [exact search](dynamics2/check.log) minimizes over 134,217,728 such classes at thirteen cycles. It gives the smallest starting denominator \(538200939041824084138448535663\). The calculation works by combining two sorted lists of residue contributions without iterating over all integers up to this bound. The minimum is nondecreasing with the requested length. Boundedness of that sequence would be equivalent to a counterexample for the pair. Neither stabilization nor divergence has been proved.

## 4. Beyond polynomial machines

The [inverse report](inverse2/REPORT.md) uses the height disparity between gaps and labels. At an ultrafilter of end times \(t\), put all rational sequences of logarithmic height \(o(2^t)\) and all complex constants in the base field \(B\). Every fixed-offset label \(x_j=d_{t+j}\) is transcendental over \(B\), by clearing coefficients in a finite rational basis and the integer root bound. Since the gaps belong to \(B\), the previous \(q\)-th label has degree exactly \(2^q\) over \(B(x_0)\).

* A finite reverse equation using only labels at least \(q\) steps later needs degree at least \(2^q\) in the unknown under the stated small-coefficient and nondegeneracy conditions. [Lean](proofs/InverseR2.lean) checks the finite degree argument with explicit hypotheses.
* Even with arbitrary switching, a finite-dimensional rationally reversible machine with bounded formula complexity and the allowed constants and small parameters cannot output every \(q\)-th label. The end state would contain an unbounded tower of algebraic extensions in a finitely generated field. The proof also excludes reverse updates with degree uniformly below \(2^q\). Unrestricted irreversible switching remains possible.
* For a fixed rational map on a stabilized component cycle of period \(p\) outputting every \(q\)-th label, the dominant return's field degree must be divisible by \(2^{pq}\). The generic inverse groups have the full binary tree group of depth \(pqn-O(1)\) as a section at the \(n\)-fold return. The argument uses [Round 1 critical values and monodromy](inverse/REPORT.md). This rules out isogeny constructions and other inverse groups of bounded derived length.
* For forward machines with finitely many rational branches and all labels observed, a bounded window of labels recovers the gap by finitely many rational formulas with polynomial zero tests. This is a paper result. It provides no mechanism that can ensure all future labels are odd integers.

**Irreducible curves and surfaces.** [The surface reduction](dynamics2/SURFACES.md) uses that recovery result. If all labels are generated by a rational map with irreducible stabilized orbit closure of dimension at most two, the gap field has transcendence degree one. Passing to a smooth curve over the rationals reduces the motion to a Möbius transformation on a hidden parameter. For a gap written as the quotient of two binary forms, divisibility \(a_{i+1}\mid r_i\) forces these forms to telescope. Integrality, parity and the strict bound \(T_{i+1}<2T_i\) eliminate distinct eigenvalues. The remaining translation forces eventual \(g_i=1\) and \(a_i=P(i)\), with \(P\) a rational polynomial of degree at least two with no rational root. Conversely an actual trajectory with those numerators has a two-dimensional irreducible rational presentation. The argument cannot assume this presentation of an arbitrary greedy orbit.

For a quadratic \(P(n)=an^2+bn+c\), congruences at the two steps before a root modulo a prime imply that \((b^2-4ac)/a^2\) belongs to a finite set. The proof uses [Chebotarev](https://math.mit.edu/classes/18.785/2019fa/LectureNotes28.pdf#page=6) and [Faltings](https://math.mit.edu/classes/18.782/2023sp/Lecture1Slides.pdf#page=11) on two explicit genus-two curves. The [symbolic check](dynamics2/curves.log) verifies the elimination identities, squarefreeness and the example excluding \(17/16\). The proof gives no effective list of all the rational points or shifts.

## 5. What is still missing

The worst-case heights are compatible with arbitrarily many fresh prime choices. The repeated local patterns admit mutually compatible residues in every finite quotient. A single ordinary starting integer must meet all those conditions simultaneously. No evidence here establishes that this happens, or that an arbitrary infinite trajectory must fit one of the algebraic classes above. Those are the two outstanding gaps between the partial results and the upstream target.

