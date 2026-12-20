# Independent checks and obstructions for repeated gaps

**Status.** No proof or disproof of the unrestricted upstream theorem. The ordinary integer question for the eight-cycle remains open. An arbitrarily long legal prefix can have a different initial denominator at each depth.

## Scope of the inputs

* The separate [upstream restrictions](../../wsl-20261219-odd-max/proofs/UpstreamSource.lean) use the first \(N\) fresh choices after upstream remainder index 8. For every \(\varepsilon>0\) and all sufficiently large \(N\), at least \((1-\log_3 2-\varepsilon)N\) choices have cancellation one, with each prime factor larger than \(N\), unique among the sources through that cut, and surviving to that cut at its full exponent. The exceptional set may depend on \(N\). This gives no permanence beyond the cut.
* The [polynomial classification](../POLYNOMIAL.md) is a paper argument. Its overlapping lifts need only boundedly many output relations to apply the coefficient height bound. The sampled extension recovers intervening gap support through nondecreasing Gauss norms and then recovers the individual gaps through a rational update of finitely many Taylor coefficients. Its finite-prime argument uses a unit equation theorem. Nothing there makes every bounded numerator trajectory polynomial, and it supplies no witness. I found no inference from periodic gaps alone to an **integral** polynomial generator.
* In [Certificate.lean](../proofs/Certificate.lean) the checker assumes the identities at every phase, positivity and the required starting denominator parity. The existence of such a certificate is separate. The local obstruction below proves failure of a much larger integral class for period two.

## Actual remainders, with no alphabet hypothesis

[AuditR2.lean](../proofs/AuditR2.lean) embeds the fresh-step bridge from the supplied odd-repo, with attribution and license. The theorem `OddAudit.upstream` takes the negation of eventual zero under the exact upstream hypotheses. Its trace can start at any remainder index \(m\ge6\), so any eventual relation can be assumed from the start by shifting. Subsequent results below use the `OddAudit.Trace` namespace.

Write \(a_i/b_i\) in lowest terms and let \(d_i\) and \(g_i\) be the choice and cancellation. Define
\[
 G_i=\prod_{j<i}g_j,\quad T_i=G_i a_i,\quad W_i=G_i b_i,
 \qquad s_i=d_i-b_i/a_i=T_{i+1}/T_i.
\]
Then \(T_i d_i=W_i+T_{i+1}\), \(W_{i+1}=W_i d_i\), \(0<T_{i+1}<2T_i\), and the parity of \(T_i\) alternates. The exact denominator of \(s_i\) is \(a_i\). The theorem `periodic_iff` identifies any specified period of the gaps with precisely the same period of \((a_i,g_i)\), including an arbitrary onset. In particular unbounded numerators and eventual gap periodicity cannot coexist. Every period is even. The identity
\[
 T_{i+2}+d_i^2 T_i=(d_i+d_{i+1})T_{i+1}
\]
forces \(T_{i+2}\equiv-T_i\pmod4\) whenever \(T_i\) is odd. At period \(2m\), the total cancellation satisfies \(G_{2m}\equiv(-1)^m\pmod4\) by `period_mod_four`.

## Autonomous reciprocal-affine rules

For integral coefficients, `rigidity` proves
\[
 T_{i+2}=\alpha T_{i+1}+\beta T_i\ \text{ for all }i
 \quad\Longrightarrow\quad (\alpha,\beta)=(0,3).
\]
By `rec_gap`, this is the rule \(s_{i+1}=\alpha+\beta/s_i\). The rational-coefficient extension is handled separately in [MobiusR2.lean](../proofs/MobiusR2.lean).

For \(\delta_i=s_{i+1}-s_i\), we have
\(s_{i+1}\delta_{i+1}=(\alpha-s_{i+1})\delta_i\).
Adjacent gaps are unequal. Thus \(\alpha\le -2\) doubles the absolute difference at each step and \(\alpha\ge4\) forces monotone drift by at least the initial difference. The interval \((0,2)\) excludes both. Parity gives even \(\alpha\), and the odd-index congruence above forces \(\beta\equiv3\pmod4\). The only remaining options are \((0,3)\) and \((2,-1)\).

The latter would make \(T_i\) an arithmetic progression with positive slope \(k\). A prime \(p\mid d_i\) divides all \(W_j\) for \(j>i\). If \(p\nmid k\), choose a later index with \(p\mid T_j\). Then \(p\mid T_{j+1}\), impossible. Hence every choice prime divides \(k\). A repeated prime divides two consecutive numerators and then both \(T_0,T_1\), which are coprime. Infinitely many choices greater than one now contradict finiteness of the primes dividing \(k\). This is `no_arithmetic`.

## What is left of period two

Theorem `two_iff` proves the equivalence between period two and \(s_i s_{i+1}=3\) throughout. Here \(g_i g_{i+1}=3\), every even numerator equals 2 modulo 4, and
\[
 a_i(d_i^2+3)=g_i a_{i+1}(d_i+d_{i+1}).
\]
Consequently \(g_i a_{i+1}\mid d_i^2+3\). A numerator divisible by 3 would force the corresponding incoming cancellation to be 3 by coprimality and the product condition. This gives the impossible divisibility \(9\mid d_i^2+3\). Thus some odd numerator has a prime factor \(p>3\).

[AuditLocalR2.lean](../proofs/AuditLocalR2.lean) proves a stronger separation than full-stream aperiodicity. Take such a \(p\mid a_{i+1}\). For matching phases \(j=i+2t\), put \(\Delta_i=d_j-d_i\) and move both indices in parallel. The secant identity is
\[
 g_i a_{i+1}\Delta_{i+1}
 =\big(a_i(d_i+d_j)-g_i a_{i+1}\big)\Delta_i.
\]
When \(d_i\equiv d_j\pmod p\), the parenthesized factor is a unit since \(d_i^2\equiv-3\pmod p\). On the other phase the corresponding factor is always a unit by coprimality. Thus agreement on the \(k\) matching residues spaced two apart forces \(p^k\mid\Delta_i\), by `phase_bound`. The intervening residues are unrestricted. Infinite agreement would force equal labels, contradicting the strictly increasing denominators between matching phases.

For any fixed stride \(q\ge1\), set \(R=3a_0a_1\) and \(M=pR^q\). Since \(g_i a_{i+1}\mid R\), equality modulo \(M\) at matching phases propagates forward modulo \(p\) through the next \(q\) steps. A hypothetical eventual period of sampled labels modulo \(M\) can be doubled to align phases. It would force an eventual period of the entire stream modulo \(p\). Thus `no_sampled_period` gives a single modulus for **all offsets** at that stride. Theorems `no_finite_model` and `no_integer_polynomial` exclude a deterministic finite-state process for these residues and every finite-dimensional polynomial update with integral coefficients, integral state and integral polynomial observable for the sampled labels. This verification uses elementary divisibility and finite-state repetition. It is independent of the general polynomial classification.

The remaining gap is the possibility of a single integer trajectory with genuinely aperiodic residues. Periodic gaps allow rational coefficients in the label dynamics. Such coefficients may use precisely the prime divisors that prevent reduction of the machine modulo the separating modulus.

## A period obstruction from quadratic reciprocity

[AuditSymbolR2.lean](../proofs/AuditSymbolR2.lean) studies a different class. Assume each cancellation is a square, including the case in which all are one. **Every repeated odd-to-even pair of reduced numerators has return time divisible by eight.** In particular any eventual period of the numerators alone is a multiple of eight. The square hypothesis may be imposed after a shift via `upstream`. No bounds on the numerators or square roots are used.

For each three successive numerators \(A,B,C\) there are odd \(x,y\), both coprime to \(B\), satisfying
\[
             2B\mid A x^2+C y^2.
\]
Indeed \(g_i\mid d_i^2\) by the two-step formula and coprimality. Take \(x=d_i/\sqrt{g_i}\), \(y=\sqrt{g_{i+1}}\). The right side of the divisibility is exactly \(B(d_i+d_{i+1})\). Coprimality of \(C y^2\) with \(B\) gives the assertion for both variables.

For odd \(a_i\), let \(E=a_{i+1}=2M\) and consider the sign
\[
                    J_i=\left(\frac{M}{a_i}\right)
\]
using the Jacobi symbol. At the even middle term the preceding divisibility says \(a_{i+2} y^2\equiv-a_i x^2\pmod{4M}\). For odd arguments, the character \(v\mapsto(M/v)\) depends only on the residue modulo \(4M\) and takes value 1 at \(4M-1\), by quadratic reciprocity. The two square factors drop out. Thus \((M/a_{i+2})=J_i\). At the next, odd middle term, divide the corresponding divisibility by 2 and take the Jacobi symbol modulo \(a_{i+2}\). This gives
\[
                J_{i+2}=\left(\frac{-1}{a_{i+2}}\right)J_i .
\]
The successive odd numerators alternate between 1 and 3 modulo 4, so \(J_{i+4}=-J_i\). A return to the original odd numerator already needs a multiple of four steps. Restoring the original adjacent even numerator requires the sign to return as well, forcing a multiple of eight. This leaves the known eight-phase word admissible under this test.
