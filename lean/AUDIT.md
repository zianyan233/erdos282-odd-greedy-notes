# Independent checks and proof scope

## Verification map

Run `bash proofs/check.sh` from the workspace. It creates transient local Lean modules, serializes the builds with the requested lock, and removes the build directory. The residue certificate is the expensive part. All computation used by the proof terms is checked by the Lean kernel.

* `growth_core.lean` proves the prime-power retention inequality, the sharp two-prime crossing obstruction, and the linear identity and doubling implication used for sorted costs. The full asymptotic growth bounds are proved on paper.
* `framework_core.lean` proves the general transfer identity and the obstructions at 2 and 13.
* `eleven.lean` accounts for the extra precision needed at 11.
* `forced_word.lean` proves the reduction to a single symbolic word on the actual upstream recursion. It adapts the previous reduction and transition proofs, with attribution. For a string of 19 valid steps beginning at any eligible index \(j\), with all twenty numerators in \([2,16]\), its certificate checks \(g_{j+13}=1\) and the triple at indices \(j+12,j+13,j+14\). Every surviving triple is among the eight consecutive triples of the word. Each ordered pair determines its successor. Sliding the test along an infinite tail forces the entire continuation and gives a phase-zero start in \([\max(6,T)+14,\max(6,T)+22]\) if the bound holds on remainders from index \(T\). The index counts remainders in the convention of the upstream function.
* `upstream.lean` joins these results and proves `OddGreedy.Forced.denominator_spectrum`. Under nontermination, with the numerator ceiling 16 imposed eventually, the reduced remainder denominators are eventually periodic modulo \(M\) exactly when \(4\nmid M,11\nmid M,13\nmid M\). It also proves `terminates_of_periodic_den` directly in the form of a sufficient condition for termination.

The Lean argument does not establish nonexistence of an infinite orbit with these three independent aperiodicity requirements. It proves no larger numerator bound. Computations for larger bounds use separate certificates.

## What a secant controls

Let two integral denominator sequences \(b_i,c_i\) satisfy
\(u_i b_{i+1}=b_i(b_i+r_i)\) and the same relation for \(c\). They must share **both** symbols. Write \(S_i=b_i+c_i+r_i\). Direct subtraction gives
\[
  \left(\prod_{i<n}u_i\right)(c_n-b_n)
  =\left(\prod_{i<n}S_i\right)(c_0-b_0).
\]
The Lean proof uses truncated natural subtraction, valid because multiplication by any natural number preserves it. For the divisibility conclusion it suffices that \(L p^D\mid\prod u_i\) and \(\prod S_i=L U\) with \((p,U)=1\). Then \(p^D\mid c_0-b_0\). This even works for composite \(p\). A numerical upper bound on \(\prod S_i\) plays no role.

Apply this identity to an orbit and a shift by \(8m\), \(m>0\), on the cancellation-free word
\[
 (a_0,\dots,a_7)=(8,11,16,13,16,11,8,13),\qquad u_i=a_i,\ r_i=a_{i+1}.
\]
All \(b_i\) are odd. If during \(k\) cycles the two sequences agree modulo 4 at **odd phases**, each even-phase secant is odd, and each odd-phase secant is 2 modulo 4. The denominator product contributes \(14k\) powers of 2, the secants exactly \(4k\). Thus \(2^{10k}\mid c_0-b_0\).

If the sequences agree modulo 13 just after every phase with \(a_i=13\), then agreement propagates modulo 13 throughout the block. One needs a further fact to use the secant identity. Testing all 13 residues at each phase, and propagating up to the next index \(j\) with \(a_j=13\), the condition \(13\mid b_j+a_{j+1}\) excludes every critical residue \(2b_i+a_{i+1}=0\bmod13\). In particular phases 0 and 4 permit respectively \(\{4,11\}\) and \(\{6,9\}\). All secants are units at 13, giving \(13^{2k}\mid c_0-b_0\). This argument uses integrality of the unit-fraction denominator at the terminal phase. The quadratic congruence by itself would also allow \(b_j=0\bmod13\).

At 11, agreement of input residues at phase 0 and at phases 2 and 6 propagates through the block. The critical case at phase 6 survives a one-digit test, as discussed below, but all its lifts fail at the next occurrence of phase 5. The kernel's two-digit test, implemented in `check11`, propagates a candidate until two phases with \(a_i=11\) have passed. Each consumes one base-11 digit. Between such phases, \(8,13,16\) have inverses \(106,28,53\) modulo 121. All critical candidates fail. This gives \(11^{2k}\mid c_0-b_0\). For a late time shift the extra phase-0 alignment follows from alignment at the preceding phase 6 by two steps with unit leading coefficients.

Consequently, strict increase rules out eventual periodicity of **each** stream separately. Take the starting index to be a sufficiently late multiple of 8, and multiply a purported period by 8 if needed. The same positive difference would be divisible by arbitrarily high powers. In particular this deals with the fixed row family of the prior construction, whose row moduli are multiples of 4 and 13.

The separation inequalities also give a bound on the first mismatch for a fixed shift. For aligned starts write \(D=b_{s+8m}-b_s>0\). A matching prefix of \(k\) cycles for all three streams with 11-adic alignment at the input forces
\(2^{10k}11^{2k}13^{2k}\le D\). Each stream also has the corresponding separate bound. The large size of \(D\) is essential. This gives no uniform bound on the duration of a general run.

## Good moduli

For \(M\) coprime to \(2\cdot11\cdot13\), the state consisting of the phase and \(b_i\bmod M\) evolves deterministically on a finite set by division by \(a_i\). Repetition of a state gives eventual periodicity. One additional factor of 2 changes nothing because every denominator is odd. The obstructions above prove the converse by reduction to a divisor of the modulus.

The same spectrum holds for the chosen odd integers \(d_i\) as a mathematical corollary, beyond the formalized denominator result. At the good odd part of the modulus one recovers \(d_i=(b_i+a_{i+1})/a_i\) by modular division and at 2 one knows parity. Conversely, eventual periodicity of \(d_i\) implies eventual periodicity of \(b_i=a_i d_i-a_{i+1}\), since the \(a_i\) repeat.

## Stronger exact distance formulas on infinite trajectories

These refinements are ordinary mathematical deductions from the secant identity. The Lean core proves the divisibility versions. If the first odd-phase mismatch modulo 4 is at \(8k+j\), for \(j=1,3,5,7\), then
\[
 v_2(c_0-b_0)=10k+\begin{cases}4&j=1,\\7&j=3,\\10&j=5,\\12&j=7.\end{cases}
\]
Indeed the difference at the mismatch has valuation exactly 1. Sum the preceding valuation changes, one power of 2 lost to each earlier odd-phase secant and \(3,4,4,3\) gained from the four even leading coefficients. At the first sign mismatch modulo 13, at phase \(8k\) or \(8k+4\), the difference there is a unit, giving initial valuation \(2k\) or \(2k+1\), respectively. For 11, a phase-0 mismatch gives valuation zero. Otherwise the first mismatch following an 11-phase gives valuation equal to the number of preceding 11-phases. If one stream agrees forever, the two starts coincide. For the valuation laws on differences of distinct starts one can swap the trajectories so that natural subtraction is positive.

## Failure modes

* The alphabet is finite at fixed bound. Its polynomial composition semigroup has unbounded degrees. Even one nonconstant quadratic gives degrees \(2^n\) under iteration.
* In general, nonintegral coefficients do not preclude integer-valued polynomials. On a surviving reduced step with \(a>1\), \((a,r)=1\), \(g\) odd, the only possible exception for \(x(x+r)/(ag)\) to fail the non-integer-valued claim is \(a=2,g=1,r\) odd. Indeed a divisor of all values divides the second difference 2. The exception occurs on a legal step \(2/7\to3/35\) with \(n=5\), and \(x(x+3)/2\) is integer-valued. This distinguishes the integrality locus of the polynomial from the admissible greedy cylinder.
* A fixed word of unconstrained quadratic equations gives a rational affine graph, parameterized by the first denominator. Its nested square tests describe the inverse projection. They do not alone produce a high-genus curve.
* Equality of a repeated numerator is insufficient to compare orbits by a common secant. Even a repeated full numerator word needs cancellation control, and the derivative need not be a unit when the two branches differ. For example residues 4 and 11 at phase 0 have \(4+11+11\equiv0\pmod{13}\). At an odd phase, different signs modulo 4 give a secant divisible by 4.
* Prime 11 also has a critical candidate. At phase 6, \(x=10\pmod{11}\) yields derivative \(2x+13=0\pmod{11}\) and the forward residues \(10,4,2,6\) at phases \(6,7,0,1\). The final linear condition \(6+16=0\pmod{11}\) holds. This mod-11 test alone cannot establish a unit bound. Modulo 121, however, all eleven lifts of 10 at phase 6 yield the same residue 7 modulo 11 at the next phase 2. Only 4 and 5 there pass the condition at phase 5.
* At a prime \(p\mid b_i\), writing \(t=v_p(b_i), w=v_p(n_i)\), if \(w\ne t\) then \(v_p(r_i)=\min(t,w)\), so the next denominator exponent is \(\max(t,w)\). If \(w=t\), the next exponent is \(\max(0,2t-v_p(r_i))\). Hence a drop requires equality of the exponents and strict excess of the defect valuation. This is a local statement, compatible with cancellation-free dynamics throughout the eight-phase word.
* On a fixed recurrent cancellation-free word the logarithmic defect sums telescope over each cycle. A negative drift calculated for an independent uniform defect model cannot be imposed on the conditioned process.
* Haar-null sets and small Hausdorff dimension do not exclude ordinary integers. Nor does aperiodic branch coding exclude an ordinary integer without additional arithmetic control of that coding.
