# OPEN_PARTIAL

**Erdos282.erdos_282 remains unresolved in this workspace.** There is no `OMA.solution`, no `OMA.disproof`, and no example of an infinite odd greedy orbit from a rational with odd denominator. Nothing was pushed.

Start with [DISCOVERY.md](DISCOVERY.md) for the three approaches, the search domains and what remains. [POLYNOMIAL.md](POLYNOMIAL.md) contains the main paper proof. [verify.log](verify.log) records the rebuild and experimental checks.

## What changed

* **Inverse construction.** I obtain a paper characterization for any fixed finite-dimensional polynomial map with polynomial output. Even generating just every fixed \(q\)-th label of an infinite orbit would force the full gap sequence to be eventually periodic. The converse holds over the rationals. In the integral-coefficient, integral-state case a finite polynomial return certificate is also necessary and sufficient. Such a certificate would give an entire arithmetic progression of counterexamples. No argument shows that general greedy trajectories have polynomial presentations.
* **Geometric descent.** There is a global factor-\(2/5\) contraction on the fresh small-remainder tail. For odd reduced denominator \(b\) the height is \(a\,2^{\mathbf1_{v_3(b)=1}}/5^{\omega(b)}\). It has arbitrarily small positive values. [Geometry](geometry/REPORT.md) gives the sharpness argument and obstructions to well-founded ranks from several other families of observations.
* **Critical orbits.** A uniform deadline for failure of all rational critical starts at one odd prime implies exponential derivative expansion at that prime on every surviving trajectory with bounded valuations of the divisors. The test rules out open families in all eight [search domains](DISCOVERY.md#4-searching-for-an-infinite-family). It allows isolated integer starts.
* **Sparse expressions and information.** [Inverse](inverse/REPORT.md) gives critical-value and generic monodromy results and a zero upper Banach density theorem for fixed-complexity quotients of sums of near-units. [Spectral](spectral/REPORT.md) gives adaptive simultaneous probability bounds, a recurrence obstruction and a finite transfer operator in the uniform failure case. A [separate speculative extension](inverse/CONDITIONAL.md) assumes the truncated Vojta inequality stated there. It is independent of all results above.

## Verification boundary

The pinned upstream checkout is `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The four files below are the local Lean work. Printed dependencies use only `propext`, `Classical.choice` and `Quot.sound`.

| File | What Lean checks |
|---|---|
| [Certificate.lean](proofs/Certificate.lean) | Positive remainders under the distinct-unused recursion for a machine satisfying the stated identities. A finite phase list of integer polynomials meeting the hypotheses of `refute_of_polynomials` would negate the exact upstream type. No such list is constructed. |
| [Geometry.lean](proofs/Geometry.lean) | `OddHeight.contract` for the prime-power product definition. The displayed formula for odd denominators and optimality are paper arguments. |
| [Critical.lean](proofs/Critical.lean) | Arithmetic interface, rational critical shadowing, score gains, derivative bounds and identification of an integer start by its residue stream under the hypotheses in §3 of the discovery note. |
| [CriticalValues.lean](proofs/CriticalValues.lean) | Doubling the denominator coordinate and noncollision of the rational critical images from different phases. |

The first file imports the pinned problem to use its definition and the type of its conjecture. The open theorem is never used as a proof. No other mathematical arguments in these notes are claimed as Lean theorems. The C++ and Python results are finite computations. No independence or normality claim about a single unknown integer is inferred from them.

## Reproduction

From the workspace root run

```sh
./verify.sh > verify.log 2>&1
```

The script checks the pinned commit, serializes each Lean build with the requested lock, records axiom dependencies, compares exact Python replays with their logs, rebuilds the C++ search, checks the expected counts and performs independent small-domain and polynomial reconstruction tests. It does not edit the symlinked repositories.
