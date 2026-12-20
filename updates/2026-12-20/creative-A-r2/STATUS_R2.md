# OPEN_PARTIAL

**Erdős #282 remains open here.** No `OMA.solution`, `OMA.disproof` or infinite ordinary rational counterexample was obtained. No GitHub push or PR was made.

[Discovery report](DISCOVERY_R2.md) · [Verification log](verify_r2.log) · [Rebuild script](verify_r2.sh)

## Strongest checked results

* [Projective gap dynamics](proofs/MobiusR2.lean) force \(s_i s_{i+1}=3\) on any infinite tail obeying a fixed nondegenerate fractional-linear rule. The gaps then alternate. For **every** sampling stride one modulus rules out eventually periodic choice residues at **all** offsets. [UpstreamR2](proofs/UpstreamR2.lean) proves the corresponding equivalence with eventual zero under the gap law, using the actual upstream remainders.
* [Square cancellations](proofs/AuditSymbolR2.lean) force a multiple of eight steps between returns to the same odd-to-even numerator pair. This covers every numerator period under square cancellations. Periodic gaps with unbounded reduced numerators are impossible by [AuditR2](proofs/AuditR2.lean).
* [The weighted budget](proofs/BudgetR2.lean) gives a termination test without a numerator ceiling. For example, if every late choice leading to another positive remainder has at least two distinct prime factors and the reduced denominator after \(n\) tail steps has at most \((4n+C)/3\) distinct prime factors at arbitrarily late horizons for fixed \(C\), the upstream remainder is eventually zero. Nothing establishes these hypotheses for all starts.

## Paper results and the unresolved cases

* [Heights](height2/REPORT.md) give sharp block factors \(2/5,1/15,6/1645,\ldots\) for \(a/W(b)\). Limiting the cost of every sufficiently large fresh prime to \(\lambda>1\) gives optimal tail rate \(2/\lambda\) even for the growing adaptive horizons specified there. The positive heights can approach zero indefinitely.
* [Inverse machines](inverse2/REPORT.md) exclude rationally reversible generation under the stated complexity bounds, including arbitrary switching. A rational generator giving every \(q\)-th choice on a component cycle of length \(p\) needs return degree divisible by \(2^{pq}\). [The irreducible surface case](dynamics2/SURFACES.md) reduces all-label generation to eventual polynomial numerators of degree at least two without rational roots. Two explicit genus-two curves restrict the quadratic case. These broader arguments are on paper.
* [The exact two-cycle search](dynamics2/REPORT.md) classifies which pairs admit starts at every finite depth. For \((26,43)\), thirteen cycles and the next raw gap require a starting denominator of at least \(538200939041824084138448535663\). The minimum is attained at this depth. Neither this calculation nor the known eight-cycle gives a fixed ordinary start working forever. The possibility of an isolated integer with aperiodic choice residues remains.

## Verification

The final [log](verify_r2.log) records eight Round 2 Lean modules, 44 axiom reports with only `propext`, `Classical.choice` and `Quot.sound`, and four passing Python checks. The script checks the pinned checkout `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, the upstream source against that commit, the local proof tokens, and the source hashes across each build. Every Lean invocation is serialized with the requested lock. No proof of the upstream open theorem is used. [Round 1](STATUS.md) has its own [verification log](verify.log).

Reproduce from this directory with `./verify_r2.sh > verify_r2.log 2>&1`. The exact symbolic replay used Python 3.12.3 and SymPy 1.14.0. The script uses a temporary module directory for local Lean imports.

