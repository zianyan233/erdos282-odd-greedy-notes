OPEN_PARTIAL

Erdos282.erdos_282 remains unresolved in this work. Neither OMA.solution nor OMA.disproof was obtained. No boundedness exponent beyond \(2/3\) and no exclusion or example of an ordinary integer in the infinite eight-cycle tree were found.

* With eventual rises at most three, at least **90%** of choices are pure in the moving prefix sense. This is a paper proof with an exact finite check. Lean verifies a separate **50%** bound.
* With no rise bound, approaching \(1-\log_3 2\) purity forces equidistribution of the base-3 log numerators along those prefixes. Lean verifies the exponential sum limit on the upstream recursion.
* With unbounded numerators, rises at most three and \(g_i=O(a_i^\alpha)\), the sparse radical estimate extends through **\(\alpha=0.8181683442879\ldots\)**, the exact value \(2/(1+r)\) for \(8r^3-16r-1=0,\ r>1\). This is a radical estimate. The endpoint proof uses paper arguments and exact integer checks.
* A legal integer in the eight-cycle would force at least \(2N^2-O(N)\) distinct primes in the first \(N\) periods of return differences that never divide any choice or denominator.

[Report](REPORT_20261219_R2.md) · [Verification log](verify_r2.log) · [Reproduce](verify_r2.sh)

Verification passed for 18 local Lean modules and two support modules, with 109 axiom reports using only standard axioms. All finite checks passed. No GitHub changes.

