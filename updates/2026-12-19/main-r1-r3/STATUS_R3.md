OPEN_PARTIAL

Erdős #282 remains unresolved here. There is no OMA.solution, OMA.disproof, or conditional resolution of the full statement.

**Lean-verified termination.** On each sufficiently late step allow either a rise of at most three or a ratio below \(\sqrt2\). In any sufficiently late odd–even–odd triple \(O,E,O'\) with \(E\) not a power of two and \(O\le2O'\), require at most three distinct prime divisors of \(OEO'\). The primes may change at each triple. Under these conditions the upstream distinct odd greedy remainder is eventually zero. See [R3Window.lean](proofs/R3Window.lean).

**Sharp finite growth theorem.** [On four numerator primes](R3_FOUR.md), a step ratio cap of \(\sqrt2\) bounds the gain uniformly in the primes and segment length. Every larger cap fails. [On five primes](R3_FIVE.md), every cap greater than one fails. These are finite-segment statements. Lean checks the [reciprocity step](proofs/R3Reciprocity.lean). The remaining arguments are paper proofs.

**Other paper results**

* With rises at most three, unboundedness forces \(\liminf_i a_i/(\max_{j\le i}a_j)^{1/3}=0\), without a cancellation hypothesis.
* At extremal purity a positive fraction of numerators must escape any choice of four primes per block in a partition into \(o(N)\) intervals. A five-prime construction attains the limiting value on finite prefixes with varying starts.
* On any fixed three-prime numerator support, all late cancellations belong to \(\{1,3,5,7,9,11,15\}\). Avoiding \(3,7,11\) eventually forces a generalized eight-cycle.
* [Arbitrary walks](R3_WALKS.md) between high neighboring powers of two admit compatible local solutions on four primes with cancellation one. Three primes already allow arbitrary sequences from a finite alphabet under a fixed ceiling. These give ordinary rational starts at each finite length.
* In the original eight-cycle every pair of returns has a growing product of distinct prime factors in its difference that never enter any denominator or choice. The argument leaves the single-integer intersection open.

[Report](REPORT_20261219_R3.md) · [Verification log](verify_r3.log) · [Reproduce](verify_r3.sh)

Lean checked 21 local modules and two support modules. All 123 axiom reports passed with only standard axioms. The finite checks passed. No GitHub changes.
