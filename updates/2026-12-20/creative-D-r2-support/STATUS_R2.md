# Erdős 282 · Round 2

**Verified partial results. Both upstream targets remain unresolved.** There is no `OMA.solution`, `OMA.disproof` or complete disproof conditional only on the specified `openai/math` comparators.

| Target | What was proved | What remains |
|---|---|---|
| Square greedy | For \(0<x\le1/2\) with squarefree reduced denominator, the defect at the last positive cut cannot be any prime power greater than one. A separate strict sequence gives two sufficient tests for a disproof. | Prove that the necessary conditions for a return fail eventually on this one sequence, or find a different obstruction. Both defect 1 and mixed-prime defects occur at genuine stops. |
| Squarefree classification | Exactly four terms are characterized by a finite divisor search for each first root \(m\), with no denominator cutoff. | This is a classification by \(m\). It gives no uniform bound on the first root or on the total number of terms of a general stop. |
| Odd greedy | The reduced remainder after \(n\) positive steps must have at least \(n-t-11\) distinct denominator primes whenever \(2^{n+48}\operatorname{num}(x)\le 2^{2^t}\). | To prove the main statement by this route one must show that every admissible odd-denominator input eventually violates the support bound. |

The proposed inert-prime calculation is correct. If exactly one used root attains the maximum \(p\)-adic exponent in \(B\) and \(p\equiv3\pmod4\), the **entire power** \(p^{v_p(B)}\) divides \(D=\operatorname{den}(BS+1/B)\). The proposed converse for a given bound \(C\) misses small prime powers. Taking \(C=3\) and \(x=1/9^2+1/9^4\) already gives a defect of 9.

[DISCOVERY_R2.md](DISCOVERY_R2.md) gives the proofs and the precise distinction between the two strict-orbit conditions. The sequence starts with the remainder \(151/660^2\) after six choices at \(1/2\). Ruling out all hits by the stated arithmetic tests implies unbounded positive-cut defects for \(1/2\). Ruling them out eventually suffices to disprove the universal square statement using a rational tail. Neither infinite claim follows from the finite calculations.

## Lean source index

| File | Main declarations in `OMA` | New named proofs |
|---|---|---:|
| [Inert.lean](r2/Inert.lean) | `Inert.unique_max`, `historical`, `penultimate`, `half_three`, `half_iff` | 42 |
| [Audit.lean](r2/Audit.lean) | `Audit.stop_iff`, `inverse`, `heights`, `terminal_power` | 22 |
| [Spread.lean](r2/Spread.lean) | `Spread.spread`, `inert_spread` | 14 |
| [NoPower.lean](r2/NoPower.lean) | `NoPower.no_power`, `remaining` | 15 |
| [Gate.lean](r2/Gate.lean) | `Gate.necessary`, `sieve`, `frequent`, `obstruction_sieve` | 21 |
| [Half.lean](r2/Half.lean) | `Gate.seed`, `half_replay`, `half_sieve` | 5 |
| [Four.lean](r2/Four.lean) | `Four.squarefree_four_iff`, `squarefree_height`, `large_example`, `unbounded` | 30 |
| [Support.lean](r2/Support.lean) | `Support.rank`, `sparse_iff`, `reduction` | 18 |

The files are extensions of the Round 1 sources. [verify_r2.sh](verify_r2.sh) assembles three temporary Lean files by concatenating the exact source bytes in dependency order. It adds axiom checks for every named theorem and lemma, including private helpers. The upstream open declarations are read through `type_of%` only.

## Verification and evidence

[verify_r2.log](verify_r2.log) records the source hashes, five exact Python replays and serial Lean 4.33.1 runs on the pinned [upstream source](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/282.lean). The audited set comprises **167 new named proofs and 98 Round 1 dependencies**, 265 in total. The only permitted and reported axioms are `propext`, `Classical.choice` and `Quot.sound`. The proof sources passed the checks for admissions, native evaluation and added axioms.

The finite transcripts are [inert primes](experiments_r2/inert.txt), [terminal pairs](experiments_r2/audit.txt), [strict continuation](experiments_r2/gate.txt), [four terms](experiments_r2/four.txt) and [odd support](experiments_r2/support.txt). The strict residue inequality holds at cuts 6 through 29 of the test. The four-term search returned 19 inputs for \(m=2\) and 24 for \(m=3\). These are computations. Lean separately verifies the search characterization and a large four-term example.

To reproduce the audit in this workspace, run

```bash
./verify_r2.sh >verify_r2.log 2>&1
```

All calls to Lean run under `flock /tmp/math-sprint-lean-build.lock` from `$FORMAL_CONJECTURES_DIR` at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. No changes were made to the upstream source. No push or pull request was made.
