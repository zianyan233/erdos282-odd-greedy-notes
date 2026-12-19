# Erdős 282 · Verified partial results

**Neither upstream question was proved or disproved.** There is no `OMA.solution` or `OMA.disproof` in this workspace. The new results below use the original greedy recursion, including deletion of used denominators.

| Target | Result | Remaining gap |
|---|---|---|
| `Erdos282.erdos_282` | A terminating rational can share any odd prefix that leaves a positive remainder. At every cut the reduced numerators and denominators agree modulo a chosen modulus, and the denominator square classes agree. Its extra length can be any odd multiple of the remaining numerator. | The constructed input is smaller. Its termination leaves the original rational undecided. |
| `Erdos282.erdos_282.variants.sq` | For a reduced rational in \((0,1)\) with squarefree denominator, exactly \(3/10,3/65,3/442\) stop within three subtractions. A second argument gives an explicit stopping bound under a bound on the denominators of certain prefix completions. | The three-step classification does not control later stops. No uniform-in-time completion bound or example of unbounded growth at a fixed admissible input was established. |

[DISCOVERY.md](DISCOVERY.md) explains the five prototypes, the unsuccessful tests and both surviving methods. It distinguishes the Lean statements from the numerical experiments.

## Proof index

| File | Main declarations | Audited theorems and lemmas |
|---|---|---:|
| [Shadows.lean](proofs/Shadows.lean) | `OMA.Shadows.prescribed`, `odd_shadow`, `squares` | 25 |
| [Recycling.lean](proofs/Recycling.lean) | `OMA.Recycling.adjacent`, `deadline`, `long_low_defect`, `bounded_iff`, `reduction` | 40 |
| [Markov.lean](proofs/Markov.lean) | `OMA.Markov.pair_trace_iff`, `squarefree_by_three_iff` | 33 |
| [Operators.lean](proofs/Operators.lean) | `OMA.PairFlux.terminal_boundary`, `dyadic_boundary`, `terminal_squarefree`, `sharp_graph`, `sharp_greedy` | 28 |
| [Lattice.lean](proofs/Lattice.lean) | `OMA.SquareLattice.cubic_divisor`, `three_cells`, `no_squarefree_pair`, `upstream` | 14 |

The square completion argument measures \(\operatorname{den}(BS+1/B)\), with \(S\) the prefix sum and \(B\) the LCM of its roots. The boundedness equivalence quantifies over all positive cuts of a fixed input. The deadline theorem uses only finitely many cuts. The family in `long_low_defect` has arbitrarily long finite expansions with this quantity always one, on **different** inputs.

## Verification

**Passed** on 2026-12-19. [verify.log](verify.log) contains the commands, source hashes, five exact Python transcripts, Lean output and the axiom audit of all 140 named theorems and lemmas, including private helpers. The only reported dependencies were `propext`, `Classical.choice` and `Quot.sound`. The proof files contain no admitted proofs or native evaluation shortcuts.

The [upstream file](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/282.lean) was checked at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The open upstream declarations are never used as proof terms. `type_of%` reads the statement of the square target for `reduction`. The replay also prints both target types.

To rerun from this directory with the local formal-conjectures checkout, use

```bash
./verify.sh >verify.log 2>&1
```

[verify.sh](verify.sh) uses Python 3 with SymPy and the pinned Lean 4.33.1 environment. It compares each Python run with its recorded text. For each Lean file it adds only audit commands to a temporary byte-for-byte source copy and checks it serially with

```bash
(cd $FORMAL_CONJECTURES_DIR && flock /tmp/math-sprint-lean-build.lock lake env lean "$file")
```

The supplied research directories and upstream source were left unchanged. No push or pull request was made.
