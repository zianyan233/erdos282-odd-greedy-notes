# Reproduction

Run from the lane root in the supplied environment.

~~~bash
export PATH="$HOME/.local/bin:$HOME/.elan/bin:$PATH"
./verification/verify.sh
./verification/paper.sh
~~~

[lean.log](lean.log) records a successful verification. The build uses a fresh subdirectory of the local ignored directory `.build/` on every run. Each invocation of Lean, including the version query and the final audit, takes the exclusive lock at `/tmp/math-sprint-lean-build.lock`. The script never runs a Lake build or writes an object into the shared checkout. It checks the pinned target against Git before and after the run. An existing local difference in the shared Lake configuration was left untouched.

The environment is Lean 4.33.1 with the checkout at `$FORMAL_CONJECTURES_DIR`, commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The full target is `FormalConjectures/ErdosProblems/282.lean`. The proof of the open target is never used.

[env.sh](env.sh) locates the existing read-only object caches in the supplied workspace. The local sources are rebuilt from scratch against those objects. A machine without these dependencies cannot use the script unchanged. [verify.sh](verify.sh) records the SHA-256 digests of the direct imported objects and all local Lean sources. The dependency hashes printed for the prior modules refer to compiled objects. This run did not rebuild the prior projects.

[audit.py](audit.py) checks the local source inventory, forbidden tokens, the declaration list in [Audit.lean](../lean/Audit.lean) and the dependency report for each name. The reports must each contain a subset of the three permitted axioms. The script also counts definitions and the named decision instance. To refresh the audit after a deliberate source change, run `python3 verification/audit.py generate` before verification.

[paper.sh](paper.sh) runs pdfLaTeX twice in a local build directory and checks for overfull boxes and unresolved references. See [paper.log](paper.log) and [the PDF](../paper/main.pdf).

## Prior work used

The supplied projects live under `<PRIOR_WORK_ROOT>/`. Relative links below use their original workspace locations.

| Project | Prior inputs used or distinguished from the new results |
|---|---|
| [Core odd round](../../../wsl-codex-core-odd-20261220/STATUS.md) | Transcendence of the wave parameter and the simultaneous full-denominator metric for the first cycle |
| [Lane 1 cycles](../../../wsl-gemini-20261221-lane1-odd-cycles/STATUS.md) | Polynomial separation and previous finite searches |
| [Lane 2 classification](../../../wsl-gemini-20261221-lane2-odd-ceiling40/STATUS.md) | The five words, their exact phase convention and the theorem forcing a path under the ceiling |
| [Odd Witt carries](../../../wsl-codex-atg-20261221-odd-witt-carries/README.md) | Direct imports of Local and Metric, including the congruence probe, regular slopes and shifted paths. Prior jet and carry tests explain the remaining gap |
| [Prime losses and ascents](../../../wsl-synthesis-odd-max/STATUS_BURN.md) | BurnJoint imports the deletion-recursion bridge, valuation preservation, label growth, crossing, alignment, prime packing and short fall lemmas |

## Optional counterexample search

~~~bash
export PATH="$HOME/.local/bin:$HOME/.elan/bin:$PATH"
./verification/search.sh
~~~

This is a separate C++20 experiment. [search.log](search.log) is the record of the corrected run. Its counts include branches surviving prefix pruning. Repeated words can occur. No inference in Lean depends on the program. The parameters in order are the letter ceiling, largest allowed letter prime, period and maximum cancellation factor.

| Parameters | Completed | Critical screen | Odd balls | All balls |
|---|---:|---:|---:|---:|
| 120 120 8 1 | 31,970,897 | 289 | 0 | 0 |
| 140 140 4 7 | 960 | 0 | 0 | 0 |
| 90 90 6 5 | 19,920 | 1 | 0 | 0 |
| 180 19 8 9 | 19,926 | 29 | 0 | 0 |
| 160 13 8 15 | 1,025 | 13 | 0 | 0 |
| 95 11 12 9 | 0 | 0 | 0 | 0 |

The program checks parity, adjacent coprimality, the strict step gap and a two-step square congruence. It restricts cancellations to be coprime to all letters. For each odd letter prime it first screens for a possible critical hit during a circuit. It then tries unit balls starting at powers below 10,000 after a division at that prime, and for two it tries exponents 1 through 13 at rotations. A ball must retain at least one digit at each step and return into its starting ball. The code carries additional digits gained from the slope with a conservative cap at a power of the same prime. An earlier exploratory version discarded gains at the starting precision. Its counts were discarded. The program does not test all families of balls or orbits and does not certify the cancellation data at extra primes. Even a positive candidate would need an independent proof.
