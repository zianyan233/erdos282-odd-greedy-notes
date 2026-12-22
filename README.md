# Erdős Problem #282 (Odd Greedy): Structural Obstructions, Window Cutoff & Valuation-Ratchet Notes

> **Status: `OPEN_PARTIAL` (Updated 2026-12-22).** [Erdős Problem #282](https://www.erdosproblems.com/282) (`Erdos282.erdos_282`, Stein's odd greedy Egyptian fraction conjecture) is **not solved** here. This repository records unconditional core reductions, transcendence theorems, Lean 4 formalizations, Python verification scripts, and structural research notes.

## Summary of Results

- **Global algebraic parameter exclusion & ceiling-35 reduction (2026-12-20, Lean 4 verified)**:
  - **All algebraic growth parameters excluded globally**: `test_transcendental (ha : Word a) (ht : Test a t) : Transcendental ℚ t` (`updates/2026-12-20/core-transcendence/proofs/Global.lean`) proves in Lean 4 that *every* infinite passing word (including unbounded and nonperiodic words) forces a **transcendental** real parameter `t`, completely eliminating `ℚ̄ ∩ ℝ` from `Erdos282.erdos_282`, while `RationalWindows.test_dyadic_measure` (`UnitWindows.lean`) also excludes Liouville-type parameters on the 8-cycle.
  - **Ceiling `33` unique collapse & ceiling `35` three-cycle collapse in Lean 4**: kernel-verified DAG certificates push unique collapse onto `(8,11,16,13,16,11,8,13)` from `16` all the way through **`33`** (`thirty_three_explicit`), prove exact 3-cycle transcendental collapse across **`34–35`** (`thirty_five_transcendental`), and prove every eventual period of any passing word satisfies **`8 ∣ p`** (`test_period_eight`).
- **Exact window termination cutoff = 15 (Lean 4 verified)**:
  - Any 18-step block (from index `k ≥ 6`) with all reduced numerators `≤ 15` forces immediate termination (`lean/WindowCutoff.lean`).
  - Conversely, at bound `16`, arbitrarily long finite prefixes exist with numerators in `{8, 11, 13, 16}` following the 8-cycle `8, 11, 16, 13, 16, 11, 8, 13` (sharpening the earlier `43 ↔ 26` construction in [`erdos282-finite-trajectory-note`](https://github.com/zianyan233/erdos282-finite-trajectory-note)).
- **Bounded-numerator rigidity & periodicity spectrum**:
  - Every hypothetical infinite tail bounded by `16` (Lean 4 verified) — and through `33` (Python exhaustive graph certificate) — must eventually repeat `8, 11, 16, 13, 16, 11, 8, 13` with zero cancellation (`g_i = 1`), with denominator residues mod `M` eventually periodic iff `4 ∤ M`, `11 ∤ M`, `13 ∤ M` (`lean/forced_word.lean`, `lean/upstream.lean`).
  - Surviving integer starting denominators `≤ X` at ceiling `31` satisfy `O(X^{log 2 / log 13}) ≈ O(X^{0.27024})`.
  - Requiring mere integral iterates of the degree-256 return polynomial `F` admits wandering solutions (`b = 3533 + 3221504k`, verified in `lean/r2_integral.lean`) that fail oddness at step 3; restoring coprimality with `286` recovers exact legality.
- **Dual-weight valuation-ratchet growth theorems**:
  - Elementary Lean-checked boundedness under unit rises (`u_{i+1} ≤ u_i + 1`) and bounded differences (`lean/WindowCutoff.lean`), plus paper proofs that for rises `≤ 3`, unbounded numerators force `limsup g_i / a_i^{2/3} ≥ (9/2)^{2/3}` (hence `a_{i+1} ≥ a_i^{1/3}` at high values suffices for boundedness), and an explicit scaling audit of Arithmetic Tensor Geometry (`docs/THEORY_REPORT.md`, `docs/THEORY_REPORT_R2.md`).

## Repository Layout

- `STATUS.md` — exact verification tier breakdown (Lean vs Python vs paper/conditional).
- `docs/` — full mathematical notes (`THEORY_REPORT.md`, `THEORY_REPORT_R2.md`, `WINDOW_CUTOFF_STATUS.md`, `OPEN_EXPLORATION_DISCOVERY.md`, and companion audits).
- `lean/` — Lean 4 files compiled against [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` (0 `sorry`, 0 `native_decide`, standard axioms only).
- `verification/` — Python scripts (`experiments/`) and recorded Lean/Python verification logs (`verify_*.log`).

## Reproduce Lean Checks

With a checkout of `google-deepmind/formal-conjectures` at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` in `$FORMAL_CONJECTURES_DIR`:

```bash
cd "$FORMAL_CONJECTURES_DIR"
lake env lean /path/to/this/repo/lean/WindowCutoff.lean
```

---

Yuanhongde Wang · [ORCID](https://orcid.org/0009-0002-0915-1481) · MIT + NO CLAUDE License (`MITNC-1.0`).
AI-assisted research notes and formalization. No claim of solving Erdős Problem #282 or priority is made.

## 2026-12-19 Update

Additional verified partial results (161+ new Lean 4 standard-axiom declarations across `updates/2026-12-19/`) are archived under [`updates/2026-12-19/`](updates/2026-12-19/) — including unrestricted `36.9%` pure-choice density, quadratic-reciprocity prime-count growth thresholds, a global `2/5`-contraction Lyapunov height (`Geometry.lean`), and the odd-greedy terminating-shadow barrier (`Shadows.lean`). Erdős #282 remains open.

## 2026-12-20 Update

Over **1,470+ audited Lean 4 declarations** (`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) are archived under [`updates/2026-12-20/`](updates/2026-12-20/):
- [`core-transcendence/`](updates/2026-12-20/core-transcendence/) (`33` modules, `561` declarations): unconditional global transcendence `Word a → Test a t → Transcendental ℚ t` across **all** words (`Global.lean`), dyadic irrationality measure (`UnitWindows.lean`), Lean kernel-certified unique collapse through ceiling `33` and 3-cycle collapse through ceiling `35` (`Ceiling.lean`, `Triple.lean`), universal `8 ∣ p` eventual-period law (`Period.lean`), and computational exclusion of 8-cycle starts `b_0 < 2^112`.
- [`global-automaton/`](updates/2026-12-20/global-automaton/) (`18` declarations): universal 2-adic mod-4/mod-8 reflection automaton, doubly-exponential wave rational exclusion, and step-parity law (`GlobalUnconditionalCore.lean`).
- [`synthesis-wave/`](updates/2026-12-20/synthesis-wave/) (`67` local modules, `885` audited declarations) & [`crt-ladder/`](updates/2026-12-20/crt-ladder/) (`MonotoneLogLog.lean`, `UncancelledBarrier.lean`, `RiseTwoBounded.lean`). Erdős #282 remains open.

## 2026-12-21 Update

An additional **2,072 audited Lean 4 declarations** (`0 sorry`, `0 native_decide`, `0` warnings, standard axioms `[propext, Classical.choice, Quot.sound]`) are archived under [`updates/2026-12-21/`](updates/2026-12-21/):
- [`ceiling42-and-prime-support/`](updates/2026-12-21/ceiling42-and-prime-support/) (`1,395` declarations): Lean kernel-certified ceiling expansion from `35` through **`42`** (the sharp unit-cancellation ceiling before `43`'s `(26, 43)` `g = (1, 3)` 2-cycle, lifting the unrestricted reduction threshold to **`43`** in `unrestricted_round_three`), plus the universal **two-odd-prime period-`8m` support theorem** (`PrimeSupport.lean`, excluding all dyadic and `{2, q}` single-odd-prime periodic words).
- [`periodic-irrationality-and-cycles/`](updates/2026-12-21/periodic-irrationality-and-cycles/) (`200` declarations): uniform polynomial irrationality measures and degree-256 integer-polynomial value bounds generalized to **every eventually periodic word** (`Periodic.lean`, `PolynomialValues.lean`, `Ramification.lean`), plus Python CRT exclusion of `b_0 < 2^120` on cycles 1 and 2.
- [`direct-slices-and-waves/`](updates/2026-12-21/direct-slices-and-waves/) (`68` declarations): zero-exception direct upstream termination for **`20/21 ≈ 95.24%`** of all odd `b ≥ 3` on `2/b`, **`20/21 ≈ 95.24%`** of reduced odd `b > 3` (**`61/63 ≈ 96.83%`** of all odd `b > 3`) on `3/b`, **`16/21 ≈ 76.19%`** of odd `b ≥ 5` on `4/b`, sharp 3-step infinite coprime families for every odd numerator `a ≥ 3` (`UpstreamDirectSlices.lean`), and all-word wave transcendence (`GlobalWaveTranscendence.lean`).
- [`atg-witt-jets-and-carries/`](updates/2026-12-21/atg-witt-jets-and-carries/) (`25` modules, `409` declarations): two-jet iterated-derivative denominator equivalence across all 5 ceiling-42 cycles (`Reduction.lean`), carry-step quadratic cancellation (`Moments.lean`), simultaneous Hermite–Padé relations (`Pade.lean`), joint wave/derivative transcendence and irrationality measures (`TransJet.lean`, `Discrepancy.lean`), and Python CRT `b_0 ≥ 2^120` exclusion on cycles 3 and 4. Erdős #282 remains open.

### Round 2 Update (2026-12-21)

An additional **261 audited local Lean 4 declarations** (`193` theorems/lemmas across `23` proof modules + `Audit.lean`, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) are archived under `updates/2026-12-21/`:
- [`round2-direct-descent-ladders/`](updates/2026-12-21/round2-direct-descent-ladders/) (`11` Lean files, `164` declarations, `125` theorems/lemmas): lifts zero-exception direct upstream termination coverage to **`99.9736785%`** (`586,050,104,869,750 / 586,204,402,533,750`, ≤ 22 choices) for odd `2/b` (`b > 2`), **`99.9726629%`** (`293,022,075,561,915 / 293,102,201,266,875`, ≤ 21 choices) for odd `3/b` (`b > 3`), and **`99.9589943%`** for reduced `3/b` (`3 ∤ b`); proves exact-length ladder obstruction (`Ladder.lean`, `Obstruction.lean`) ruling out fixed-depth sieves, and proves no infinite unreduced numerator range contains an infinite arithmetic progression (`Progression.lean`).
- [`round2-cycle-precision-and-climb/`](updates/2026-12-21/round2-cycle-precision-and-climb/) (`12` proof modules + `Audit.lean`, `97` declarations, `68` theorems/lemmas): prime-choice vs. cubic-drop trichotomy under rises ≤ 3 (`PrimeBands.lean`, `Spacing.lean`, `Stock.lean`, `Count.lean`, `Pairs.lean`, `Valleys.lean`), exact sparse-power `p`-adic digit recovery across all 5 ceiling-42 candidate cycles (`Branch.lean`, `Precision.lean`), and unconditional non-periodicity of `(∏ d_{i+k})^e mod p` for every finite nonempty offset set `S` (`Characters.lean`, `Observe.lean`). Erdős #282 remains open.


## 2026-12-22 — additional partial results

- [Carried fees, parity transfer, and fixed-height obstruction](updates/2026-12-22/carried-fee-connectors/): paper-level arithmetic results and three exact standalone replays.
- [p=317 band duration, corridor trapping and finite recrossings](updates/2026-12-22/p317-band-and-corridor/): scoped duration lower bounds, conditional trapping and eight exact replays.
- [Global prime-inventory bounds and direct core-wall post-mortems](updates/2026-12-22/global-prime-inventory-and-attacks/): paper-level unrestricted `W(T)/T^{3/2}` inventory bound, rise-capped prime-factorization rigidity, and two global-rigidity post-mortems.

These updates do not solve HighExclusion or Erdős #282. No new Lean verification is claimed.
