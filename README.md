# Erdős Problem #282 (Odd Greedy): Structural Obstructions, Window Cutoff & Valuation-Ratchet Notes

> **Status: `OPEN_PARTIAL`.** [Erdős Problem #282](https://www.erdosproblems.com/282) (`Erdos282.erdos_282`, Stein's odd greedy Egyptian fraction conjecture) is **not solved** here. This repository records partial theorems, Lean 4 formalizations, Python verification scripts, and structural research notes.

**Research paused (2026-12-19).** See the [pause checkpoint](docs/PAUSE_CHECKPOINT_2026-12-19.md) for the new paper result and finite exact replay. The original problem remains open. Existing Lean verification does not certify the new paper result.

## Summary of Results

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

Yuanhongde Wang · [ORCID](https://orcid.org/0009-0002-0915-1481) · MIT License.
AI-assisted research notes and formalization. No claim of solving Erdős Problem #282 or priority is made.

## 2026-12-19 Update

Additional verified partial results (161+ new Lean 4 standard-axiom declarations across `updates/2026-12-19/`) are archived under [`updates/2026-12-19/`](updates/2026-12-19/) — including unrestricted `36.9%` pure-choice density, quadratic-reciprocity prime-count growth thresholds, a global `2/5`-contraction Lyapunov height (`Geometry.lean`), and the odd-greedy terminating-shadow barrier (`Shadows.lean`). Erdős #282 remains open.
