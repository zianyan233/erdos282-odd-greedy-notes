# 2026-12-20 Verified Lean 4 Core Breakthroughs — Erdős Problem #282 (Odd Greedy)

All Lean 4 proofs in this directory compile against [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` (`FormalConjectures/ErdosProblems/282.lean`) with **0 `sorry`, 0 `admit`, 0 `native_decide`, 0 custom `axiom`**, and standard axioms `[propext, Classical.choice, Quot.sound]` only. `Erdos282.erdos_282` remains open.

## Directory Index

1. **[`core-transcendence/`](core-transcendence/) (`33` Lean modules, `561` verified declarations — [`STATUS.md`](core-transcendence/STATUS.md))**
   - **Global Algebraic Parameter Exclusion (`proofs/Global.lean`)**: `test_transcendental (ha : Word a) (ht : Test a t) : Transcendental ℚ t` — proves unconditionally that **every** infinite passing word (including unbounded and nonperiodic words) forces a **transcendental** real growth parameter `t`, completely eliminating all algebraic real parameters `ℚ̄ ∩ ℝ` from `Erdos282.erdos_282`.
   - **Dyadic Irrationality Measure (`proofs/UnitWindows.lean`)**: `RationalWindows.test_dyadic_measure` — proves uniform polynomial irrationality bounds `|t^(2^n) - p/q| > (t^(2^n))^(-D)` (`1 ≤ q ≤ (t^(2^n))^C`) on the 8-cycle via the local expansion factor `2^10 · 11^2 · 13^2`, excluding Liouville-type parameters.
   - **Kernel-Verified Ceiling `16 → 35` Collapse (`proofs/Ceiling.lean`, `proofs/Triple.lean`)**: `ceiling_explicit`, `thirty_three_explicit` (unique collapse to `(8,11,16,13,16,11,8,13)` through ceiling `33`), `thirty_five_transcendental` (exact 3-cycle transcendental collapse across `34–35`), and `unrestricted_round_two`.
   - **Global Period-8 Obstruction (`proofs/Period.lean`)**: `test_period_eight` — proves unconditionally via quadratic reciprocity + 2-adic reflection that every eventual period `p` of any passing word satisfies `8 ∣ p` (plus Python exclusion of all 8-cycle starts `b_0 < 2^112` in `experiments/diagonal.py`).

2. **[`global-automaton/`](global-automaton/) (`18` verified declarations — [`REPORT.md`](global-automaton/REPORT.md))**
   - **`proofs/GlobalUnconditionalCore.lean`**: Universal 2-adic parity alternation and mod-4 / mod-8 reflection automaton (`path_parity_alt`, `path_mod4_reflect`, `path_mod8_reflect`), doubly-exponential wave rational denominator exclusion (`hits_no_wave_denominator`), `erdos_282_iff_automaton_explicit`, universal input step-parity flip (`odd_unit_sub_parity`), and exhaustive `3 ≤ b ≤ 301` scan (`18,484` inputs, `0` counterexamples).

3. **[`synthesis-wave/`](synthesis-wave/) (`67` local modules, `885` audited declarations — [`STATUS_BURN.md`](synthesis-wave/STATUS_BURN.md))**
   - Single-real power-test equivalences (`proofs/IntersectionUpstream.lean`, `IntersectionDecode.lean`), complex branch-point derivative bound (`IntersectionBranch.lean`), log-log growth endpoints (`DeepEndpoint.lean`), and multi-scale termination/pressure modules (`Deep*.lean`, `Burn*.lean`, `Four*.lean`).

4. **[`crt-ladder/`](crt-ladder/) (`11` odd-greedy theorems — [`STATUS_GEMINI_OVERNIGHT.md`](crt-ladder/STATUS_GEMINI_OVERNIGHT.md))**
   - `MonotoneLogLog.lean`, `UncancelledBarrier.lean`, and `RiseTwoBounded.lean` (unconditional numerator boundedness under `a_{i+1} ≤ a_i + 2` with arbitrary drops/cancellations, and linear prime-support growth `2 · 3^n ≤ 2^n a_0 · 3^{ω(b_n)}`).

5. **[`creative-A-r2/`](creative-A-r2/) & [`creative-D-r2-support/`](creative-D-r2-support/)**
   - Round 2 spectral height (`HeightR2.lean`) and odd denominator prime-support rank (`r2/Support.lean`) extensions.
