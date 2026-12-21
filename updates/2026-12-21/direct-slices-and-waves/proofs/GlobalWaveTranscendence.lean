import Global
import Period
import GlobalUnconditionalCore

/-!
# Global All-Word Wave Transcendence & Unrestricted Equivalences for Erdős #282

Building on `OddGreedy.PowerTest.test_transcendental` from `Global` together with
`Period` and `GlobalUnconditionalCore`, this module establishes unconditional
all-word corollaries with zero ceiling, periodicity, or trajectory hypotheses:

1. Global transcendence and non-existence of algebraic passing parameters on `Hits`:
   `hits_transcendental`, `no_hits_algebraic`, `no_test_algebraic_all`.
2. Transcendence and positive-power irrationality of every scaled wave `wave a i t`
   and centered residual `wave a i t - (2 * witness a t i + a (i + 1))` across all
   words `a` and indices `i`, plus non-vanishing of every non-zero rational polynomial.
3. Standalone unconditional equivalences reducing `Erdos282.erdos_282` to
   transcendental parameters `t : ℝ` (`Transcendental ℚ t`), including the fused
   transcendental + mod-4/mod-8 automaton + period-8 reduction.
-/

namespace OddGreedy.GlobalWave

open Filter Polynomial Erdos282 OddGreedy.PowerTest OddGreedy.GlobalCore

noncomputable section

/-- Global all-word parameter transcendence directly from `Hits a t`. -/
theorem hits_transcendental {a : ℕ → ℕ} {t : ℝ} (ha : Word a) (ht : Hits a t) :
    Transcendental ℚ t :=
  test_transcendental ha ((test_iff ha).mpr ht)

/-- Global non-existence of algebraic passing parameters across all words (`Hits` form). -/
theorem no_hits_algebraic :
    ∀ a : ℕ → ℕ, Word a → ∀ t : ℝ, IsAlgebraic ℚ t → ¬ Hits a t :=
  fun _ ha _ halg ht => hits_transcendental ha ht halg

/-- Global non-existence of algebraic passing parameters across all words (`Test` form). -/
theorem no_test_algebraic_all :
    ∀ a : ℕ → ℕ, Word a → ∀ t : ℝ, IsAlgebraic ℚ t → ¬ Test a t :=
  fun _ ha _ halg ht => no_test_algebraic ha halg ht

/-- Every scaled wave `wave a i t` is transcendental over `ℚ` for any `Hits a t`. -/
theorem hits_wave_transcendental {a : ℕ → ℕ} {t : ℝ} (ha : Word a) (ht : Hits a t) (i : ℕ) :
    Transcendental ℚ (wave a i t) :=
  test_wave_transcendental ha ((test_iff ha).mpr ht) i

/-- Quantified all-word, all-index wave transcendence for `Test a t`. -/
theorem all_word_wave_transcendental :
    ∀ a : ℕ → ℕ, Word a → ∀ t : ℝ, Test a t → ∀ i : ℕ, Transcendental ℚ (wave a i t) :=
  fun _ ha _ ht i => test_wave_transcendental ha ht i

/-- Quantified all-word, all-index wave transcendence for `Hits a t`. -/
theorem all_word_hits_wave_transcendental :
    ∀ a : ℕ → ℕ, Word a → ∀ t : ℝ, Hits a t → ∀ i : ℕ, Transcendental ℚ (wave a i t) :=
  fun _ ha _ ht i => hits_wave_transcendental ha ht i

/-- Every positive integer power `(wave a i t) ^ m` (`m > 0`) is transcendental over `ℚ`. -/
theorem hits_wave_power_transcendental {a : ℕ → ℕ} {t : ℝ}
    (ha : Word a) (ht : Hits a t) (i : ℕ) {m : ℕ} (hm : 0 < m) :
    Transcendental ℚ (wave a i t ^ m) :=
  (hits_wave_transcendental ha ht i).pow hm

/-- Every positive integer power `(wave a i t) ^ m` (`m > 0`) is transcendental (`Test` form). -/
theorem test_wave_power_transcendental {a : ℕ → ℕ} {t : ℝ}
    (ha : Word a) (ht : Test a t) (i : ℕ) {m : ℕ} (hm : 0 < m) :
    Transcendental ℚ (wave a i t ^ m) :=
  (test_wave_transcendental ha ht i).pow hm

/-- Every positive integer power `t ^ m` (`m > 0`) is transcendental over `ℚ` for any `Hits a t`. -/
theorem hits_power_transcendental {a : ℕ → ℕ} {t : ℝ}
    (ha : Word a) (ht : Hits a t) {m : ℕ} (hm : 0 < m) :
    Transcendental ℚ (t ^ m) :=
  (hits_transcendental ha ht).pow hm

/-- Irrationality of all positive powers `t ^ m` (`m > 0`) across all words (`Hits` form). -/
theorem all_word_hits_power_irrational :
    ∀ a : ℕ → ℕ, Word a → ∀ t : ℝ, Hits a t → ∀ m : ℕ, 0 < m → Irrational (t ^ m) :=
  fun _ ha _ ht _ hm => (hits_power_transcendental ha ht hm).irrational

/-- Irrationality of all positive powers `t ^ m` (`m > 0`) across all words (`Test` form). -/
theorem all_word_test_power_irrational :
    ∀ a : ℕ → ℕ, Word a → ∀ t : ℝ, Test a t → ∀ m : ℕ, 0 < m → Irrational (t ^ m) :=
  fun _ ha _ ht _ hm => test_power_irrational ha ht hm

/-- Irrationality of every scaled wave power `(wave a i t) ^ m` (`m > 0`) across all words. -/
theorem all_word_wave_power_irrational :
    ∀ a : ℕ → ℕ, Word a → ∀ t : ℝ, Hits a t →
      ∀ i m : ℕ, 0 < m → Irrational (wave a i t ^ m) :=
  fun _ ha _ ht i _ hm => (hits_wave_power_transcendental ha ht i hm).irrational

/-- Irrationality of every scaled wave `wave a i t` across all words and indices. -/
theorem test_wave_irrational {a : ℕ → ℕ} {t : ℝ} (ha : Word a) (ht : Test a t) (i : ℕ) :
    Irrational (wave a i t) :=
  (test_wave_transcendental ha ht i).irrational

/-- At every step `i`, the centered wave residual `wave a i t - (2 * witness a t i + a (i + 1))`
is itself transcendental over `ℚ` (and therefore never rational or zero). -/
theorem test_wave_center_residual_transcendental {a : ℕ → ℕ} {t : ℝ}
    (ha : Word a) (ht : Test a t) (i : ℕ) :
    Transcendental ℚ (wave a i t - ((2 * witness a t i + a (i + 1) : ℕ) : ℝ)) := by
  intro halg
  apply test_wave_transcendental ha ht i
  have hsh := halg.add (isAlgebraic_natCast (R := ℚ) (A := ℝ) (2 * witness a t i + a (i + 1)))
  rwa [sub_add_cancel] at hsh

/-- At every step `i`, the centered wave residual `wave a i t - (2 * witness a t i + a (i + 1))`
is irrational. -/
theorem test_wave_center_residual_irrational {a : ℕ → ℕ} {t : ℝ}
    (ha : Word a) (ht : Test a t) (i : ℕ) :
    Irrational (wave a i t - ((2 * witness a t i + a (i + 1) : ℕ) : ℝ)) :=
  (test_wave_center_residual_transcendental ha ht i).irrational

/-- Non-vanishing of every non-zero rational polynomial on every wave `wave a i t`. -/
theorem hits_wave_aeval_ne_zero {a : ℕ → ℕ} {t : ℝ}
    (ha : Word a) (ht : Hits a t) (i : ℕ) {P : Polynomial ℚ} (hP : P ≠ 0) :
    Polynomial.aeval (wave a i t) P ≠ 0 :=
  fun heval => hits_wave_transcendental ha ht i ⟨P, hP, heval⟩

/-- Eventual period-8 exclusion at `Hits` level for all passing words. -/
theorem no_hits_of_eventual_period_not_dvd_eight {a : ℕ → ℕ} (ha : Word a)
    {s p : ℕ} (hndvd : ¬ 8 ∣ p) (hper : ∀ i ≥ s, a (i + p) = a i) :
    ∀ t : ℝ, ¬ Hits a t :=
  fun _ ht => hndvd (test_period_eight ha ((test_iff ha).mpr ht) hper)

/-- Standalone global equivalence: `Erdos282.erdos_282` holds if and only if no
transcendental real parameter `t` hits any valid `Word a`. -/
theorem erdos_282_iff_transcendental_hits :
    (type_of% @Erdos282.erdos_282) ↔
      ∀ t : ℝ, Transcendental ℚ t → ∀ a : ℕ → ℕ, Word a → ¬ Hits a t := by
  rw [unrestricted]
  exact ⟨fun H t _ a ha => H a ha t,
    fun H a ha t ht => H t (hits_transcendental ha ht) a ha ht⟩

/-- Standalone global equivalence (`Test` form): `Erdos282.erdos_282` holds if and only if no
transcendental real parameter `t` passes `Test a t` on any valid `Word a`. -/
theorem erdos_282_iff_transcendental_test :
    (type_of% @Erdos282.erdos_282) ↔
      ∀ t : ℝ, Transcendental ℚ t → ∀ a : ℕ → ℕ, Word a → ¬ Test a t := by
  rw [erdos_282_iff_transcendental_hits]
  exact ⟨fun H t htr a ha ht => H t htr a ha ((test_iff ha).mp ht),
    fun H t htr a ha ht => H t htr a ha ((test_iff ha).mpr ht)⟩

/-- Standalone decoded global equivalence: `Erdos282.erdos_282` holds if and only if no
transcendental real parameter `t` and initial symbol `k ≤ ⌊t⌋₊` pass `Test (symbols t k) t`. -/
theorem erdos_282_iff_transcendental_decoded :
    (type_of% @Erdos282.erdos_282) ↔
      ∀ t : ℝ, Transcendental ℚ t → ∀ k : ℕ, k ≤ ⌊t⌋₊ →
        Word (symbols t k) → ¬ Test (symbols t k) t :=
  unrestricted_transcendental

/-- Fused unconditional global equivalence combining `Global` transcendence,
`GlobalUnconditionalCore` dyadic/mod-4/mod-8 automaton structure and arbitrary threshold `T₀`,
and `Period` eventual-period-8 divisibility. -/
theorem erdos_282_iff_transcendental_automaton_period_eight (T₀ : ℝ) :
    (type_of% @Erdos282.erdos_282) ↔
      ∀ t : ℝ, Transcendental ℚ t → max T₀ 2049 < t →
        ∀ k : ℕ, 2 ≤ k → Even k → k ≤ ⌊t⌋₊ → 256 * k ^ 3 + 2 ≤ nearest t →
          AutomatonWord (symbols t k) →
          (∀ s p : ℕ, (∀ i ≥ s, symbols t k (i + p) = symbols t k i) → 8 ∣ p) →
          ¬ Test (symbols t k) t := by
  rw [erdos_282_iff_automaton_explicit T₀]
  constructor
  · intro H t _ ht_gt k hk2 hkev _ hnear hauto _
    exact H t ht_gt k hk2 hkev hnear hauto
  · intro H t ht_gt k hk2 hkev hnear hauto htest
    have hw : Word (symbols t k) := hauto.word
    have hhits : Hits (symbols t k) t := (test_iff hw).mp htest
    have hk_le : k ≤ ⌊t⌋₊ := hhits.search_limit hw
    exact H t (test_transcendental hw htest) ht_gt k hk2 hkev hk_le hnear hauto
      (fun _ _ hper => test_period_eight hw htest hper) htest

end
end OddGreedy.GlobalWave
