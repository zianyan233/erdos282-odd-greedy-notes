import CoreReduction
import PolynomialValues
import Coupled
import Seventeen
import Bound0
import Bound1
import Bound2

/-! # Measured reductions of the odd greedy problem -/

namespace OddGreedy.PowerTest.Windows
open Wide Forced Filter Erdos282 Returns Polynomial
noncomputable section

def bits (r : ℕ) := if r = 2 then 50 else 42

theorem test_size {r : ℕ} (hr : r < 3) {t : ℝ} (ht : Test (cycle r) t) :
    2^bits r ≤ witness (cycle r) t 0 ∧ (2:ℝ)^(bits r+1) + (cycle r 1-1 : ℕ) ≤ t := by
  interval_cases r
  · exact_mod_cast bound0 ht
  · exact_mod_cast bound1 ht
  · exact_mod_cast bound2 ht

/-- These functions of C and d are chosen before t and the power index. -/
def exponent (C : ℕ) := Classical.choose (cycles_measure C)
def polyExponent {a : ℕ → ℕ} (ha : Word a) (hp : EventuallyPeriodic a) (C d : ℕ) :=
  Classical.choose (polynomial_measure ha hp C d)

def PolynomialBounds {a : ℕ → ℕ} (ha : Word a) (hp : EventuallyPeriodic a) (t : ℝ) :=
  ∀ C d n : ℕ, ∀ P : ℤ[X], P ≠ 0 → P.natDegree ≤ d → heightAtMost P ((t^(2^n))^C) →
    1 < |aeval (t^(2^n)) P| * (t^(2^n))^(polyExponent ha hp C d)

theorem test_polynomialBounds {a : ℕ → ℕ} (ha : Word a) (hp : EventuallyPeriodic a)
    {t : ℝ} (ht : Test a t) : PolynomialBounds ha hp t :=
  fun C d => Classical.choose_spec (polynomial_measure ha hp C d) t ht

def symbolExponent (K C d : ℕ) := Classical.choose (polynomial_symbol K C d)

def SymbolBounds (a : ℕ → ℕ) (t : ℝ) :=
  ∀ K C d n : ℕ, a n ≤ K → ValueBound C d (symbolExponent K C d) (t^(2^n)) (t^(2^n))

theorem test_symbolBounds {a : ℕ → ℕ} (ha : Word a) {t : ℝ} (ht : Test a t) :
    SymbolBounds a t :=
  fun K C d => Classical.choose_spec (polynomial_symbol K C d) a ha t ht

def Candidate (r : ℕ) (hr : r < 3) (t : ℝ) :=
  Transcendental ℚ t ∧ (2:ℝ)^(bits r+1) + (cycle r 1-1 : ℕ) ≤ t ∧
    2^bits r ≤ witness (cycle r) t 0 ∧ (∀ C, Bound C (exponent C) t) ∧
    SymbolBounds (cycle r) t ∧ PolynomialBounds (properties r hr).1 (periodic_cycle r) t

theorem candidate {r : ℕ} (hr : r < 3) {t : ℝ} (ht : Test (cycle r) t) :
    Candidate r hr t :=
  ⟨test_cycle_transcendental hr ht,(test_size hr ht).2,(test_size hr ht).1,
    fun C => Classical.choose_spec (cycles_measure C) r hr t ht,
    test_symbolBounds (properties r hr).1 ht, test_polynomialBounds (properties r hr).1 (periodic_cycle r) ht⟩

theorem thirty_five_measured :
    (∀ {x : ℚ}, x ∈ Set.Ioo 0 1 → Odd x.den → (∃ T, ∀ i ≥ T, U x i ≤ 35) →
      greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0) ↔
    ∀ r, ∀ hr : r < 3, ∀ t : ℝ, Candidate r hr t → ¬Test (cycle r) t := by
  rw [thirty_five_transcendental]
  exact ⟨fun h r hr t hc => h r hr t hc.1,fun h r hr t _ ht => h r hr t (candidate hr ht) ht⟩

theorem unrestricted_measured :
    (type_of% @Erdos282.erdos_282) ↔
    (∀ r, ∀ hr : r < 3, ∀ t : ℝ, Candidate r hr t → ¬Test (cycle r) t) ∧
    (∀ t : ℝ, Transcendental ℚ t → ∀ k : ℕ, 36 ≤ k → k ≤ ⌊t⌋₊ →
      let a := symbols t k
      ∀ ha : Word a, (a 0).Coprime (a 1) →
      (∀ T, ∃ i ≥ T, 36 ≤ primitiveSymbol a i) →
      (∀ s p, (∀ i ≥ s, a (i+p) = a i) → 8 ∣ p) →
      SymbolBounds a t → (∀ hp : EventuallyPeriodic a, PolynomialBounds ha hp t) → ¬Test a t) := by
  rw [unrestricted_round_two]
  constructor
  · rintro ⟨hs,hl⟩
    exact ⟨fun r hr t hc => hs r hr t hc.1,
      fun t ht k hk hkt ha hc hv he _ _ => hl t ht k hk hkt ha hc hv he⟩
  rintro ⟨hs,hl⟩
  exact ⟨fun r hr t _ h => hs r hr t (candidate hr h) h,
    fun t ht k hk hkt ha hc hv he h =>
      hl t ht k hk hkt ha hc hv he (test_symbolBounds ha h) (fun hp => test_polynomialBounds ha hp h) h⟩

end
end OddGreedy.PowerTest.Windows
