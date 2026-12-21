import RoundThree
import GlobalWaveTranscendence
import UpstreamDirectSlices
import Coupled
import WaveJet

/-!
# Structural and measured tests on both sides of the ceiling

Every reduced suffix state of a passing parameter evades the direct
termination slices. The scale exponents are chosen before the parameter.
-/
namespace OddGreedy.PowerTest.Unified
open Forced Filter Erdos282 Period Windows GlobalCore GlobalWave DirectSlices
noncomputable section
set_option maxHeartbeats 2200000

def symExp (K C d : ℕ) := Classical.choose (polynomial_symbol K C d)
def jetExp (K C k : ℕ) (hk : 2 ≤ k) := Classical.choose (real_jet_measure K C k hk)

def SymbolBounds (a : ℕ → ℕ) (t : ℝ) :=
  ∀ K C d n, a n ≤ K → ValueBound C d (symExp K C d) (t^(2^n)) (t^(2^n))

def WindowJets (a : ℕ → ℕ) (t : ℝ) :=
  ∀ K C k, ∀ hk : 2 ≤ k, ∀ n, a n ≤ K →
    JetBound C (jetExp K C k hk) (shifted a n k) (t^(2^n))

def PeriodBounds (a : ℕ → ℕ) (t : ℝ) :=
  ∀ (ha : Word a) (hp : EventuallyPeriodic a) (C d n : ℕ),
    ValueBound C d (Classical.choose (polynomial_measure ha hp C d)) (t^(2^n)) (t^(2^n))

def AvoidsSlices (a : ℕ → ℕ) (t : ℝ) :=
  ∀ i, let v := (state a (witness a t) i).den
       (primitiveSymbol a i = 2 → ¬TwoDivOddCovered v) ∧
       (primitiveSymbol a i = 3 → ¬ThreeDivOddCovered v) ∧
       (primitiveSymbol a i = 4 → ¬FourDivFourStepCovered v)

lemma test_avoids {a : ℕ → ℕ} {t : ℝ} (ha : Word a) (ht : Test a t) : AvoidsSlices a t := by
  let b := witness a t
  have hd := test_data ha ht
  have h : Chain a b := hd.chain
  intro i
  let x := state a b i
  obtain ⟨hu,hc⟩ := suffix hd i rfl
  have hf : ¬(greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0) := hc.failure hu
  obtain ⟨hx,ho,_⟩ := h.state_bounds ha i
  obtain ⟨_,_,_,_,_,he⟩ := h.common ha i
  have heq : (primitiveSymbol a i:ℚ)/x.den = x := by rw [he]; exact as_fraction hx.1
  have hv : primitiveSymbol a i < x.den := by
    have hq : (primitiveSymbol a i:ℚ)/x.den < 1 := heq.trans_lt hx.2
    have hp : (0:ℚ) < x.den := by exact_mod_cast x.den_pos
    exact_mod_cast (div_lt_one hp).mp hq
  rw [← heq] at hf
  refine ⟨fun h₂ hcov => ?_,fun h₃ hcov => ?_,fun h₄ hcov => ?_⟩
  · rw [h₂,Nat.cast_ofNat] at hf
    exact hf (erdos_282_two_div_odd_slice ho (by change 3 ≤ x.den; omega) hcov).2.2
  · rw [h₃,Nat.cast_ofNat] at hf
    exact hf (erdos_282_three_div_odd_slice ho (by change 3 < x.den; omega) hcov).2
  · rw [h₄,Nat.cast_ofNat] at hf
    exact hf (erdos_282_four_div_four_step_slice ho (by change 5 ≤ x.den; omega) hcov).2.2

def Support (a : ℕ → ℕ) :=
  (∀ s p, 0 < p → (∀ i ≥ s, a (i+p) = a i) →
    8 ∣ p ∧ ∀ N ≥ s, TwoOddPrimes (primitiveSymbol a) N ∧
      ∀ c, c = 1 ∨ c = 3 →
        ∃! i, N ≤ i ∧ i < N+8 ∧ Phase (primitiveSymbol a) i c (-1) ∧
          Neighbour (primitiveSymbol a i) (primitiveSymbol a (i+1))) ∧
  (∀ B : ℕ, (∀ N, ∃ i ≥ N, a i ≤ B) → ∃ s, ∀ N ≥ s, TwoOddPrimes (primitiveSymbol a) N)

structure Profile (a : ℕ → ℕ) (t : ℝ) : Prop where
  word : Word a
  trans : Transcendental ℚ t
  powers : ∀ i m : ℕ, 0 < m → Transcendental ℚ (wave a i t ^ m)
  residuals : ∀ i, Transcendental ℚ (wave a i t - ((2*witness a t i + a (i+1) : ℕ):ℝ))
  alignment : ∀ i, nearest (wave a i t)%4 = (a (i+1)+2)%4 ∧
    256*cap a i^3+2 ≤ nearest (wave a i t)
  parity : ∀ i, 2 ≤ a i ∧ (Odd (a i) ↔ Even (a (i+1))) ∧
    (Odd (a i) → 4 ∣ a i + a (i+2) ∧ (4 ∣ a (i+1) → 8 ∣ a i + a (i+2)))
  support : Support a
  slices : AvoidsSlices a t
  symbols : SymbolBounds a t
  periodic : PeriodBounds a t
  jets : WindowJets a t

theorem profile {a : ℕ → ℕ} {t : ℝ} (ha : Word a) (ht : Test a t) : Profile a t := by
  have h := (test_data ha ht).chain.path ha
  refine ⟨ha,test_transcendental ha ht,fun i _ hm => test_wave_power_transcendental ha ht i hm,
    test_wave_center_residual_transcendental ha ht,
    hits_nearest_wave_alignment ha ((test_iff ha).mp ht),
    fun i => ⟨path_two_le ha h i,path_parity_alt ha h i,fun ho =>
      ⟨path_mod4_reflect ha h i ho,path_mod8_reflect ha h i ho⟩⟩,?_,test_avoids ha ht,
    fun K C d => Classical.choose_spec (polynomial_symbol K C d) a ha t ht,
    fun ha' hp C d => Classical.choose_spec (polynomial_measure ha' hp C d) t ht,
    fun K C k hk => Classical.choose_spec (real_jet_measure K C k hk) a ha t ht⟩
  exact ⟨fun s p hp per => ⟨test_period_eight ha ht per,fun N hn =>
    ⟨test_period_support ha ht hp per N hn,fun _ hc => test_period_neighbour ha ht hp per hn hc⟩⟩,
    fun _ visits => test_recurrent_support ha ht visits⟩

/-- The size survives division by any common factor bounded by the
letter. This allows an arbitrary lower cutoff in both branches. -/
lemma large_wave {a : ℕ → ℕ} {t : ℝ} (ha : Word a) (ht : Test a t)
    (n G : ℕ) (hp : 0 < G) (hg : G ≤ a n) : (n:ℝ) ≤ wave a n t / G := by
  have hw := test_data ha ht
  have h₁ : n ≤ cap a n :=
    (Nat.lt_two_pow_self (n := n)).le.trans (Nat.le_mul_of_pos_right _ (ha.pos 0))
  have h₂ : G ≤ cap a n := hg.trans (ha.bound n)
  have hm : n * G ≤ witness a t n := calc
    _ ≤ cap a n ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul h₁ h₂
    _ ≤ cap a n ^ 3 := Nat.pow_le_pow_right (hp.trans_le h₂) (by decide)
    _ ≤ _ := (Nat.le_mul_of_pos_left _ (by decide : 0 < 128)).trans (hw.chain.adm n).1
  apply (le_div_iff₀ (by positivity : (0:ℝ) < G)).mpr
  apply le_trans (by exact_mod_cast hm : (n:ℝ)*G ≤ witness a t n)
  have hp' : (1:ℝ) ≤ witness a t n := by exact_mod_cast (hw.chain.adm n).2.1.pos
  linarith [(abs_le.mp (hw.center n)).1,Nat.cast_nonneg (α := ℝ) (a (n+1))]

end
end OddGreedy.PowerTest.Unified
