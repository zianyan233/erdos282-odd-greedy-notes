import AllWords
import Bound0
import Bound1
import Bound2
import Bound3
import Bound4
import Moments
import TransJet
import NewLocal

/-!
# Explicit necessary conditions for the five ceiling-42 cycles
-/
namespace OddGreedy.PowerTest.Unified
open Box42 Returns Windows Jets OddGreedy.PowerTest.Dyadic
noncomputable section
set_option maxHeartbeats 2000000

def bits (r : ℕ) := if r = 2 then 50 else if r = 4 then 46 else 42
def floorB (r : ℕ) := 2^bits r

def irrationalExp (C : ℕ) := Classical.choose (cycles_measure C)
def jointExp (C : ℕ) := Classical.choose (joint_jet_measure C)

variable {r : ℕ} {t : ℝ}

theorem test_size (hr : r < 5) (ht : Test (cycle r) t) :
    floorB r ≤ witness (cycle r) t 0 ∧ (2:ℝ)^(bits r+1) + (cycle r 1 - 1 : ℕ) ≤ t := by
  interval_cases r
  · exact bound0 ht
  · exact bound1 ht
  · exact bound2 ht
  · exact bound3 ht
  · exact bound4 ht

theorem degree256 (C : ℕ) :
    ∃ E, ∀ r < 5, ∀ t, Test (cycle r) t → ∀ n : ℕ,
      ValueBound C 256 E (t^(2^n)) (t^(2^n)) :=
  ⟨symExp 42 C 256,fun r hr _ ht n => (profile (properties r hr).1 ht).symbols 42 C 256 n
    (((properties r hr).2.1 n).trans (by interval_cases r <;> decide))⟩

def OutsideFactors (r : ℕ) (t : ℝ) :=
  ∀ (hr : r < 5) (C d n : ℕ), 512 ≤ n → ∀ D : Finset ℕ, D.card ≤ n/4 →
    let b := witness (cycle r) t
    let E := Classical.choose (joint_measure hr C d)
    ∃ i ≤ n/2+2+n/4, ∃ T : ℕ, 1 < T ∧ (∀ p : ℕ, p.Prime → p ∣ T → n < p ∧ p ∉ D) ∧
      T.Coprime (modulus r) ∧ (∀ l, T.Coprime (b l)) ∧
      T ∣ point b n - point b i ∧ point b n^n ≤ T^(n+1) ∧
      ValueBound C d E T (t^(2^(8*n))) ∧
      ∃ k, (∀ u < k, matchBlock (base r) b (i+u) (n+u)) ∧ ¬matchBlock (base r) b (i+k) (n+k) ∧
        ¬boundary r * gain r^k ∣ point b n - point b i ∧
        point b i + T * (point b i ^ 2 * gain r^k) ≤ point b n

structure JetLocks (r : ℕ) (b : ℕ → ℕ) : Prop where
  initial : peak r < b 0 ∧ Odd (b 0) ∧ (b 0).Coprime (cycle r 0)
  returned : ReturnsWithJet r (b 0)
  exactValue : ∀ n, value r n (b 0) = (b n:ℚ)
  exactFirst : ∀ j, (tangent r (8*j) (b 0)).den = rate r ^ j / Nat.gcd (Jets.loss r b j) (rate r ^ j)
  exactSecond : ∀ n, (second r n (b 0)).den =
    leading r n ^ 2 / (secondNum r b n).gcd (leading r n ^ 2)
  coupledDigit : ∀ j, ∃ v ∈ ratios r, ¬prime r ∣ v ∧
    core r b (8*j+7) ≡ v * firstNum r b (8*(j+1))^2 [MOD prime r]
  valuations : ∀ j, padicValNat (prime r) (tangent r (8*(j+1)) (b 0)).den = (j+1)*Jets.order r ∧
    padicValNat (prime r) (second r (8*(j+1)) (b 0)).den + defect r = 2*((j+1)*Jets.order r)
  cancellation : ∀ n m t a k, a ≤ 2*t →
    24 * (∑ i ∈ Finset.range (2*m+1),
      (scaledSecond r n (b 0) (k + row m t a i) - scaledSecond r n (b 0) (k+2*m*t))) =
    indexFactor m * (a:ℚ)^2 * tangent r n (b 0)^2
  filtration : ∀ n m t a i, ¬prime r ∣ a → i+2 ≤ 2*m → 2 ≤ row m t a i →
    ∃ l, i ≤ l ∧ l ≤ i+2 ∧ l ≤ 2*m ∧ FullRow r n (b 0) (row m t a l)

structure LocalLaws (r : ℕ) (b : ℕ → ℕ) : Prop where
  units : ∀ i, (b i).Coprime (modulus r)
  squares : ∀ i l, ∃ w, point b (i+l) = point b i + point b i ^ 2 * w ∧
      cycle r 0 ^ 2 * (weight r 0 * w) ≡ mass r*l [MOD point b i]
  prefixes : ∀ i j, i < j → ∀ k,
    (∀ u < k+1, matchBlock (base r) b (i+u) (j+u)) ↔
      boundary r * gain r ^ k ∣ point b j - point b i
  expansion : ∀ i j, i < j → ∀ p, ∀ [Fact (Nat.Prime p)], ∀ n,
    let L := padicValNat p (leading r n)
    let N := padicValNat p (firstNum r (fromTurn b i) n)
    L + N < level p b i j → padicValNat p (gap b i j n) + L = level p b i j + N
  binary : r = 0 ∨ r = 4 → ∀ i j, i < j → matchBlock 4 b i j →
    level 2 b (i+1) (j+1) + (if r = 0 then 10 else 9) = level 2 b i j
  first : r = 1 → ∀ i j, 2 ≤ i → i < j → level 2 b (i+1) (j+1) = level 2 b i j
  second : r = 2 →
    (∀ i j, 5 ≤ i → i < j → level 23 b (i+1) (j+1) = level 23 b i j) ∧
    (∀ i j, i < j → matchBlock 16 b i j → level 2 b (i+1) (j+1) + 3 = level 2 b i j) ∧
    (((∀ i, ¬critical17 b i) ∧ ∀ i j, i < j → matchBlock 17 b i j →
      level 17 b (i+1) (j+1) + 1 = level 17 b i j) ∨
    (∃ s, critical17 b s ∧ ∀ i j, s+6 ≤ i → i < j →
      matchBlock 17 b i j ∧ level 17 b (i+1) (j+1) = level 17 b i j))
  third : r = 3 → ∀ i j, i < j → matchBlock 4 b i j →
    level 2 b (i+1) (j+1) + 5 =
      level 2 b i j + padicValNat 2 (chord 3 b i j 4) + padicValNat 2 (chord 3 b i j 6) ∧
      2 ≤ padicValNat 2 (chord 3 b i j 4) ∧ 2 ≤ padicValNat 2 (chord 3 b i j 6)
  fourth : r = 4 → ∀ i j, i < j →
    (matchBlock 9 b i j → level 3 b (i+1) (j+1) + 4 = level 3 b i j) ∧
    (3 ≤ i → level 5 b (i+1) (j+1) = level 5 b i j + 1 ∧
             level 7 b (i+1) (j+1) = level 7 b i j + 2)

structure CycleCandidate (r : ℕ) (t : ℝ) : Prop where
  global : Profile (cycle r) t
  startBound : floorB r ≤ witness (cycle r) t 0
  parameterBound : (2:ℝ)^(bits r+1) + (cycle r 1 - 1 : ℕ) ≤ t
  rational : ∀ C, Bound C (irrationalExp C) t
  polynomial : ∀ C d n, ValueBound C d (symExp 42 C d) (t^(2^n)) (t^(2^n))
  jets : JetLocks r (witness (cycle r) t)
  localLaws : LocalLaws r (witness (cycle r) t)
  outside : OutsideFactors r t
  jointTrans : ∀ s : ℕ, 2 ≤ s → ∀ a b c d : Alg, a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 →
    let f := wave (cycle r) s
    let z := witness (cycle r) t 0
    Transcendental ℚ (embed a*(f t - (2*(value r s z:ℝ)+cycle r (s+1))) +
      embed b*(deriv f t - 2*(tangent r s z:ℝ)) +
      embed c*(deriv (deriv f) t - 4*(second r s z:ℝ)) + embed d)
  joint : ∀ C n, let x := t^(2^n)
    ∀ u v w d : ℤ, NontrivialForm u v w d → FourSmall (x^C) u v w d →
      1 < |discrepancy r (n+8) (witness (cycle r) t 0) (shifted (cycle r) n 8)
        x u v w d| * x^(jointExp C)

lemma floor_peak (hr : r < 5) : peak r < floorB r := by interval_cases r <;> decide +kernel

theorem candidate (hr : r < 5) (ht : Test (cycle r) t) : CycleCandidate r t := by
  have ha := (properties r hr).1
  have hc := (test_data ha ht).chain
  have hp := hc.path ha
  have he := orbit hr rfl hp.law
  have hg := profile ha ht
  obtain ⟨h₀,h₁⟩ := test_size hr ht
  refine ⟨hg,h₀,h₁,fun C => Classical.choose_spec (cycles_measure C) r hr t ht,
    fun C d n => hg.symbols 42 C d n (((properties r hr).2.1 _).trans
      (by interval_cases r <;> decide)),?_,?_,
    fun hr' C d => Classical.choose_spec (joint_measure hr' C d) t ht,
    joint_transcendence hr ht,fun C => Classical.choose_spec (joint_jet_measure C) r hr t ht⟩
  · exact ⟨⟨(floor_peak hr).trans_le h₀,hp.odd 0,pathLocal hr hp 0⟩,
      fun N => ⟨N,le_rfl,path_jet hr hp N⟩,he,raw_den hr hp,
      fun n => (denominators hr he n).2,ratio_lock hr hp,double_pole hr hp,
      trace_cancellation hr hp,filtered_rows hr hp⟩
  · refine ⟨unit hr hc,turns hr hc,fun _ _ hij => prefix_iff hr hc hij,
      fun _ _ hij => metric hr hc hij,fun hh _ _ hij => binary_04 hh hc hij,?_,?_,?_,?_⟩
    · rintro rfl i j hi hij
      exact isometry2 hc hi hij
    · rintro rfl
      exact ⟨fun _ _ hi hij => (isometry23 hc hi hij).1,
        fun _ _ hij => binary_gain hc hij,test_dichotomy17 ht⟩
    · rintro rfl i j hij
      exact Jets.third hc hij
    · rintro rfl i j hij
      exact (Jets.fourth hc hij).2

end
end OddGreedy.PowerTest.Unified
