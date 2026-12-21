import PolynomialValues
import Joint

/-!
# Denominator bounds and the arithmetic of the returns

Here the normalizing factor in the value bound can be a given integer
or the divisor T from the outside-prime argument.
-/

namespace OddGreedy.PowerTest.Windows
open Polynomial Wide Returns OddGreedy.PowerTest.Dyadic
noncomputable section
set_option maxHeartbeats 1400000

variable {a : ℕ → ℕ} {t x : ℝ}

/-- The same exponent applies to every denominator in the indicated
range, for every power in the test. -/
theorem denominator_band (ha : Word a) (hp : EventuallyPeriodic a) (C L : ℕ) :
    ∃ E : ℕ, ∀ t, Test a t → ∀ n : ℕ, ∀ (p : ℤ) (q : ℕ),
      0 < q → (q:ℝ) ≤ (t^(2^n))^C → t^(2^n) ≤ (q:ℝ)^L →
      1 < |t^(2^n)-(p:ℝ)/q| * (q:ℝ)^E := by
  obtain ⟨D,hD⟩ := test_dyadic_measure ha hp C
  refine ⟨L*D,fun t ht n p q hq hl hu => ?_⟩
  rw [pow_mul]
  exact (hD t ht n p q hq hl).trans_le (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (pow_nonneg (test_data ha ht).pos _) hu _) (abs_nonneg _))

def ValueBound (C d E : ℕ) (q x : ℝ) :=
  ∀ P : ℤ[X], P ≠ 0 → P.natDegree ≤ d → heightAtMost P (q^C) →
    1 < |aeval x P| * q^E

theorem polynomial_band (ha : Word a) (hp : EventuallyPeriodic a) (C d L : ℕ) :
    ∃ E, ∀ t, Test a t → ∀ n : ℕ, ∀ q : ℕ, (q:ℝ) ≤ t^(2^n) → t^(2^n) ≤ (q:ℝ)^L →
      ValueBound C d E q (t^(2^n)) := by
  obtain ⟨D,hD⟩ := polynomial_measure ha hp C d
  refine ⟨L*D,fun t ht n q hl hu P hP hd hh => ?_⟩
  rw [pow_mul]
  exact (hD t ht n P hP hd (fun j => (hh j).trans (pow_le_pow_left₀ (by positivity) hl _))).trans_le
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg (test_data ha ht).pos _) hu _)
      (abs_nonneg _))

lemma bracket (ht : 2 ≤ t) {q : ℕ} (hq : t ≤ q) :
    ∃ n : ℕ, (q:ℝ) ≤ t^(2^n) ∧ t^(2^n) ≤ (q:ℝ)^2 := by
  have he : ∃ n : ℕ, (q:ℝ) ≤ t^(2^n) := by
    refine ⟨q,?_⟩
    have hh := Nat.lt_two_pow_self (n := q)
    exact (show (q:ℝ) ≤ 2^q by exact_mod_cast hh.le).trans
      ((pow_le_pow_left₀ (by norm_num) ht _).trans (pow_le_pow_right₀ (by linarith) hh.le))
  refine ⟨Nat.find he,Nat.find_spec he,?_⟩
  cases h : Nat.find he with
  | zero =>
    simp only [pow_zero,pow_one]
    exact hq.trans (le_self_pow₀ (by linarith) (by decide))
  | succ m =>
    have hh := lt_of_not_ge (Nat.find_min he (show m < Nat.find he by omega))
    rw [pow_succ (2:ℕ) m,pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (by linarith) _) hh.le _

/-- For every large q one dyadic scale between q and q² works for
all polynomials simultaneously. The scale is allowed to depend on q. -/
theorem at_every_height (ha : Word a) (hp : EventuallyPeriodic a) (C d : ℕ) :
    ∃ E, ∀ t, Test a t → ∀ q : ℕ, t ≤ q →
      ∃ n : ℕ, (q:ℝ) ≤ t^(2^n) ∧ t^(2^n) ≤ (q:ℝ)^2 ∧ ValueBound C d E q (t^(2^n)) := by
  obtain ⟨E,hE⟩ := polynomial_band ha hp C d 2
  refine ⟨E,fun t ht q hq => ?_⟩
  have h₂ : 2 ≤ t := by simpa using (size (test_data ha ht) 0).2.1
  obtain ⟨n,hl,hu⟩ := bracket h₂ hq
  exact ⟨n,hl,hu,hE t ht n q hl hu⟩

lemma comparable {X T n : ℕ} (ht : 1 < T) (hn : 512 ≤ n) (hb : X^n ≤ T^(n+1)) :
    X ≤ T^2 := by
  have he : X^n ≤ (T^2)^n := by
    rw [← pow_mul]
    exact hb.trans (Nat.pow_le_pow_right (by omega) (by omega))
  by_contra! bad
  exact (pow_lt_pow_left₀ bad (by omega) (by omega : n ≠ 0)).not_ge he

/-- The same T that divides an actual return difference gives the
height and the denominator of the power saving for polynomial values. -/
theorem joint_measure {r : ℕ} (hr : r < 3) (C d : ℕ) :
    ∃ E, ∀ t, Test (cycle r) t → ∀ n : ℕ, 512 ≤ n → ∀ D : Finset ℕ, D.card ≤ n/4 →
      let b := witness (cycle r) t
      ∃ i ≤ n/2+3+n/4, ∃ T : ℕ, 1 < T ∧ (∀ p : ℕ, p.Prime → p ∣ T → n < p ∧ p ∉ D) ∧
        T.Coprime (modulus r) ∧ (∀ l, T.Coprime (b l)) ∧
        T ∣ point b n - point b i ∧ point b n^n ≤ T^(n+1) ∧
        ValueBound C d E T (t^(2^(8*n))) ∧
        ∃ k, (∀ u < k, matchBlock (base r) b (i+u) (n+u)) ∧ ¬matchBlock (base r) b (i+k) (n+k) ∧
          ¬boundary r * gain r^k ∣ point b n - point b i ∧
          point b i + T * (point b i ^ 2 * gain r^k) ≤ point b n := by
  have ha := (properties r hr).1
  obtain ⟨E,hE⟩ := polynomial_band ha (periodic_cycle r) C d (2*3)
  refine ⟨E,fun t ht n hn D hD => ?_⟩
  obtain ⟨i,hi,T,hT,hp,hc,hu,hd,hb,hk⟩ := test_joint hr ht n hn D hD
  refine ⟨i,hi,T,hT,hp,hc,hu,hd,hb,hE t ht _ _ ?_ ?_,hk⟩
  · have hh := increasing hr (test_data ha ht).chain (show i < n by omega)
    have hl := (Nat.le_of_dvd (Nat.sub_pos_of_lt hh) hd).trans (Nat.sub_le _ _)
    exact le_trans (by exact_mod_cast hl) ((test_data ha ht).upper _)
  rw [pow_mul (T:ℝ) 2]
  have hl : (witness (cycle r) t (8*n):ℝ) ≤ (T:ℝ)^2 := by exact_mod_cast comparable hT hn hb
  exact (size (test_data ha ht) (8*n)).2.2.2.trans
    (pow_le_pow_left₀ (by positivity) hl _)

end
end OddGreedy.PowerTest.Windows
