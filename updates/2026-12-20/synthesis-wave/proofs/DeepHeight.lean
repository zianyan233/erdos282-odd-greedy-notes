import DeepMotion

/-!
# Height budget at a first crossing

One extra unit of exponent in the budget suffices for absorption.
All losses and jumps will be tested at the same double logarithmic scale.
-/

open Finset OddAudit OddAudit.GeminiLogLog
namespace OddGreedy.Deep
variable {a b d g E : ℕ → ℕ} {F H n i T : ℕ}

def peak (a : ℕ → ℕ) (T : ℕ) := (range (T+1)).sup a
def ll (m : ℕ) := Nat.log 2 (Nat.log 2 m)

theorem to_peak (a : ℕ → ℕ) (hi : i ≤ T) : a i ≤ peak a T :=
  le_sup (f := a) (mem_range.mpr (by omega : i < T+1))

theorem peak_le {m : ℕ} (hi : ∀ i ≤ T, a i ≤ m) : peak a T ≤ m :=
  Finset.sup_le fun i h => hi i (Nat.le_of_lt_succ (mem_range.mp h))

theorem peak_mono (a : ℕ → ℕ) : Monotone (peak a) :=
  fun _ _ le => peak_le (fun _ h => to_peak a (h.trans le))

theorem ll_mono : Monotone ll :=
  fun _ _ h => Nat.log_mono_right (Nat.log_mono_right h)

def roof (b : ℕ → ℕ) (F H : ℕ) := (F+1)*(16*(b 0+1)^2)^(H+1)

theorem roof_large (b : ℕ → ℕ) (F H : ℕ) : 3 ≤ roof b F H := by
  have : 0 < (b 0+1)^2 := by positivity
  exact (show 3 ≤ 16*(b 0+1)^2 by omega).trans
    ((Nat.le_self_pow (Nat.succ_ne_zero H) _).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos F)))

theorem room (b : ℕ → ℕ) (F H n : ℕ) :
    (16*scale b n^2)^(H+1)*(F+1) ≤ roof b F H^(2^n) := by
  have hn : 2^n ≠ 0 := by positivity
  have le : 16*scale b n^2 ≤ (16*(b 0+1)^2)^(2^n) := by
    unfold scale
    rw [mul_pow,← pow_mul,← pow_mul,mul_comm (2^n) 2]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow hn _)
  unfold roof
  rw [mul_pow (F+1),mul_comm ((16*scale b n^2)^(H+1))]
  conv_rhs => rhs; rw [← pow_mul,mul_comm (H+1),pow_mul]
  exact Nat.mul_le_mul (Nat.le_self_pow hn _) (Nat.pow_le_pow_left le _)

theorem absorb
    (cost : (E T+1)^(H+1) ≤ F*(a T)^H)
    (up : a T < 16*scale b n^2*(E T+1)) :
    a T < roof b F H^(2^n) := by
  have hh : (a T)^(H+1) < roof b F H^(2^n) * (a T)^H := by
    calc
      _ < (16*scale b n^2*(E T+1))^(H+1) := Nat.pow_lt_pow_left up (Nat.succ_ne_zero _)
      _ = (16*scale b n^2)^(H+1)*(E T+1)^(H+1) := mul_pow _ _ _
      _ ≤ (16*scale b n^2)^(H+1)*((F+1)*(a T)^H) := Nat.mul_le_mul_left _
        (cost.trans (Nat.mul_le_mul_right _ (Nat.le_succ F)))
      _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (room b F H n)
  rw [pow_succ'] at hh
  exact Nat.lt_of_mul_lt_mul_right hh

/-- The crossing is a strict record and is taken over the entire trace. -/
theorem crossing (h : Trace a b d g) (hu : ¬ ∃ M, ∀ i, a i ≤ M) (F H n : ℕ) :
    ∃ T, n < T ∧ roof b F H^(2^n) ≤ a T ∧ peak a T = a T ∧
      ll (peak a T) ≤ n+(Nat.log 2 (roof b F H)+3) := by
  let X := roof b F H^(2^n)
  obtain ⟨j,_,hj⟩ := OddGreedy.Burn.growth_of_unbounded hu 0 X
  have hit : ∃ i, X ≤ a i := ⟨j,hj⟩
  let T := Nat.find hit
  have top : X ≤ a T := Nat.find_spec hit
  have low (i) (hi : i < T) : a i < X := lt_of_not_ge (Nat.find_min hit hi)
  have first : n < T := by
    by_contra! le
    have bn := before h le
    have big : scale b n ≤ 16*scale b n^2 := by
      have := Nat.le_self_pow (by decide : 2 ≠ 0) (scale b n)
      omega
    have enough : 16*scale b n^2 ≤ X := by
      apply le_trans _ (room b F H n)
      exact (Nat.le_self_pow (Nat.succ_ne_zero H) _).trans
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos F))
    exact top.not_gt (bn.trans_le (big.trans enough))
  have rec' : peak a T = a T := le_antisymm
    (peak_le (fun i hi => by
      rcases hi.eq_or_lt with eq|lt
      · exact eq ▸ le_rfl
      exact (low i lt).le.trans top)) (to_peak _ le_rfl)
  refine ⟨T,first,top,rec',?_⟩
  have prev := low (T-1) (by omega)
  have up := twice h (T-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ T)] at up
  rw [rec']
  exact (double_log_bound (n := n) (roof_large b F H)
    (show a T < 4*X by omega)).le

end OddGreedy.Deep
