import DeepShield

/-!
# Comparing the times and sizes used in the prime band argument

The slack in the rate inequality pays for integer rounding and the
additive constant in the estimates at the first crossing.
-/

open Finset OddAudit OddAudit.GeminiLogLog OddGreedy.Burn
namespace OddGreedy.Deep
variable {a b d g : ℕ → ℕ} {p w q D v m u k r n F H R C : ℕ}

set_option maxHeartbeats 800000 in
theorem slopes (hq : 0 < q) (hD : 0 < D) (hv : 0 < v)
    (rate : p*v + 2*w*D < 2*q*D)
    (slack : (5*p+C)*v+2*q*D*v+5*w+C < m)
    (hk : k = (8*(p*v)+1)*m)
    (top : u ≤ (16*(q*D)+1)*m+5) :
    p*u+C ≤ q*(2*(k/v*D)) ∧ w*u+C < q*((16*(w*D)+2)*m) := by
  have h₁ : p*v+1 ≤ 2*q*D := by omega
  have h₂ : w+1 ≤ 2*q := by
    apply Nat.le_of_mul_le_mul_right _ hD
    have : w*D < q*D := by nlinarith only [rate,Nat.zero_le (p*v)]
    exact Nat.mul_le_mul_right _ (by
      have := (Nat.mul_lt_mul_right hD).mp this
      omega)
  constructor
  · apply Nat.le_of_mul_le_mul_right _ hv
    have rem : k ≤ k/v*v+v := by
      have := Nat.div_add_mod k v
      have := Nat.mod_lt k hv
      rw [mul_comm (k/v)]
      omega
    have extra : p*v*m+((5*p+C)*v+2*q*D*v) ≤ 2*q*D*m := by
      have := Nat.mul_le_mul_right m h₁
      rw [add_mul,one_mul] at this
      omega
    calc
      _ ≤ (p*((16*(q*D)+1)*m+5)+C)*v :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left p top) _)
      _ ≤ q*(2*(k/v*D))*v := by
        have span := Nat.mul_le_mul_left (2*q*D) rem
        rw [hk] at span ⊢
        linarith only [span,extra]
  · have extra : w*m+(5*w+C) < 2*q*m := by
      have := Nat.mul_le_mul_right m h₂
      rw [add_mul,one_mul] at this
      omega
    calc
      _ ≤ w*((16*(q*D)+1)*m+5)+C := Nat.add_le_add_right (Nat.mul_le_mul_left w top) _
      _ < _ := by linarith only [extra]

/-- A first crossing of a pure tower overshoots by less than a factor two. -/
theorem first_tower (h : Trace a b d g) (hu : ¬ ∃ M, ∀ i, a i ≤ M)
    (small : peak a n < tower r) :
    ∃ T, n < T ∧ tower r ≤ a T ∧ peak a T = a T ∧ ll (peak a T) ≤ r+5 := by
  obtain ⟨j,_,hj⟩ := growth_of_unbounded hu 0 (tower r)
  have hit : ∃ i, tower r ≤ a i := ⟨j,hj⟩
  let T := Nat.find hit
  have top : tower r ≤ a T := Nat.find_spec hit
  have low (i) (hi : i < T) : a i < tower r := lt_of_not_ge (Nat.find_min hit hi)
  have first : n < T := lt_of_not_ge fun le => small.not_ge (top.trans (to_peak _ le))
  have rec' : peak a T = a T := le_antisymm
    (peak_le (fun i hi => by
      rcases hi.eq_or_lt with eq|lt
      · exact eq ▸ le_rfl
      exact (low i lt).le.trans top)) (to_peak _ le_rfl)
  refine ⟨T,first,top,rec',?_⟩
  have prev := low (T-1) (by omega)
  have up := twice h (T-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ T)] at up
  have le : tower r ≤ 4^(2^r) := Nat.pow_le_pow_left (by decide) _
  rw [rec']
  exact (double_log_bound (n := r) (by decide : 3 ≤ 4)
    (show a T < 4*4^(2^r) by omega)).le

theorem fit (big : 16 ≤ R) (cost : F ≤ R)
    (eq : R = tower (r*m)^(2*k)) (hk : k = (8*p+1)*m)
    (slack : 8*(8*p+1)*(H+1) ≤ m) (hm : 4 ≤ m) :
    (16*R^2)^(H+1)*F ≤ tower ((r+1)*m) := by
  have pos : 0 < R := by omega
  have up : 16*R^2 ≤ R^3 := by
    rw [pow_succ' R 2]
    exact Nat.mul_le_mul_right _ big
  have exp : 2*k*(4*(H+1)) ≤ 2^m := by
    rw [hk,show 2*((8*p+1)*m)*(4*(H+1)) = 8*(8*p+1)*(H+1)*m by ring]
    exact (Nat.mul_le_mul_right m slack).trans (by rw [← sq]; exact square_exp hm)
  calc
    _ ≤ (R^3)^(H+1)*R := Nat.mul_le_mul (Nat.pow_le_pow_left up _) cost
    _ ≤ R^(4*(H+1)) := by
      rw [← pow_mul,← pow_succ]
      exact Nat.pow_le_pow_right pos (by omega)
    _ = tower (r*m)^(2*k*(4*(H+1))) := by rw [eq,← pow_mul]
    _ ≤ tower (r*m)^(2^m) := Nat.pow_le_pow_right (by unfold tower; positivity) exp
    _ = tower ((r+1)*m) := by unfold tower; rw [← pow_mul,← pow_add,add_mul,one_mul]

end OddGreedy.Deep
