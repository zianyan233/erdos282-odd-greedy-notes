import Legality

/-! # A wandering integral orbit detected by the derivative test -/
namespace OddGreedy.PowerTest.Jets
open Box42 Returns
noncomputable section
set_option maxHeartbeats 1000000

lemma enters : value 0 3 3533 = 3099509566402565922320 := by
  rw [value_step, value_step, value_step]
  norm_num [show cycle 0 0 = 8 by decide, show cycle 0 1 = 11 by decide,
    show cycle 0 2 = 16 by decide,show cycle 0 3 = 13 by decide,value,B]

lemma lattice (n : ℕ) (hn : 3 ≤ n) :
    ∃ y : ℕ, value 0 n 3533 = (↑(cycle 0 n * 2288 * y) : ℚ) := by
  induction n,hn using Nat.le_induction with
  | base =>
    exact ⟨104206211888198155,by rw [enters,show cycle 0 3 = 13 by decide]; norm_num⟩
  | succ n _ ih =>
    obtain ⟨y,hy⟩ := ih
    obtain ⟨d,hd⟩ : cycle 0 (n+1) ∣ 2288 := letter_dvd (by decide) _
    refine ⟨y*(cycle 0 n*d*y+1),?_⟩
    have hp : (cycle 0 n:ℚ) ≠ 0 := by exact_mod_cast ((properties 0 (by decide)).1.pos n).ne'
    rw [value_step,hy,hd]
    push_cast
    field_simp

lemma integral_returns (j : ℕ) : (value 0 (8*j) 3533).den = 1 := by
  cases j with
  | zero => simp [value,B]
  | succ j =>
    obtain ⟨y,hy⟩ := lattice (8*(j+1)) (by omega)
    rw [hy,Rat.den_natCast]

lemma fails_slope (j : ℕ) (hj : 0 < j) :
    (tangent 0 (8*j) 3533).den ≠ (2^10*11^2*13^2)^j := by
  have he := integral (r := 0) (z := 3533) (by decide)
    (fun N => ⟨N,le_rfl,integral_returns N⟩)
  have hh := adjusted_iff (by decide) he hj
  rw [loss_zero,Nat.cast_one,div_one,show rate 0 = 2^10*11^2*13^2 by decide +kernel] at hh
  intro h
  have hu := ((kept_iff (by decide : 0 < 5) _ _).mp (hh.mp h 3 (by omega))).2
  have hd : digits 0 3533 3 = 3099509566402565922320 := by
    have h' := he 3
    rw [Nat.cast_ofNat,enters] at h'
    exact_mod_cast h'.symm
  rw [hd] at hu
  exact (by decide +kernel : ¬Nat.Coprime 3099509566402565922320 (half (cycle 0 (3+1)))) hu

theorem wandering :
    StrictMono (fun i => value 0 i 3533) ∧
    (∀ j, (value 0 (8*j) 3533).den = 1) ∧
    (∀ j > 0, (tangent 0 (8*j) 3533).den ≠ (2^10*11^2*13^2)^j) ∧ ¬Legal 0 3533 := by
  refine ⟨?_,integral_returns,fails_slope,?_⟩
  · have step (i) (h : 16 < value 0 i 3533) : value 0 i 3533 < value 0 (i+1) 3533 := by
      have ha : (0:ℚ) < cycle 0 i := by exact_mod_cast (properties 0 (by decide)).1.pos i
      have hb : (cycle 0 i:ℚ) ≤ 16 := by
        exact_mod_cast (show cycle 0 i ≤ 16 from (properties 0 (by decide)).2.1 i)
      rw [value_step,lt_div_iff₀ ha]
      exact mul_lt_mul_of_pos_left (by linarith [Nat.cast_nonneg (α := ℚ) (cycle 0 (i+1))])
        (by linarith)
    apply strictMono_nat_of_lt_succ
    intro i
    apply step
    induction i with
    | zero => norm_num [value,B]
    | succ i ih => exact ih.trans (step i ih)
  · intro h
    obtain ⟨j,hj,_,hd⟩ := (proposition_one (by decide) (by decide)).mp h 1
    exact fails_slope j hj hd

end
end OddGreedy.PowerTest.Jets
