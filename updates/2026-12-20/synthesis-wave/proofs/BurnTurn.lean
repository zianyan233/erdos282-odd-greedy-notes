import BurnThree

/-!
# Forced downward steps with cancellation one

Two skipped odd multiples prescribe opposite classes modulo three.
Between them an odd numerator in class one must go to an odd numerator
in class two. The congruence at the even center forces a net decrease.
-/

open OddAudit
namespace OddGreedy.Burn
variable {a b d g : ℕ → ℕ} {n T i p : ℕ}

/-- An odd-start pair that changes class from one to two. -/
def Turn (a b g : ℕ → ℕ) (i : ℕ) : Prop :=
  Odd (a i) ∧ a i % 3 = 1 ∧ a (i+2) % 3 = 2 ∧
  3 ∣ b i ∧ g i = 1 ∧ g (i+1) = 1 ∧ a (i+2)+2 ≤ a i ∧
  (a (i+1)+3 ≤ a i ∨ a (i+2)+3 ≤ a (i+1))

theorem change_down (h : Trace a b d g) (rise : ∀ j, a (j+1) ≤ a j+3)
    (oi : Odd (a i)) (lo : a i % 3 = 1) (hi : a (i+2) % 3 = 2)
    (dv : 3 ∣ b i) (u : g i = 1) (v : g (i+1) = 1) : Turn a b g i := by
  have h₁ := rise i
  have h₂ : a (i+2) ≤ a (i+1)+3 := rise (i+1)
  have hp := Four.parity h i
  have hq : (a (i+1)+a (i+2))%2=1 := Four.parity h (i+1)
  have oh := Nat.odd_iff.mp oi
  have hd : 2*a (i+1) ∣ a i*(d i)^2 + a (i+2) := by
    have ht := OddSynthesis.step_div h i
    simpa [u,v] using ht
  have h4 : 4 ∣ 2*a (i+1) := by omega
  have hz := Nat.mod_eq_zero_of_dvd (h4.trans hd)
  have sq : d i ^ 2 % 4 = 1 := by
    have od := Nat.odd_iff.mp (h.step i).on'
    rw [Nat.pow_mod]
    rcases (show d i%4=1 ∨ d i%4=3 by omega) with he|he <;> rw [he]
  rw [Nat.add_mod,Nat.mul_mod,sq,mul_one,Nat.mod_mod] at hz
  have drop : a (i+2)+2 ≤ a i := by omega
  have no : ¬ 3 ∣ a (i+1) := by
    intro hv
    apply Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3) hv _ (h.step i).ce
    rw [multiply h u]
    exact dvd_mul_of_dvd_left dv _
  refine ⟨oi,lo,hi,dv,u,v,drop,?_⟩
  by_contra! hn
  have he : a i = a (i+1)+1 := by clear * - drop hn hp hq; omega
  exact no (by rw [he] at lo; omega)

theorem change_between (h : Trace a b d g) (rise : ∀ j, a (j+1) ≤ a j+3)
    (time : n ≤ T) (on' : Odd (a n)) (ot : Odd (a T)) (lo : a n%3=1) (hi : a T%3=2)
    (dv : 3 ∣ b n) (ones : ∀ j, n ≤ j → j < T → g j = 1) :
    ∃ i, n ≤ i ∧ i+2 ≤ T ∧ Turn a b g i := by
  by_contra! none
  have same (t) (ht : n ≤ t) (ht' : t ≤ T) (odd : Odd (a t)) : a t%3=1 := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      rcases eq_or_lt_of_le ht with eq|lt
      · rwa [← eq]
      cases t with
      | zero => omega
      | succ j =>
       have hj : n ≤ j := by omega
       have hp := Four.parity h j
       have oh := Nat.odd_iff.mp odd
       have prev : n < j := lt_of_le_of_ne hj (by
         intro he
         rw [he] at on'
         have := Nat.odd_iff.mp on'
         omega)
       have eq : j-1+2=j+1 := by omega
       have hz := Four.parity h (j-1)
       rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hz
       have oj : Odd (a (j-1)) := Nat.odd_iff.mpr (by omega)
       have dv' : 3 ∣ b (j+1) := dv.trans (persist h ones le_rfl (by omega) ht')
       have nz : ¬ 3 ∣ a (j+1) := fun hd =>
         Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3) hd dv' (h.step _).ab
       by_contra ne
       apply none (j-1) (by omega) (by omega)
       apply change_down h rise oj _ (by rw [eq]; omega)
         (dv.trans (persist h ones le_rfl (by omega) (by omega)))
         (ones _ (by omega) (by omega)) (ones _ (by omega) (by omega))
       exact ih (j-1) (by omega) (by omega) (by omega) oj
  have := same T time le_rfl ot
  omega

/-- Every such gain contains a downward jump of at least three,
with both cancellations equal to one. -/
theorem turn (h : Trace a b d g) (rise : ∀ j, a (j+1) ≤ a j+3)
    (pp : p.Prime) (lp : 3 < p) (time : n ≤ T)
    (pers : ∀ j, n ≤ j → j ≤ T → p ∣ b j)
    (ones : ∀ j, n ≤ j → j < T → g j = 1)
    (high : a n + 12*p + 14 ≤ a T) :
    ∃ i, n ≤ i ∧ i+2 ≤ T ∧ Turn a b g i := by
  have hit : ∃ j, n ≤ j ∧ a n + 6*p + 6 ≤ a j := ⟨T,time,by omega⟩
  let m := Nat.find hit
  have nm : n ≤ m ∧ a n + 6*p + 6 ≤ a m := Nat.find_spec hit
  have mt : m ≤ T := Nat.find_min' hit ⟨time,by omega⟩
  have lt : n < m := lt_of_le_of_ne nm.1 (by intro he; rw [he] at nm; omega)
  have upper : a m ≤ a n + 6*p + 8 := by
    have small : a (m-1) < a n + 6*p + 6 := lt_of_not_ge
      (fun he => Nat.find_min hit (show m-1 < m by omega) ⟨by omega,he⟩)
    have hu := rise (m-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hu
    omega
  obtain ⟨i,ni,im,oi,ai,_,ae,dv⟩ := double h rise pp lp nm.1
    (fun j hj hj' => pers j hj (hj'.trans mt)) nm.2 (Or.inl rfl)
  obtain ⟨k,mk,kt,ok,ak,_⟩ := double h rise pp lp mt
    (fun j hj hj' => pers j (by omega) hj') (by omega) (Or.inr rfl)
  have oi' : Odd (a (i+2)) := by rw [ae]; exact Nat.odd_iff.mpr (by have := Nat.odd_iff.mp oi; omega)
  obtain ⟨u,iu,uk,ht⟩ := change_between h rise (im.trans mk) oi' ok
    (by rw [ae]; omega) ak dv (fun j hj hj' => ones j (by omega) (by omega))
  exact ⟨u,by omega,by omega,ht⟩

end OddGreedy.Burn
