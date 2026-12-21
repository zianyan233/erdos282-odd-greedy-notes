import Pairs

/-!
# Many consecutive prime choices during a large net gain
-/

namespace OddGreedy.PowerTest.Signal
open OddAudit OddSynthesis Burn Pressure Finset
set_option maxHeartbeats 2400000
variable {a b d g : ℕ → ℕ} {p n l m C N R D : ℕ}

/-- The prefix cap includes the part of the trajectory before
the old prime is chosen, with no upper bound on elapsed time. -/
theorem prefix_bands (h : Trace a b d g) (hd : 5 ≤ d 0)
    (rise : ∀ j, a (j+1) ≤ a j+3) (hu : ¬ ∃ M, ∀ j, a j ≤ M) (H : ℕ) :
    ∃ p l m, H ≤ l ∧ H ≤ p ∧ p.Prime ∧ Band a b d g p l m ∧ ∀ i ≤ m, a i ≤ p^2 := by
  let U := H+300+a 0
  have ub : 300 ≤ U := by unfold U; omega
  have wide : 300*U ≤ U^2 := by rw [sq]; exact Nat.mul_le_mul_right U ub
  have pre (i) (hi : i ≤ 10*U) : a i ≤ 31*U := by
    have := walk (n := 0) (fun j _ => rise j) le_rfl (Nat.zero_le i)
    have : a 0 ≤ U := by unfold U; omega
    omega
  have sz := stock_lower (n := 10*U) h hd (by omega : 0 < U) (Nat.lt_two_pow_self (n := U)).le
    (fun i hi => (pre i hi.le).trans (by omega))
  have big : ∃ p ∈ (b (10*U)).primeFactors, U ≤ p := by
    by_contra! small
    have sub : (b (10*U)).primeFactors ⊆ range U := fun p hp => mem_range.mpr (small p hp)
    have := card_le_card sub
    rw [card_range] at this
    omega
  obtain ⟨p,mem,lp⟩ := big
  obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp mem
  have pp' := Nat.pow_le_pow_left lp 2
  obtain ⟨l,m,nl,before,blk⟩ := band_until h rise pp (ub.trans lp) pd
    (by have := pre _ le_rfl; omega) (growth_of_unbounded hu (10*U) _)
  have base : H ≤ U := by unfold U; omega
  refine ⟨p,l,m,by omega,by omega,pp,blk,?_⟩
  intro i hi
  by_cases low : i ≤ 10*U
  · have := pre _ low
    omega
  rcases eq_or_lt_of_le hi with rfl | lt
  · have := (blk.level _ blk.time.le le_rfl).2
    omega
  exact le_of_not_gt fun high => lt.not_ge (before i (by omega) high.le)

lemma costly_gains (rise : ∀ j, a (j+1) ≤ a j+3) (time : l ≤ m)
    (hd : 0 < D) (bad : ∀ u v, l ≤ u → u ≤ v → v ≤ m → a u + D ≤ a v →
      ∃ i, u ≤ i ∧ i < v ∧ ¬ (d i).Prime)
    (k : ℕ) (gain : a l + k*(D+2) ≤ a m) : k ≤ (composites d l m).card := by
  induction k generalizing l with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [Nat.succ_mul] at gain
    obtain ⟨t,lt,tm,up,top⟩ := split_gain rise time hd (by omega)
    obtain ⟨i,li,it,hi⟩ := bad _ _ le_rfl lt tm up
    have rest := ih tm (fun u v hu hv => bad u v (lt.trans hu) hv) (by omega)
    have sub : insert i (composites d t m) ⊆ composites d l m := by
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact mem_filter.mpr ⟨mem_Ico.mpr ⟨li,it.trans_le tm⟩,hi⟩
      obtain ⟨mem,nb⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨lt.trans (mem_Ico.mp mem).1,(mem_Ico.mp mem).2⟩,nb⟩
    have out : i ∉ composites d t m := fun he => it.not_ge (mem_Ico.mp (mem_filter.mp he).1).1
    have cnt := card_le_card sub
    rw [card_insert_of_notMem out] at cnt
    omega

lemma room (big : 2^(1000*(D+2)) ≤ p) :
    12*((8*(Nat.log 2 p+1)+6)*(D*(p+1)+2)) ≤ p^2 := by
  let t := Nat.log 2 p
  have low : 1000*(D+2) ≤ t := Nat.le_log_of_pow_le (by decide) big
  have pos : 0 < p := lt_of_lt_of_le (by positivity) big
  have high : t^2 ≤ p := (Source.square_le_pow (by omega : 4 ≤ t)).trans
    (Nat.pow_log_le_self 2 pos.ne')
  have h₁ : 12*(8*(t+1)+6) ≤ 300*t := by omega
  have h₂ : D*(p+1)+2 ≤ 2*(D+2)*p := by nlinarith
  have h₃ := Nat.mul_le_mul h₁ h₂
  change 12*((8*(t+1)+6)*(D*(p+1)+2)) ≤ p^2
  rw [← mul_assoc]
  apply h₃.trans
  have step : 600*(D+2)*t ≤ p := by
    rw [sq] at high
    exact (Nat.mul_le_mul_right t ((Nat.mul_le_mul_right (D+2) (by decide : 600 ≤ 1000)).trans low)).trans high
  nlinarith only [Nat.mul_le_mul_right p step]

theorem prime_gain (h : Trace a b d g) (hd : 5 ≤ d 0)
    (rise : ∀ j, a (j+1) ≤ a j+3) (hu : ¬ ∃ M, ∀ j, a j ≤ M)
    (hf : FloorAt a b N C) (safe : NoLow a b R) (H D : ℕ) (pos : 0 < D) :
    ∃ p l m u v, H ≤ l ∧ H ≤ p ∧ p.Prime ∧ Band a b d g p l m ∧
      Spaced a d p l m (gapK C) ∧ (composites d l m).card ≤ 8*(Nat.log 2 p+1)+5 ∧
      l ≤ u ∧ u ≤ v ∧ v ≤ m ∧ a u + D*(p+1) ≤ a v ∧ ∀ i, u ≤ i → i < v → (d i).Prime := by
  obtain ⟨p,l,m,hl,hp,pp,blk,cap⟩ := prefix_bands h hd rise hu
    (H+R+400*gapK C+300+20*(N+5+(b 0+1)*gapK C)+2^(1000*(D+2)))
  have low₁ := Nat.zero_le (2^(1000*(D+2)))
  have low₂ := Nat.zero_le ((b 0+1)*gapK C)
  have low₃ := Nat.zero_le N
  have sp := band_gap h rise hu hf blk pp (by omega) (by omega)
  have count := split_bound h rise hu hf hd blk (by omega) cap (by omega)
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le
  have bound := composite_bound h rise hu safe blk sp (by omega) (by omega) count
  have ex : ∃ u v, l ≤ u ∧ u ≤ v ∧ v ≤ m ∧ a u + D*(p+1) ≤ a v ∧
      ∀ i, u ≤ i → i < v → (d i).Prime := by
    by_contra! bad
    have enough := room (D := D) (p := p) (by omega)
    have := blk.gain
    have cnt := costly_gains (D := D*(p+1)) rise blk.time.le (Nat.mul_pos pos (Nat.succ_pos p)) bad
      (8*(Nat.log 2 p+1)+6) (by omega)
    omega
  obtain ⟨u,v,rest⟩ := ex
  exact ⟨p,l,m,u,v,by omega,by omega,pp,blk,sp,bound,rest⟩

end OddGreedy.PowerTest.Signal
