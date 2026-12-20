import BurnTurn

/-!
# What must happen before the price of a prime can be paid

Follow a prime p to the first height p². A long middle interval on
this final ascent is uncancelled. All denominators there contain 3
and p, and no other prime up to p/20. All choices avoid every prime
up to p/20. Repeated uncancelled downward turns are compulsory.
-/

open Finset OddAudit OddSynthesis
namespace OddGreedy.Burn
variable {a b d g : ℕ → ℕ} {p n s T l m i k : ℕ}

theorem until_square (h : Trace a b d g) (pp : p.Prime) (pd : p ∣ b n)
    (small : ∀ j, n ≤ j → j < T → a j < p^2) (time : n ≤ T) :
    p ∣ b T := by
  induction T, time using Nat.le_induction with
  | base => exact pd
  | succ j hj ih =>
    have hin := ih (fun i hi hi' => small i hi (by omega))
    have hg := h.gpos j
    have tiny : g j < p^2 := by
      have := (h.step j).gap
      have := Nat.mul_le_mul_left (g j) (h.two (j+1))
      have := small j hj (by omega)
      omega
    have pr := prefixTrace h (j+1)
    have hv := (pp.dvd_iff_one_le_factorization (pr.bpos j (by omega)).ne').mp hin
    apply (pp.dvd_iff_one_le_factorization (pr.bpos _ le_rfl).ne').mpr
    apply pr.preserve (Nat.lt_succ_self j) pp (.inl hv)
    by_contra! big
    exact tiny.not_ge (Nat.le_of_dvd hg ((pp.pow_dvd_iff_le_factorization hg.ne').mpr big))

/-- A reusable count of disjoint forced turns. -/
theorem turns (h : Trace a b d g) (rise : ∀ j, a (j+1) ≤ a j+3)
    (pp : p.Prime) (lp : 3 < p) (time : n ≤ T)
    (pers : ∀ j, n ≤ j → j ≤ T → p ∣ b j)
    (ones : ∀ j, n ≤ j → j < T → g j = 1)
    (high : a n + k*(12*p+16) ≤ a T) :
    ∃ S : Finset ℕ, S.card = k ∧
      (∀ i ∈ S, n ≤ i ∧ i+2 ≤ T ∧ Turn a b g i) ∧
      ∀ i ∈ S, ∀ j ∈ S, i < j → i+2 ≤ j := by
  induction k generalizing n with
  | zero => exact ⟨∅,rfl,by simp,by simp⟩
  | succ k ih =>
    rw [Nat.succ_mul] at high
    have hit : ∃ j, n ≤ j ∧ a n + 12*p + 14 ≤ a j := ⟨T,time,by omega⟩
    let m := Nat.find hit
    have nm : n ≤ m ∧ a n + 12*p + 14 ≤ a m := Nat.find_spec hit
    have mt : m ≤ T := Nat.find_min' hit ⟨time,by omega⟩
    have lt : n < m := lt_of_le_of_ne nm.1 (by intro he; rw [he] at nm; omega)
    have upper : a m ≤ a n + 12*p + 16 := by
      have small : a (m-1) < a n + 12*p + 14 := lt_of_not_ge
        (fun he => Nat.find_min hit (show m-1 < m by omega) ⟨by omega,he⟩)
      have hu := rise (m-1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hu
      omega
    obtain ⟨i,ni,im,hit'⟩ := turn h rise pp lp nm.1
      (fun j hj hj' => pers _ hj (hj'.trans mt)) (fun j hj hj' => ones _ hj (hj'.trans_le mt)) nm.2
    obtain ⟨S,hc,good,sep⟩ := ih mt (fun j hj hj' => pers _ (by omega) hj')
      (fun j hj hj' => ones _ (by omega) hj') (by omega)
    have out : i ∉ S := fun e => by have := (good i e).1; omega
    refine ⟨insert i S,by rw [card_insert_of_notMem out,hc],?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|mem
      · exact ⟨ni,by omega,hit'⟩
      exact ⟨nm.1.trans (good j mem).1,(good j mem).2⟩
    intro j hj r hr lt
    rcases mem_insert.mp hj with rfl|sj <;> rcases mem_insert.mp hr with rfl|sr
    · omega
    · have := (good r sr).1; omega
    · have := (good j sj).1; omega
    exact sep j sj r sr lt

/-- A block of the last rise before first attaining p². -/
structure Band (a b d g : ℕ → ℕ) (p l m : ℕ) : Prop where
  time : l < m
  gain : 12*a l + p^2 ≤ 12*a m
  length : p^2 ≤ 36*(m-l)
  level : ∀ j, l ≤ j → j ≤ m → 3*p^2 ≤ 4*a j+12 ∧ 6*a j ≤ 5*p^2+18
  prime : ∀ j, l ≤ j → j ≤ m → p ∣ b j
  three : ∀ j, l ≤ j → j ≤ m → 3 ∣ b j
  one : ∀ j, l ≤ j → j < m → g j = 1
  avoid : ∀ j, l ≤ j → j ≤ m → ∀ q, q.Prime → 20*q ≤ p → q ∣ b j → q = 3
  rough : ∀ j, l ≤ j → j < m → ∀ q, q.Prime → q ∣ d j → p < 20*q
  falls : ∃ S : Finset ℕ, S.card = p/150 ∧
      (∀ i ∈ S, l ≤ i ∧ i+2 ≤ m ∧ Turn a b g i) ∧
      ∀ i ∈ S, ∀ j ∈ S, i < j → i+2 ≤ j

set_option maxHeartbeats 1800000 in
theorem band_until (h : Trace a b d g) (rise : ∀ j, a (j+1) ≤ a j+3)
    (pp : p.Prime) (lp : 300 ≤ p) (pd : p ∣ b n)
    (low : 3*a n ≤ 2*p^2) (hit : ∃ j ≥ n, p^2 ≤ a j) :
    ∃ l m, n ≤ l ∧ (∀ j ≥ n, p^2 ≤ a j → m ≤ j) ∧ Band a b d g p l m := by
  have big : 300*p ≤ p^2 := by rw [sq]; exact Nat.mul_le_mul_right p lp
  obtain ⟨s,T,ns,st,hs,ht,prior,ones⟩ := stretch h low (by omega) hit
  have pers (j) (hj : s ≤ j) (hj' : j ≤ T) : p ∣ b j :=
    until_square h pp pd (fun i hi hi' => prior _ hi (hi'.trans_le hj')) (by omega)
  let V := (Icc s T).filter fun j => 4*a j ≤ 3*p^2
  have ne : V.Nonempty := ⟨s,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,st.le⟩,by omega⟩⟩
  let l := V.max' ne
  have el : l ∈ V := V.max'_mem ne
  obtain ⟨hl,hl'⟩ := mem_filter.mp el
  obtain ⟨sl,lt⟩ := mem_Icc.mp hl
  have lt' : l < T := lt_of_le_of_ne lt fun e => by rw [e] at hl'; omega
  have above (j) (hj : l < j) (hj' : j ≤ T) : 3*p^2 < 4*a j := by
    by_contra! le
    have : j ≤ l := le_max' V j (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hj'⟩,le⟩)
    omega
  have highl : 3*p^2 ≤ 4*a l + 12 := by
    have := above (l+1) (by omega) lt'
    have := rise l
    omega
  have hit' : ∃ j, l ≤ j ∧ 5*p^2 ≤ 6*a j := ⟨T,lt,by omega⟩
  let m := Nat.find hit'
  have hm : l ≤ m ∧ 5*p^2 ≤ 6*a m := Nat.find_spec hit'
  have mt : m ≤ T := Nat.find_min' hit' ⟨lt,by omega⟩
  have lm : l < m := lt_of_le_of_ne hm.1 fun e => by rw [e] at hl'; omega
  have level (j) (hj : l ≤ j) (hj' : j ≤ m) :
      3*p^2 ≤ 4*a j+12 ∧ 6*a j ≤ 5*p^2+18 := by
    have below (k) (hk : l ≤ k) (hk' : k < m) : 6*a k < 5*p^2 :=
      lt_of_not_ge fun e => Nat.find_min hit' hk' ⟨hk,e⟩
    constructor
    · rcases eq_or_lt_of_le hj with e|e
      · rwa [← e]
      have := above j e (by omega)
      omega
    rcases lt_or_eq_of_le hj' with e|e
    · have := below j hj e; omega
    rw [e]
    have := below (m-1) (by omega) (by omega)
    have hu := rise (m-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hu
    omega
  obtain ⟨u,su,ul,_,_,_,_,dv⟩ := double h rise pp (by omega) sl
    (fun j hj hj' => pers j hj (by omega)) (by omega) (Or.inl rfl)
  have three (j) (hj : l ≤ j) (hj' : j ≤ m) : 3 ∣ b j :=
    dv.trans (persist h ones (by omega) (by omega) (by omega))
  have avoid (j) (hj : l ≤ j) (hj' : j ≤ m) (q : ℕ) (pq : q.Prime)
      (le : 20*q ≤ p) (hd : q ∣ b j) : q = 3 := by
    by_contra he
    have oq := Nat.odd_iff.mp ((h.step j).ob.of_dvd_nat hd)
    have := pq.two_le
    have mem {r} (pr : r.Prime) (lr : 3 < r) (rd : r ∣ b j) : r ∈ Pressure.live b j T :=
      Pressure.mem_live.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,rd,((h.apos j).trans (h.proper j)).ne'⟩,
        lr,fun k hk hk' => rd.trans (persist h ones (by omega) hk hk')⟩
    have bd := Pressure.gain_live h (fun j _ _ => rise j) le_rfl (show j ≤ T by omega)
      (mem pq (by omega) hd) (mem pp (by omega) (pers j (by omega) (by omega))) (by omega)
    have := (level j hj hj').2
    have small : 20*(q*p) ≤ p^2 := by rw [← mul_assoc,sq]; exact Nat.mul_le_mul_right _ le
    rw [mul_assoc] at bd
    omega
  have rough (j) (hj : l ≤ j) (hj' : j < m) (q : ℕ) (pq : q.Prime) (qd : q ∣ d j) :
      p < 20*q := by
    by_contra! le
    have eq := avoid (j+1) (by omega) hj' q pq le
      (enters h ones (by omega) (by omega) (by omega) qd)
    exact fresh h (ones j (by omega) (by omega)) pq qd (eq.symm ▸ three j hj hj'.le)
  have cnt : a l + p/150*(12*p+16) ≤ a m := by
    have mul := Nat.mul_le_mul_right (12*p+16) (show 150*(p/150) ≤ p by omega)
    nlinarith only [hl',hm.2,big,mul]
  have len := walk (n := l) (fun j _ => rise j) le_rfl lm.le
  have before (j) (hj : n ≤ j) (high : p^2 ≤ a j) : m ≤ j :=
    mt.trans (le_of_not_gt fun lt => high.not_gt (prior _ hj lt))
  exact ⟨l,m,by omega,before,lm,by omega,by omega,level,fun j hj hj' => pers j (by omega) (by omega),
    three,fun j hj hj' => ones j (by omega) (by omega),avoid,rough,
    turns h rise pp (by omega) lm.le (fun j hj hj' => pers j (by omega) (by omega))
      (fun j hj hj' => ones j (by omega) (by omega)) cnt⟩

theorem band (h : Trace a b d g) (rise : ∀ j, a (j+1) ≤ a j+3)
    (pp : p.Prime) (lp : 300 ≤ p) (pd : p ∣ b n)
    (low : 3*a n ≤ 2*p^2) (hit : ∃ j ≥ n, p^2 ≤ a j) :
    ∃ l m, n ≤ l ∧ Band a b d g p l m := by
  obtain ⟨l,m,hl,_,bd⟩ := band_until h rise pp lp pd low hit
  exact ⟨l,m,hl,bd⟩

end OddGreedy.Burn
