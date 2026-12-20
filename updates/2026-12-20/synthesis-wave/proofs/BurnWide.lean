import BurnRun

/-!
# Five numerator supports and nearby choice factors on the same stretch

Three disjoint odd peak tests force three distinct labels. A sufficiently
small prime in each label would obstruct the remaining gain. The argument
also handles bounded traces by using a recurrent maximum.
-/

open Finset Filter Erdos282 OddAudit OddSynthesis OddGreedy.Four

namespace OddGreedy.Burn

variable {a b d g : ℕ → ℕ} {s n i T M L R : ℕ}

/-- At the first odd crossing there is a wide window ending at
the crossing or two steps earlier. -/
theorem wide_peak (h : Trace a b d g) (rise : ∀ j ≥ s, a (j+1) ≤ a j + 3)
    (ht : s ≤ T) (low : a s + 18 + 3*R ≤ L) (high : L+3 ≤ a T) :
    ∃ t i, s+6+R ≤ t ∧ t ≤ T ∧ L ≤ a t ∧ a t ≤ L+5 ∧
      (t = i+6 ∨ t = i+4) ∧ Odd (a i) ∧ ¬ ThinAt a i ∧
      ∀ j, s ≤ j → j ≤ t → a j ≤ L+5 := by
  have cross : ∃ t, s ≤ t ∧ Odd (a t) ∧ L ≤ a t := by
    by_cases ho : Odd (a T)
    · exact ⟨T,ht,ho,by omega⟩
    have lt : s < T := lt_of_le_of_ne ht fun e => by rw [e] at low; omega
    have hp := parity h (T-1)
    have up := rise (T-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ T)] at hp up
    rw [Nat.odd_iff] at ho
    exact ⟨T-1,by omega,Nat.odd_iff.mpr (by omega),by omega⟩
  let t := Nat.find cross
  have hs : s ≤ t ∧ Odd (a t) ∧ L ≤ a t := Nat.find_spec cross
  have prior (j) (hj : s ≤ j) (hj' : j < t) (ho : Odd (a j)) : a j < L :=
    lt_of_not_ge fun e => Nat.find_min cross hj' ⟨hj,ho,e⟩
  have bound (j) (hj : s ≤ j) (hj' : j < t) : a j ≤ L+2 := by
    by_cases ho : Odd (a j)
    · have := prior j hj hj' ho; omega
    rcases eq_or_lt_of_le hj with eq|lt
    · rw [← eq]; omega
    have hp := parity h (j-1)
    have up := rise (j-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hp up
    rw [Nat.odd_iff] at ho
    have := prior (j-1) (by omega) (by omega) (Nat.odd_iff.mpr (by omega))
    omega
  have htime : t ≤ T := by
    by_contra! hn
    have := bound T ht hn
    omega
  have after : s+6+R ≤ t := by
    have := walk rise le_rfl hs.1
    omega
  have upper : a t ≤ L+5 := by
    have := bound (t-1) (by omega) (by omega)
    have hu := rise (t-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at hu
    omega
  have nt : ∃ i, (i = t-6 ∨ i = t-6+2) ∧ ¬ ThinAt a i := by
    by_contra! none
    apply no_peak h (t-6) (fun j hj _ => rise j (by omega)) none
    · rw [Nat.sub_add_cancel (by omega : 6 ≤ t)]
      exact hs.2.1
    · rw [Nat.sub_add_cancel (by omega : 6 ≤ t)]
      omega
    intro j hj ho
    rw [Nat.sub_add_cancel (by omega : 6 ≤ t)]
    rcases lt_or_eq_of_le (show t-6+j ≤ t by omega) with lt|eq
    · have := prior _ (by omega) lt ho; omega
    exact le_of_eq (congrArg a eq)
  obtain ⟨i,hi,wide⟩ := nt
  have odd : Odd (a i) := by
    have hp (j) (hj : s+2 ≤ j) (ho : Odd (a j)) : Odd (a (j-2)) := by
      have h₁ := parity h (j-2)
      have h₂ := parity h (j-1)
      rw [show j-2+1 = j-1 by omega] at h₁
      rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at h₂
      rw [Nat.odd_iff] at ho ⊢
      omega
    have h₂ := hp t (by omega) hs.2.1
    have h₄ := hp (t-2) (by omega) h₂
    have h₆ := hp (t-2-2) (by omega) h₄
    rcases hi with eq|eq
    · rwa [show i = t-2-2-2 by omega]
    rwa [show i = t-2-2 by omega]
  refine ⟨t,i,after,htime,hs.2.2,upper,by omega,odd,wide,?_⟩
  intro j hj hj'
  rcases lt_or_eq_of_le hj' with lt|eq
  · have := bound j hj lt; omega
  rwa [eq]

/-- One prime in one of the four choices, with R extra choices on
either side. The prime and the position can depend on the window. -/
def Nearby (a d : ℕ → ℕ) (R i : ℕ) : Prop :=
  ∃ j p, i ≤ j+R ∧ j < i+4+R ∧ p.Prime ∧ p ∣ d j ∧ 6*p^2+216+54*R ≤ a i

set_option maxHeartbeats 1800000 in
theorem blocked (h : Trace a b d g) (rise : ∀ j ≥ n, a (j+1) ≤ a j + 3)
    (test : ∀ i ≥ n, Odd (a i) → ¬ ThinAt a i → Nearby a d R i)
    (low : 3*a n ≤ 2*M) (large : 216+54*R ≤ M) (hit : ∃ t ≥ n, M ≤ a t) : False := by
  obtain ⟨s,T,ns,st,hs,ht,_,ones⟩ := stretch h low (by omega) hit
  have up : ∀ j ≥ s, a (j+1) ≤ a j + 3 := fun j hj => rise j (by omega)
  have pick (L : ℕ) (hl : a s+18+3*R ≤ L) (hu : L ≤ a s+66+15*R) :
      ∃ t j p, s ≤ j ∧ s ≤ t ∧ t ≤ T ∧ L ≤ a t ∧ a t ≤ L+5 ∧
      t ≤ j+6+R ∧ j < t+R ∧ p.Prime ∧ p ∣ d j ∧ 6*p^2+216+54*R ≤ L+5 ∧
      ∀ w, s ≤ w → w ≤ t → a w ≤ L+5 := by
    obtain ⟨t,i,lo,hi,l,u,eq,odd,wide,bd⟩ := wide_peak h up st.le hl (by omega)
    obtain ⟨j,p,hj,hj',pp,pd,small⟩ := test i (by omega) odd wide
    have := bd i (by omega) (by omega)
    exact ⟨t,j,p,by omega,by omega,hi,l,u,by omega,by omega,pp,pd,by omega,bd⟩
  obtain ⟨t,i,p,si,ts,_,lt₁,ut₁,ti,it,pp,pd,ps,bt⟩ := pick (a s+18+3*R) le_rfl (by omega)
  obtain ⟨u,j,q,sj,us,_,lu,uu,uj,ju,pq,qd,qs,bu⟩ := pick (a s+42+9*R) (by omega) (by omega)
  obtain ⟨v,k,r,sk,vs,vt,lv,uv,vk,kv,pr,rd,rs,bv⟩ := pick (a s+66+15*R) (by omega) le_rfl
  have tv : t+6+2*R < u := by
    have le : t ≤ u := le_of_not_gt fun e => by have := bt u us e.le; omega
    have := walk up ts le
    omega
  have uv' : u+6+2*R < v := by
    have le : u ≤ v := le_of_not_gt fun e => by have := bu v vs e.le; omega
    have := walk up us le
    omega
  have vend : v+R ≤ T := by
    have := walk up (show s ≤ v by omega) vt
    omega
  have last := walk up (show s ≤ v by omega) (show v ≤ v+R by omega)
  apply three h up ones si (j := j) (k := k) (by omega) (by omega) kv vend
  intro w hw
  rcases hw with rfl|rfl|rfl
  · exact ⟨p,pp,pd,by omega⟩
  · exact ⟨q,pq,qd,by omega⟩
  exact ⟨r,pr,rd,by omega⟩

end OddGreedy.Burn
