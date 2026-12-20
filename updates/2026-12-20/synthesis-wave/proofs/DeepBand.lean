import DeepBudget

/-!
# A band of primes selected by maximizing a counting function

The upper and lower limits are powers of two with double logarithms
proportional to the same free integer. No distribution theorem is used.
-/

open Finset Filter Erdos282 OddAudit OddGreedy.Burn
namespace OddGreedy.Deep
variable {p q w r h L : ℕ} {S : Finset ℕ}

def tower (i : ℕ) := 2^(2^i)
def below (S : Finset ℕ) (r i : ℕ) := S.filter (· < tower (r*i))

theorem tower_mono : Monotone tower := fun _ _ le =>
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) le)

theorem tower_ll (i : ℕ) : ll (tower i) = i := by
  unfold ll tower
  rw [Nat.log_pow (by decide),Nat.log_pow (by decide)]

theorem tower_base (i : ℕ) : i < tower i :=
  Nat.lt_two_pow_self.trans Nat.lt_two_pow_self

theorem maximize {U : ℕ}
    (big : (r-1)*U < S.card)
    (low : ∀ x ∈ S, tower (r*L) ≤ x) (high : ∀ x ∈ S, x < tower (r*U)) :
    ∃ h > L, ∀ j ≤ h, (r-1)*h + (below S r j).card ≤
      (below S r h).card + (r-1)*j := by
  let f := fun i => (below S r i).card - (r-1)*i
  obtain ⟨h,mem,best⟩ := exists_max_image (range (U+1)) f
    (nonempty_range_iff.mpr (by omega))
  have all' : below S r U = S := filter_true_of_mem (by exact high)
  have pos := best U (mem_range.mpr (Nat.lt_succ_self U))
  unfold f at pos
  rw [all'] at pos
  refine ⟨h,?_,?_⟩
  · by_contra! le
    have empty : below S r h = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨hs,lt⟩ := mem_filter.mp hx
      exact lt.not_ge ((tower_mono (Nat.mul_le_mul_left _ le)).trans (low x hs))
    rw [empty,card_empty] at pos
    omega
  intro j jh
  have := best j (mem_range.mpr (jh.trans_lt (mem_range.mp mem)))
  unfold f at this
  omega

set_option maxHeartbeats 600000 in
theorem band_size (rate : p+2*w < 2*q) (hh : 16*q ≤ h) :
    ∃ j ≤ h, (16*w+2)*h ≤ 16*q*j ∧
      (16*q-1)*j + (8*p+1)*h ≤ (16*q-1)*h := by
  have hq : 0 < q := by omega
  have rp : 0 < 16*q := by omega
  let j := (16*w+2)*h / (16*q) + 1
  have bounds : (16*w+2)*h ≤ 16*q*j ∧ 16*q*j ≤ (16*w+2)*h+16*q := by
    have dm := Nat.div_add_mod ((16*w+2)*h) (16*q)
    have lt := Nat.mod_lt ((16*w+2)*h) rp
    unfold j
    rw [mul_add,mul_one]
    omega
  have gap : (16*w+2)*h + (8*p+6)*h ≤ 16*q*h := by
    rw [← add_mul]
    exact Nat.mul_le_mul_right h (by omega)
  have lower : (8*p+6)*h = (8*p+1)*h + 5*h := by ring
  have jh : j ≤ h := Nat.le_of_mul_le_mul_left (by omega : 16*q*j ≤ 16*q*h) rp
  refine ⟨j,jh,bounds.1,?_⟩
  have full : (16*q-1)*h + h = 16*q*h := by
    rw [← Nat.succ_mul,show (16*q-1).succ = 16*q by omega]
  have short : (16*q-1)*j ≤ 16*q*j := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  omega

theorem select {U : ℕ} (rate : p+2*w < 2*q) (hl : 16*q ≤ L)
    (big : (16*q-1)*U < S.card)
    (low : ∀ x ∈ S, tower (16*q*L) ≤ x) (high : ∀ x ∈ S, x < tower (16*q*U)) :
    ∃ h > L, ∃ V ⊆ S, V.card = (8*p+1)*h ∧
      ∀ x ∈ V, tower ((16*w+2)*h) ≤ x ∧ x < tower (16*q*h) := by
  obtain ⟨h,lh,best⟩ := maximize big low high
  obtain ⟨j,jh,lo,sz⟩ := band_size rate (hl.trans lh.le)
  have := best j jh
  have count : (8*p+1)*h ≤ ((below S (16*q) h) \ (below S (16*q) j)).card :=
    le_trans (by omega) (le_card_sdiff _ _)
  obtain ⟨V,sub,eq⟩ := exists_subset_card_eq count
  have mem (x) (hx : x ∈ V) := mem_filter.mp (mem_sdiff.mp (sub hx)).1
  refine ⟨h,lh,V,fun x hx => (mem x hx).1,eq,?_⟩
  intro x hx
  refine ⟨(tower_mono lo).trans (le_of_not_gt ?_),(mem x hx).2⟩
  exact fun lt => (mem_sdiff.mp (sub hx)).2 (mem_filter.mpr ⟨(mem x hx).1,lt⟩)

end OddGreedy.Deep
