import DeepBand

/-!
# Locating the selected primes on an actual trajectory

The filter removing the first t possible integers keeps even the lowest
admissible band high enough to dominate any fixed power of the cut index.
-/

open Finset Filter Erdos282 OddAudit OddGreedy.Burn OddGreedy.Pressure
namespace OddGreedy.Deep
variable {a b d g : ℕ → ℕ} {p q w s n t L : ℕ} {x : ℚ}

theorem old_top (h : Trace a b d g) (n : ℕ) {i : ℕ} (mem : i ∈ (b n).primeFactors) :
    i < tower (n+(b 0+1)) := by
  have le := Nat.le_of_dvd ((h.apos n).trans (h.proper n))
    (Nat.dvd_of_mem_primeFactors mem)
  have step := height h n
  calc
    i < (b 0+1)^(2^n) := by omega
    _ ≤ tower (b 0+1)^(2^n) := Nat.pow_le_pow_left (tower_base _).le _
    _ = tower (n+(b 0+1)) := by unfold tower; rw [← pow_mul,← pow_add,add_comm]

theorem support_size (hx : x ∈ Set.Ioo 0 1)
    (bad : ¬ (greedyUnitFractionRem {j | Odd j} x =ᶠ[atTop] 0))
    (ht : 64*q+s+49+x.num.toNat ≤ t) (hn : n = 16*q*(4*t)) :
    n ≤ ((B x s n).primeFactors.filter (t ≤ ·)).card + 2*t+11 := by
  have large : s+n+49+x.num.toNat ≤ 2^t := by
    have le := Nat.mul_le_mul_right t ht
    have one := Nat.le_mul_of_pos_right (s+49+x.num.toNat) (show 0 < t by omega)
    apply le_trans _ (square_exp (show 4 ≤ t by omega))
    nlinarith only [le,one,hn]
  have rk := rank hx bad large
  let S := (B x s n).primeFactors
  have sub : S ⊆ range t ∪ S.filter (t ≤ ·) := by
    intro i hi
    rcases lt_or_ge i t with lt|ge
    · exact mem_union.mpr (.inl (mem_range.mpr lt))
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨hi,ge⟩))
  have count := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at count
  unfold S at count
  omega

set_option maxHeartbeats 600000 in
theorem supply (hx : x ∈ Set.Ioo 0 1)
    (bad : ¬ (greedyUnitFractionRem {j | Odd j} x =ᶠ[atTop] 0))
    (h : Trace (A x s) (B x s) d g)
    (rate : p+2*w < 2*q) (hl : 16*q ≤ L)
    (ht : 64*q+s+49+x.num.toNat + 16*q*(B x s 0+1) + tower (16*q*L) ≤ t)
    (hn : n = 16*q*(4*t)) :
    ∃ m > L, t < tower (16*q*m) ∧
      ∃ V ⊆ (B x s n).primeFactors, V.card = (8*p+1)*m ∧
      ∀ y ∈ V, tower ((16*w+2)*m) ≤ y ∧ y < tower (16*q*m) ∧ t ≤ y := by
  have hq : 1 ≤ 16*q := by omega
  let S := (B x s n).primeFactors.filter (t ≤ ·)
  let U := 4*t + (B x s 0+1)
  have sz : n ≤ S.card + 2*t+11 := support_size hx bad (by omega) hn
  have big : (16*q-1)*U < S.card := by
    have eq : (16*q-1)*U + U = n + 16*q*(B x s 0+1) := by
      rw [← Nat.succ_mul,show (16*q-1).succ = 16*q by omega,hn]
      unfold U
      rw [mul_add]
    unfold U at *
    omega
  have low (y) (hy : y ∈ S) : tower (16*q*L) ≤ y :=
    (show tower (16*q*L) ≤ t by omega).trans (mem_filter.mp hy).2
  have high (y) (hy : y ∈ S) : y < tower (16*q*U) := by
    apply (old_top h n (mem_filter.mp hy).1).trans_le
    apply tower_mono
    unfold U
    rw [mul_add,← hn]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hq) _
  obtain ⟨m,lm,V,sub,eq,band⟩ := select rate hl big low high
  have pos : 0 < V.card := by rw [eq]; exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨y,hy⟩ := card_pos.mp pos
  exact ⟨m,lm,(mem_filter.mp (sub hy)).2.trans_lt (band y hy).2,V,
    fun z hz => (mem_filter.mp (sub hz)).1,eq,fun z hz => ⟨(band z hz).1,(band z hz).2,(mem_filter.mp (sub hz)).2⟩⟩

end OddGreedy.Deep
