import BurnGeneral

/-!
# First disappearances before a high crossing

The height at the initial cut limits how many of its large primes
can first disappear on a single later step. This holds for every
positive additive rise cap. The two-prime barrier sharpens the result
when the cap is three.
-/

open Finset OddAudit OddSynthesis OddGreedy.Pressure
namespace OddGreedy.Burn
variable {a b d g : ℕ → ℕ} {K Y n i T p : ℕ}

noncomputable def stock (b : ℕ → ℕ) (Y n i : ℕ) := (live b n i).filter (Y ≤ ·)
noncomputable def load (b : ℕ → ℕ) (Y n i : ℕ) := stock b Y n i \ stock b Y n (i+1)
noncomputable def losses (b : ℕ → ℕ) (Y n T : ℕ) :=
  (Ico n T).filter (fun i => (load b Y n i).Nonempty)

theorem mem_load (hp : p ∈ load b Y n i) : p ∈ removed b n i ∧ Y ≤ p := by
  obtain ⟨mem,out⟩ := mem_sdiff.mp hp
  obtain ⟨old,le⟩ := mem_filter.mp mem
  exact ⟨mem_sdiff.mpr ⟨old,fun h => out (mem_filter.mpr ⟨h,le⟩)⟩,le⟩

theorem mem_loss (h : Trace a b d g) (hi : i ∈ losses b Y n T) :
    n ≤ i ∧ i < T ∧ ∃ p, p ∈ (b n).primeFactors ∧ Y ≤ p ∧
      (∀ j, n ≤ j → j ≤ i → p ∣ b j) ∧ Wipe b g i p ∧ Y^2 ≤ g i ∧ g i < a i := by
  obtain ⟨ht,p,hp⟩ := mem_filter.mp hi
  obtain ⟨hn,ht'⟩ := mem_Ico.mp ht
  obtain ⟨gone,le⟩ := mem_load hp
  obtain ⟨mem,_,pers⟩ := mem_live.mp (mem_sdiff.mp gone).1
  have wipe := removed_wipe h hn gone
  refine ⟨hn,ht',p,mem,le,pers,wipe,(Nat.pow_le_pow_left le 2).trans
    (Nat.le_of_dvd (h.gpos i) wipe.1),?_⟩
  have := (h.step i).gap
  have := Nat.mul_le_mul_left (g i) (h.two (i+1))
  omega

theorem product_price {S : Finset ℕ} {G : ℕ}
    (prices : ∀ p ∈ S, p.Prime ∧ p^2 ∣ G) : (∏ p ∈ S, p)^2 ∣ G := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S out ih =>
    have hp := prices p (mem_insert_self _ _)
    have rest (q) (hq : q ∈ S) := prices q (mem_insert_of_mem hq)
    have cop : p.Coprime (∏ q ∈ S, q) := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes hp.1 (rest q hq).1).mpr (by intro e; exact out (e.symm ▸ hq))
    rw [prod_insert out,mul_pow]
    exact ((cop.pow_left 2).pow_right 2).mul_dvd_of_dvd_of_dvd hp.2 (ih rest)

theorem survivors (h : Trace a b d g) (time : n ≤ T)
    (rise : ∀ j, n ≤ j → j < T → a (j+1) ≤ a j+K)
    (high : a n+b n ≤ a T) : (stock b Y n T).card < K := by
  by_contra! many
  have all (p) (hp : p ∈ stock b Y n T) := mem_live.mp (mem_filter.mp hp).1
  have bound := gain h time rise _ many
    (fun p hp => ⟨Nat.prime_of_mem_primeFactors (all p hp).1,(all p hp).2.2⟩)
  have dv : (∏ p ∈ stock b Y n T, p) ∣ b n :=
    (prod_dvd_prod_of_subset _ _ (fun p => p) (fun p hp => (all p hp).1)).trans
      (Nat.prod_primeFactors_dvd _)
  have := Nat.le_of_dvd ((h.apos n).trans (h.proper n)) dv
  omega

/-- Erasing K old primes at once is impossible above the 2K-th
root scale. The bound uses the starting height, regardless of the
number of intervening steps. -/
theorem capacity (h : Trace a b d g) (hn : n ≤ i)
    (rise : ∀ j, n ≤ j → j < i → a (j+1) ≤ a j+K)
    (large : 2*a n ≤ (Y^K)^2) : (load b Y n i).card < K := by
  by_contra! many
  obtain ⟨S,sub,sz⟩ := exists_subset_card_eq many
  let P := ∏ p ∈ S, p
  have down (p) (hp : p ∈ S) := (mem_load (sub hp)).1
  have old (p) (hp : p ∈ S) := mem_live.mp (mem_sdiff.mp (down p hp)).1
  have div : P^2 ∣ g i := product_price fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors (old p hp).1,(removed_wipe h hn (down p hp)).1⟩
  have paid := Nat.le_of_dvd (h.gpos i) div
  have lim : a i < a n + P := gain h hn rise S sz.ge
    (fun p hp => ⟨Nat.prime_of_mem_primeFactors (old p hp).1,(old p hp).2.2⟩)
  have le : Y^K ≤ P := by
    rw [← sz,← prod_const]
    exact prod_le_prod' fun p hp => (mem_load (sub hp)).2
  have price := large.trans (Nat.pow_le_pow_left le 2)
  have tiny : g i < a i := by
    have := (h.step i).gap
    have := Nat.mul_le_mul_left (g i) (h.two (i+1))
    omega
  have := h.two n
  nlinarith

theorem account (time : n ≤ T) (large : 3 < Y)
    (endcap : (stock b Y n T).card < K)
    (cap : ∀ i, n ≤ i → i < T → (load b Y n i).card < K) :
    ((b n).primeFactors.filter (Y ≤ ·)).card ≤ (K-1)*((losses b Y n T).card+1) := by
  have initial : (b n).primeFactors.filter (Y ≤ ·) ⊆ stock b Y n n := by
    intro p hp
    obtain ⟨mem,le⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_live.mpr ⟨mem,by omega,?_⟩,le⟩
    intro j hj hj'
    rw [show j = n by omega]
    exact Nat.dvd_of_mem_primeFactors mem
  have telescope (u) (hu : n ≤ u) (ht : u ≤ T) : (stock b Y n n).card ≤
      (stock b Y n u).card + (K-1)*(losses b Y n u).card := by
    induction u, hu using Nat.le_induction with
    | base => omega
    | succ j hj ih =>
      have dec : stock b Y n (j+1) ⊆ stock b Y n j := by
        intro p hp
        obtain ⟨mem,le⟩ := mem_filter.mp hp
        obtain ⟨mem,lt,pers⟩ := mem_live.mp mem
        exact mem_filter.mpr ⟨mem_live.mpr ⟨mem,lt,fun i hi hi' => pers i hi (by omega)⟩,le⟩
      have delta : (load b Y n j).card + (stock b Y n (j+1)).card = (stock b Y n j).card :=
        card_sdiff_add_card_eq_card dec
      have change : (losses b Y n (j+1)).card = (losses b Y n j).card +
          (if (load b Y n j).Nonempty then 1 else 0) := by
        have out : j ∉ losses b Y n j := fun e => (lt_irrefl j)
          (mem_Ico.mp (mem_filter.mp e).1).2
        unfold losses at *
        rw [Nat.Ico_succ_right_eq_insert_Ico hj,filter_insert]
        split <;> simp [out]
      have bd := cap j hj ht
      have := ih (by omega)
      rw [change,mul_add]
      split
      · rw [mul_one]; omega
      · rename_i hem
        have := not_lt.mp (mt card_pos.mp hem)
        rw [mul_zero]; omega
  have := card_le_card initial
  have := telescope T time le_rfl
  rw [Nat.mul_succ]
  omega

theorem first_losses (h : Trace a b d g) (time : n ≤ T)
    (rise : ∀ j, n ≤ j → j < T → a (j+1) ≤ a j+K)
    (high : a n+b n ≤ a T) (large : 3 < Y) (base : 2*a n ≤ (Y^K)^2) :
    ((b n).primeFactors.filter (Y ≤ ·)).card ≤ (K-1)*((losses b Y n T).card+1) :=
  account time large (survivors h time rise high) fun _ hi ht =>
    capacity h hi (fun j hj hj' => rise j hj (hj'.trans ht)) base

end OddGreedy.Burn
