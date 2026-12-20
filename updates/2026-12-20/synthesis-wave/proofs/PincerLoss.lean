import Pincer
import R2Budget

/-!
# Prime powers cannot erase old denominator primes on a late tail

A vanished prime p has its entire component of the current choice, times
another p, paid by the step cancellation. Combining this with a finite
shifted CRT crossing forces many such prime incidences on non-prime powers.
-/

open Filter Finset Erdos282
namespace OddGreedy.Source.Pincer

variable {a b d g : ℕ → ℕ} {p q j n T : ℕ} {x : ℚ}

/-- A choice with at least two distinct prime divisors, and a component
whose full prime power, times the same prime again, is below the numerator. -/
def smallParts (a d : ℕ → ℕ) (j : ℕ) : Finset ℕ :=
  (d j).primeFactors.filter fun p =>
    1 < (d j).primeFactors.card ∧ p^((d j).factorization p + 1) < a j

def erasedCandidates (a d : ℕ → ℕ) (n T : ℕ) : Finset ℕ :=
  (Ico n T).biUnion (smallParts a d)

theorem erased (h : Prefix a b d g T) (hj : j < T) (ht : 2 ≤ a (j+1))
    (hd : a j ≤ d j) (hp : p.Prime) (hin : p ∣ b j) (hout : ¬ p ∣ b (j+1)) :
    p ∈ smallParts a d j := by
  have hb := (h.bpos j hj.le).ne'
  have hd' := (h.dpos j hj).ne'
  have hg := h.gpos j hj
  have he := (h.bpos (j+1) hj).ne'
  have hsmall : g j < a j := by
    have := Nat.mul_le_mul_left (g j) ht
    have := h.gap j hj
    omega
  have hv := (hp.dvd_iff_one_le_factorization hb).mp hin
  have hz := mt (hp.dvd_iff_one_le_factorization he).mpr hout
  have eq := congrArg (fun y : ℕ => y.factorization p) (h.den j hj)
  simp only [Nat.factorization_mul hb hd', Nat.factorization_mul hg.ne' he,
    Finsupp.add_apply] at eq
  have hpays := (hp.pow_dvd_iff_le_factorization hg.ne').mpr
    (show (d j).factorization p + 1 ≤ (g j).factorization p by omega)
  have hm : p ∣ d j := by
    apply (Nat.Coprime.of_dvd_left hin (h.red j hj.le).symm).dvd_of_dvd_mul_left
    rw [h.num j hj]
    exact dvd_add hin (dvd_mul_of_dvd_left
      ((hp.dvd_iff_one_le_factorization hg.ne').mpr (by omega)) _)
  have pm := Nat.mem_primeFactors.mpr ⟨hp,hm,hd'⟩
  have lt := (Nat.le_of_dvd hg hpays).trans_lt hsmall
  refine mem_filter.mpr ⟨pm,?_,lt⟩
  by_contra! hcard
  have hc := Finset.card_pos.mpr ⟨p,pm⟩
  obtain ⟨q,hq⟩ := card_eq_one.mp (show (d j).primeFactors.card = 1 by omega)
  rw [hq,mem_singleton] at pm
  have heq := Nat.prod_primeFactors_pow_factorization hd'
  rw [hq,← pm,prod_singleton] at heq
  have heq' : d j ≤ p^((d j).factorization p + 1) :=
    heq.le.trans (Nat.pow_le_pow_right hp.pos (by omega))
  omega

private theorem missing (h : Prefix a b d g T)
    (lo : ∀ i ≤ T, 2 ≤ a i) (tall : ∀ j, n ≤ j → j < T → a j ≤ d j)
    (hp : p.Prime) (hin : p ∣ b n) {t : ℕ} (ht : n ≤ t) (hT : t ≤ T)
    (hout : ¬ p ∣ b t) : p ∈ erasedCandidates a d n T := by
  induction t, ht using Nat.le_induction with
  | base => contradiction
  | succ j hj ih =>
    by_cases hh : p ∣ b j
    · exact mem_biUnion.mpr ⟨j,mem_Ico.mpr ⟨hj,hT⟩,
        erased h hT (lo _ hT) (tall _ hj hT) hp hh hout⟩
    exact ih (by omega) hh

/-- At the first crossing of the shifted CRT obstruction one of the
two primes must already have disappeared. Adapted from Pressure.crossing. -/
private theorem hit (h : Prefix a b d g T)
    (rise : ∀ j, n ≤ j → j < T → a (j+1) ≤ a j + 3)
    (time : n ≤ T) (high : a n + 3*b n ≤ a T)
    (hp : p ∈ (b n).primeFactors) (hq : q ∈ (b n).primeFactors)
    (hl : 3 < p) (hpq : p < q) :
    ∃ t, n ≤ t ∧ t ≤ T ∧ (¬ p ∣ b t ∨ ¬ q ∣ b t) := by
  obtain ⟨pp,hp',hb⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨pq,hq',_⟩ := Nat.mem_primeFactors.mp hq
  obtain ⟨z,hz,hmax,hz₁,hz₂,hz₃⟩ := Budget.shifted (a n) pp pq hl hpq
  have hprod := Nat.le_of_dvd (Nat.pos_of_ne_zero hb)
    (((Nat.coprime_primes pp pq).mpr hpq.ne).mul_dvd_of_dvd_of_dvd hp' hq')
  have he : ∃ i, n ≤ i ∧ z ≤ a i :=
    ⟨T,time,hmax.trans (by rw [mul_assoc 3]; omega)⟩
  let t := Nat.find he
  have ht : t ≤ T := Nat.find_min' he ⟨time,hmax.trans (by rw [mul_assoc 3]; omega)⟩
  have hs : n ≤ t ∧ z ≤ a t := Nat.find_spec he
  have hnt : n < t := lt_of_le_of_ne hs.1 (fun e => by have := congrArg a e; omega)
  have prior (j) (hj : n ≤ j) (hj' : j < t) : a j < z :=
    lt_of_not_ge (fun h' => Nat.find_min he hj' ⟨hj,h'⟩)
  have hm : ¬ p ∣ b t ∨ ¬ q ∣ b t := by
    by_contra! both
    have up := rise (t-1) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at up
    have below := prior (t-1) (by omega) (by omega)
    have h₁ : a t ≠ z := fun e => Nat.not_coprime_of_dvd_of_dvd pp.one_lt
      (e.symm ▸ hz₁) both.1 (h.red t ht)
    have h₂ : a t ≠ z+1 := fun e => Nat.not_coprime_of_dvd_of_dvd pq.one_lt
      (e.symm ▸ hz₂) both.2 (h.red t ht)
    have h₃ : 3 ∣ a (t-1) := by omega
    have h₄ : 3 ∣ a t := by omega
    have hs' := h.num (t-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at hs'
    have h₅ : 3 ∣ b (t-1) := by
      apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right h₄ (g (t-1)))).mpr
      rw [← hs']
      exact dvd_mul_of_dvd_left h₃ _
    exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3) h₃ h₅ (h.red _ (by omega))
  exact ⟨t,hs.1,ht,hm⟩

/-- The finite crossing costs all but at most one prime above three.
A label may pay for several such primes. -/
theorem loss_cover (h : Prefix a b d g T) (lo : ∀ i ≤ T, 2 ≤ a i)
    (tall : ∀ j, n ≤ j → j < T → a j ≤ d j)
    (up : ∀ j, n ≤ j → j < T → a (j+1) ≤ a j + 3)
    (time : n ≤ T) (high : a n + 3*b n ≤ a T) :
    (b n).primeFactors.card ≤ (erasedCandidates a d n T).card + 3 := by
  let S := (b n).primeFactors \ (erasedCandidates a d n T ∪ {2,3})
  have data (p) (hp : p ∈ S) :
      p ∈ (b n).primeFactors ∧ 3 < p ∧ p ∉ erasedCandidates a d n T := by
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hp
    have := (Nat.prime_of_mem_primeFactors hm).two_le
    simp only [mem_union,mem_insert,mem_singleton,not_or] at hn
    exact ⟨hm,by omega,hn.1⟩
  have unique (p q) (hp : p ∈ S) (hq : q ∈ S) (lt : p < q) : False := by
    obtain ⟨hp',hl,h₁⟩ := data p hp
    obtain ⟨hq',_,h₂⟩ := data q hq
    obtain ⟨t,ht,ht',hh⟩ := hit h up time high hp' hq' hl lt
    rcases hh with hh|hh
    · exact h₁ (missing h lo tall (Nat.prime_of_mem_primeFactors hp')
        (Nat.dvd_of_mem_primeFactors hp') ht ht' hh)
    · exact h₂ (missing h lo tall (Nat.prime_of_mem_primeFactors hq')
        (Nat.dvd_of_mem_primeFactors hq') ht ht' hh)
  have hs : S.card ≤ 1 := card_le_one.mpr fun p hp q hq =>
    le_antisymm (le_of_not_gt (unique q p hq hp)) (le_of_not_gt (unique p q hp hq))
  have v := le_card_sdiff (erasedCandidates a d n T ∪ {2,3}) (b n).primeFactors
  have w := card_union_le (erasedCandidates a d n T) ({2,3} : Finset ℕ)
  rw [show ({2,3} : Finset ℕ).card = 2 by decide] at w
  unfold S at hs
  omega

/-- The height prerequisite is automatic on a sufficiently late prefix,
without any rise assumption. -/
theorem tall_label (h : Prefix a b d g T) (hd : 5 ≤ d 0) (hj : j < T)
    (hl : a 0 + 5 ≤ j) : a j ≤ d j := by
  have hj' : j-1+1 = j := by omega
  have hg := h.label_growth (i := j-1) hd (by omega)
  rw [hj'] at hg
  have hh : j + a 0 ≤ 2^(j-1) := by
    apply le_trans _ (square_le_pow (by omega : 4 ≤ j-1))
    have : 2*j ≤ (j-1)^2 := by nlinarith only [hj',show 4 ≤ j-1 by omega]
    omega
  have h₁ := h.take hj.le
  calc
    _ ≤ cost g j * a j := Nat.le_mul_of_pos_left _ h₁.cost_pos
    _ ≤ 2^j * a 0 := h₁.budget
    _ ≤ 2^j * 2^(a 0) := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ = 2^(j + a 0) := (pow_add _ _ _).symm
    _ ≤ 2^(2^(j-1)) := Nat.pow_le_pow_right (by decide) hh
    _ ≤ _ := by omega

/-- The support and loss estimates at one crossing, on the actual recursion.
Rises are restricted only on the interval between the two cuts. -/
theorem upstream_loss {t : ℕ} (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den)
    (bad : ¬ (greedyUnitFractionRem {j | Odd j} x =ᶠ[atTop] 0))
    (hn : A x 0 + 5 ≤ n) (ht : n + A x 0 ≤ 2^t)
    (up : ∀ j, n ≤ j → j < T → A x (j+1) ≤ A x j + 3)
    (time : n ≤ T) (high : A x n + 3*B x n ≤ A x T) :
    n ≤ (B x n).primeFactors.card + (t+1) ∧
    (B x n).primeFactors.card ≤ (erasedCandidates (A x) (labels x) n T).card + 3 := by
  obtain ⟨g,hd,h,_⟩ := actual hx ho bad
  have hc : cost g n ≤ 2^(2^t) := calc
    _ ≤ 2^n * A x 0 := (h n).cost_le
    _ ≤ 2^n * 2^(A x 0) := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ = 2^(n + A x 0) := (pow_add _ _ _).symm
    _ ≤ 2^(2^t) := Nat.pow_le_pow_right (by decide) ht
  refine ⟨?_,loss_cover (h T) (fun i _ =>
    Forced.two_inf hx ho bad (show 6 ≤ 8+i by omega))
    (fun j hj hj' => tall_label (h T) hd hj' (hn.trans hj)) up time high⟩
  have h₀ := coprime_bonus (h n) hd hc ∅ (empty_subset _) (by simp)
  simpa using h₀

/-- A finite set of possible bases for the small components forces
bounded numerators. Both conditions may start arbitrarily late. -/
theorem bounded_of_smallParts (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den)
    (N : ℕ) (up : ∀ j ≥ N, A x (j+1) ≤ A x j + 3)
    (S : Finset ℕ) (control : ∀ j ≥ N, smallParts (A x) (labels x) j ⊆ S) :
    ∃ H, ∀ i, A x i ≤ H := by
  have h : ¬ (∀ N H, ∃ j ≥ N, H ≤ A x j) := by
    intro grow
    have bad : ¬ (greedyUnitFractionRem {j | Odd j} x =ᶠ[atTop] 0) := by
      intro hz
      obtain ⟨k,hk⟩ := eventually_atTop.mp hz
      obtain ⟨j,hj,hp⟩ := grow k 1
      have he : greedyUnitFractionRem {i | Odd i} x (8+j) = 0 := hk (8+j) (by omega)
      simp [A,Forced.U,Forced.num,he] at hp
    let t := N + S.card + A x 0 + 10
    let n := 2*t
    have h₁ : N ≤ n ∧ A x 0 + 5 ≤ n ∧ S.card + 3 + (t+1) < n := by
      unfold n t
      omega
    have h₂ : n + A x 0 ≤ 2^t := by
      apply le_trans _ (square_le_pow (show 4 ≤ t by unfold t; omega))
      unfold n
      nlinarith only [show A x 0 + 10 ≤ t by unfold t; omega, Nat.zero_le (A x 0)]
    obtain ⟨T,ht,hh⟩ := grow n (A x n + 3*B x n)
    have hsub : erasedCandidates (A x) (labels x) n T ⊆ S := by
      intro p hp
      obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hp
      exact control j (h₁.1.trans (mem_Ico.mp hj).1) hp
    obtain ⟨ha,hb⟩ := upstream_loss hx ho bad h₁.2.1 h₂
      (fun j hj _ => up j (h₁.1.trans hj)) ht hh
    have := card_le_card hsub
    omega
  push Not at h
  obtain ⟨k,K,hk⟩ := h
  refine ⟨K + ∑ j ∈ range k, A x j,fun i => ?_⟩
  rcases lt_or_ge i k with hi|hi
  · exact le_trans (single_le_sum (f := A x) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi))
      (Nat.le_add_left _ _)
  · exact (hk i hi).le.trans (Nat.le_add_right _ _)

/-- In particular, the prime-power branch has bounded numerators. -/
theorem bounded_of_prime_powers (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den)
    (N : ℕ) (up : ∀ j ≥ N, A x (j+1) ≤ A x j + 3)
    (pp : ∀ j ≥ N, IsPrimePow (labels x j)) :
    ∃ H, ∀ i, A x i ≤ H := by
  apply bounded_of_smallParts hx ho N up ∅
  intro j hj p hp
  have := isPrimePow_iff_card_primeFactors_eq_one.mp (pp j hj)
  have := (mem_filter.mp hp).2.1
  omega

#print axioms erased
#print axioms loss_cover
#print axioms tall_label
#print axioms upstream_loss
#print axioms bounded_of_smallParts
#print axioms bounded_of_prime_powers
end OddGreedy.Source.Pincer
