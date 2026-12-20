import Mathlib

/-!
A finite block of odd greedy subtracts a rational u. One may perturb the
starting value from below while preserving the denominator exactly between
the two endpoints. This gives a sharp obstruction for arbitrary positive
weights depending only on the denominator.
-/
namespace OddBlock

def height (Q : ℕ → ℚ) (x : ℚ) : ℚ := x * Q x.den

lemma den_perturb {x : ℚ} {N : ℕ} (hN : 0 < N) (h : x.den ^ 2 ∣ N) :
    (x - 1/(N:ℚ)).den = N := by
  have hd : x.den ∣ N := dvd_trans (dvd_pow_self x.den (by decide : 2 ≠ 0)) h
  have hr : (1 / (N:ℚ)).den = N := by
    rw [one_div, Rat.inv_natCast_den_of_pos hN]
  have hl := Rat.sub_den_dvd_lcm x (1/(N:ℚ))
  rw [hr] at hl
  have hh : N ∣ x.den.lcm (x - 1/(N:ℚ)).den := by
    have := Rat.sub_den_dvd_lcm x (x - 1/(N:ℚ))
    rw [sub_sub_cancel, hr] at this
    exact this
  apply Nat.dvd_antisymm (dvd_trans hl (Nat.lcm_dvd hd (dvd_refl _)))
  apply (Nat.factorization_le_iff_dvd hN.ne' (Rat.den_nz _)).mp
  have h1 := (Nat.factorization_le_iff_dvd (pow_ne_zero _ x.den_nz) hN.ne').mpr h
  rw [pow_two, Nat.factorization_mul x.den_nz x.den_nz] at h1
  have h2 := (Nat.factorization_le_iff_dvd hN.ne'
    (Nat.lcm_ne_zero x.den_nz (Rat.den_nz _))).mpr hh
  rw [Nat.factorization_lcm x.den_nz (Rat.den_nz _)] at h2
  intro p
  have ha := h1 p
  change x.den.factorization p + x.den.factorization p ≤ N.factorization p at ha
  have hb := h2 p
  change N.factorization p ≤ max (x.den.factorization p)
    ((x - 1/(N:ℚ)).den.factorization p) at hb
  omega

variable {ι : Type} [Fintype ι]

/-- An arbitrarily small perturbation to the left keeps the reduced
denominator unchanged across all the prescribed rational subtractions. -/
theorem same_den_between {x L : ℚ} {u : ι → ℚ} (hx : Odd x.den) (hu : ∀ i, Odd (x-u i).den)
    (hL : L < x) :
    ∃ y : ℚ, L < y ∧ y < x ∧ Odd y.den ∧ ∀ i, (y-u i).den = y.den := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/(x-L))
  let R := ∏ i, (x-u i).den
  let D := x.den * R
  let N := D^2 * (2*k+1)
  have hR : 0 < R := Finset.prod_pos (fun _ _ => Rat.den_pos _)
  have hD : 0 < D := Nat.mul_pos x.den_pos hR
  have hN : 0 < N := Nat.mul_pos (pow_pos hD _) (by omega)
  have hkN : k ≤ N := by
    exact le_trans (show k ≤ 2*k+1 by omega)
      (Nat.le_mul_of_pos_left _ (pow_pos hD _))
  have hNq : 0 < (N:ℚ) := by positivity
  have hm : (1:ℚ) / N < x-L := by
    have hgt := hk.trans_le (show (k:ℚ) ≤ N by exact_mod_cast hkN)
    rw [div_lt_iff₀ (sub_pos.mpr hL)] at hgt
    rw [div_lt_iff₀ hNq, mul_comm]
    exact hgt
  have hro : Odd R := Finset.prod_induction (fun i => (x-u i).den) Odd (fun _ _ ha hb => Odd.mul ha hb) odd_one
    (fun i _ => hu i)
  have hdo : Odd D := hx.mul hro
  have hno : Odd N := hdo.pow.mul (show Odd (2*k+1) from ⟨k,rfl⟩)
  have h1 : x.den ^ 2 ∣ N := dvd_trans
    (pow_dvd_pow_of_dvd (show x.den ∣ D from dvd_mul_right _ _) 2) (dvd_mul_right _ _)
  refine ⟨x - 1/(N:ℚ), by linarith, sub_lt_self _ (by positivity), ?_, ?_⟩
  · rwa [den_perturb hN h1]
  · intro i
    have hi : (x-u i).den ∣ R :=
      Finset.dvd_prod_of_mem (fun j => (x-u j).den) (Finset.mem_univ _)
    have h2 : (x-u i).den ^ 2 ∣ N := dvd_trans
      (pow_dvd_pow_of_dvd (dvd_trans hi (show R ∣ D from dvd_mul_left _ _)) 2)
      (dvd_mul_right _ _)
    rw [den_perturb hN h1, sub_right_comm, den_perturb hN h2]

/-- For any finite list of cumulative subtractions on an open interval,
even a choice of stopping time depending on x has exactly the same
feasible factors as the unweighted remainders. -/
theorem sharp [Nonempty ι] {L U : ℚ} {u C : ι → ℚ} (hC : ∀ i, 0 ≤ C i) :
    (∃ Q : ℕ → ℚ, (∀ n, 0 < Q n) ∧
      ∀ x : ℚ, L < x → x < U → Odd x.den → (∀ i, Odd (x-u i).den) →
        ∃ i, height Q (x-u i) ≤ C i * height Q x) ↔
    (∀ x : ℚ, L < x → x < U → Odd x.den → (∀ i, Odd (x-u i).den) →
        ∃ i, x-u i ≤ C i * x) := by
  constructor
  · rintro ⟨Q,hQ,h⟩ x hL hU hx hu
    by_contra! hbad
    obtain ⟨m,_,hm⟩ := Finset.exists_max_image Finset.univ (fun i => u i + C i*x)
      Finset.univ_nonempty
    have hmargin : max L (u m + C m*x) < x := max_lt hL (by linarith [hbad m])
    obtain ⟨y,hy,hyx,hyo,he⟩ := same_den_between hx hu hmargin
    obtain ⟨i,h'⟩ := h y ((le_max_left _ _).trans_lt hy) (hyx.trans hU)
      hyo (fun j => by rw [he]; exact hyo)
    unfold height at h'
    rw [he, ← mul_assoc] at h'
    have hle := le_of_mul_le_mul_right h' (hQ _)
    have hl : u i + C i*x < y :=
      (hm i (Finset.mem_univ _)).trans_lt ((le_max_right _ _).trans_lt hy)
    nlinarith [hC i]
  · intro h
    exact ⟨fun _ => 1, fun _ => zero_lt_one, by simpa [height] using h⟩

#print axioms OddBlock.den_perturb
#print axioms OddBlock.same_den_between
#print axioms OddBlock.sharp

end OddBlock

namespace OddTrunc

def cap (L n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, min (p ^ n.factorization p) L

def rest (p n : ℕ) : ℕ :=
  ∏ q ∈ n.primeFactors.erase p, q ^ n.factorization q

private lemma power_pos {p n : ℕ} (hp : p ∈ n.primeFactors) :
    0 < p ^ n.factorization p := pow_pos (Nat.pos_of_mem_primeFactors hp) _

lemma cap_bound (L n : ℕ) : cap L n ≤ L ^ n.primeFactors.card := by
  simpa [cap] using (Finset.prod_le_prod' (s := n.primeFactors)
    (f := fun p => min (p ^ n.factorization p) L)
    (g := fun _ => L) (fun _ _ => min_le_right _ _))

lemma cap_pos {L n : ℕ} (hL : 0 < L) : 0 < cap L n :=
  Finset.prod_pos fun _ h => lt_min (power_pos h) hL

private lemma cap_on {L n : ℕ} {s : Finset ℕ} (hL : 0 < L)
    (h : n.primeFactors ⊆ s) :
    cap L n = ∏ p ∈ s, min (p ^ n.factorization p) L := by
  apply Finset.prod_subset h
  intro p _ hp
  have h0 : n.factorization p = 0 := by
    apply Finsupp.notMem_support_iff.mp
    simpa using hp
  simp [h0, min_eq_left (show 1 ≤ L by omega)]

private lemma full_on {n : ℕ} {s : Finset ℕ} (hn : n ≠ 0)
    (h : n.primeFactors ⊆ s) : n = ∏ p ∈ s, p ^ n.factorization p := by
  refine (Nat.prod_primeFactors_pow_factorization hn).trans ?_
  apply Finset.prod_subset h
  intro p _ hp
  have h0 : n.factorization p = 0 := by
    apply Finsupp.notMem_support_iff.mp
    simpa using hp
  simp [h0]

private lemma local_cap {L b d g e : ℕ} (hb : 0 < b) (hd : 0 < d)
    (h : b*d = g*e) (hle : e ≤ max b d) :
    min b L * min d L ≤ g * min e L := by
  by_cases he : e ≤ L
  · rw [min_eq_left he, ← h]
    exact Nat.mul_le_mul (min_le_left _ _) (min_le_left _ _)
  rw [min_eq_right (le_of_not_ge he)]
  rcases le_max_iff.mp hle with hl | hl
  · have hgd : d ≤ g := by
      apply le_of_mul_le_mul_left _ hb
      rw [h, mul_comm b]
      exact Nat.mul_le_mul_left _ hl
    rw [mul_comm]
    exact Nat.mul_le_mul ((min_le_left _ _).trans hgd) (min_le_right _ _)
  · have hgb : b ≤ g := by
      apply le_of_mul_le_mul_right _ hd
      rw [h]
      exact Nat.mul_le_mul_left _ hl
    exact Nat.mul_le_mul ((min_le_left _ _).trans hgb) (min_le_right _ _)

/-- The local LCM condition is the one given by Rat.sub_den_dvd_lcm. -/
lemma transfer {L b d g e : ℕ} (hL : 0 < L) (hb : b ≠ 0) (hd : d ≠ 0)
    (h : b*d = g*e) (hle : e ∣ b.lcm d) :
    cap L b * cap L d ≤ g * cap L e := by
  have hge : g * e ≠ 0 := h ▸ mul_ne_zero hb hd
  obtain ⟨hg,he⟩ := mul_ne_zero_iff.mp hge
  let s := b.primeFactors ∪ d.primeFactors ∪ g.primeFactors ∪ e.primeFactors
  rw [cap_on (n:=b) (s:=s) hL (by unfold s; grind),
      cap_on (n:=d) (s:=s) hL (by unfold s; grind),
      cap_on (n:=e) (s:=s) hL (by unfold s; grind)]
  have hfull := full_on (s:=s) hg (by unfold s; grind)
  conv_rhs => lhs; rw [hfull]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod'
  intro p hp
  have hpos : 0 < p := by
    simp only [s, Finset.mem_union] at hp
    rcases hp with ((hp|hp)|hp)|hp <;> exact Nat.pos_of_mem_primeFactors hp
  have hf := congrArg Nat.factorization h
  rw [Nat.factorization_mul hb hd, Nat.factorization_mul hg he] at hf
  have heq : b.factorization p + d.factorization p =
      g.factorization p + e.factorization p := DFunLike.congr_fun hf p
  have he' := (Nat.factorization_le_iff_dvd he (Nat.lcm_ne_zero hb hd)).mpr hle
  rw [Nat.factorization_lcm hb hd] at he'
  have hmax : e.factorization p ≤ max (b.factorization p) (d.factorization p) := he' p
  apply local_cap (pow_pos hpos _) (pow_pos hpos _)
  · rw [← pow_add, ← pow_add, heq]
  · rcases le_max_iff.mp hmax with hh|hh
    · exact le_max_of_le_left (Nat.pow_le_pow_right hpos hh)
    · exact le_max_of_le_right (Nat.pow_le_pow_right hpos hh)

lemma prefix_budget {L : ℕ} {b d g : ℕ → ℕ} (n : ℕ) (hL : 0 < L)
    (hb : ∀ i, b i ≠ 0) (hd : ∀ i, d i ≠ 0)
    (h : ∀ i, b i * d i = g i * b (i+1))
    (hle : ∀ i, b (i+1) ∣ (b i).lcm (d i)) :
    cap L (b 0) * ∏ i ∈ Finset.range n, cap L (d i) ≤
    (∏ i ∈ Finset.range n, g i) * cap L (b n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ← mul_assoc]
    refine (Nat.mul_le_mul_right _ ih).trans ?_
    rw [mul_assoc, mul_assoc]
    exact Nat.mul_le_mul_left _ (transfer hL (hb n) (hd n) (h n) (hle n))

private lemma min_prod {L : ℕ} {s : Finset ℕ} {f : ℕ → ℕ} (hL : 0 < L)
    (hf : ∀ i ∈ s, 0 < f i) :
    min (∏ i ∈ s, f i) L ≤ ∏ i ∈ s, min (f i) L := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hs ih =>
    rw [Finset.prod_insert hs, Finset.prod_insert hs]
    have hfi := hf i (Finset.mem_insert_self _ _)
    have hfs : ∀ j ∈ s, 0 < f j := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hps := Finset.prod_pos hfs
    refine le_trans ?_ (Nat.mul_le_mul_left _ (ih hfs))
    rcases le_total L (f i) with h1|h1
    · rw [min_eq_right h1]
      exact (min_le_right _ _).trans (Nat.le_mul_of_pos_right L (lt_min hps hL))
    rw [min_eq_left h1]
    rcases le_total L (∏ i ∈ s, f i) with h2|h2
    · rw [min_eq_right h2]
      exact (min_le_right _ _).trans (Nat.le_mul_of_pos_left L hfi)
    rw [min_eq_left h2]
    exact min_le_left _ _

lemma large_label {L p n : ℕ} (hL : 0 < L) (hn : L^2 ≤ n) (hp : p ∈ n.primeFactors)
    (hm : ∀ q ∈ n.primeFactors, q ^ n.factorization q ≤ p ^ n.factorization p) :
    L * min (rest p n) L ≤ cap L n := by
  by_cases hh : L ≤ p ^ n.factorization p
  · unfold cap
    rw [← Finset.mul_prod_erase _ _ hp, min_eq_right hh]
    apply Nat.mul_le_mul_left
    exact min_prod hL fun _ h => power_pos (Finset.mem_of_mem_erase h)
  have hn0 : n ≠ 0 := (lt_of_lt_of_le (pow_pos hL _) hn).ne'
  refine (Nat.mul_le_mul_left _ (min_le_right _ _)).trans ?_
  rw [← pow_two]
  refine hn.trans ?_
  unfold cap
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn0]
  apply Finset.prod_le_prod'
  intro q hq
  exact le_min le_rfl ((hm q hq).trans (le_of_not_ge hh))

theorem cofactor_budget {L : ℕ} {b d g p : ℕ → ℕ} (n : ℕ) (hL : 0 < L)
    (hb : ∀ i, b i ≠ 0) (hd : ∀ i, L^2 ≤ d i)
    (h : ∀ i, b i * d i = g i * b (i+1))
    (hle : ∀ i, b (i+1) ∣ (b i).lcm (d i))
    (hp : ∀ i, p i ∈ (d i).primeFactors)
    (hm : ∀ i, ∀ q ∈ (d i).primeFactors,
      q ^ (d i).factorization q ≤ (p i) ^ (d i).factorization (p i)) :
    L^n * ∏ i ∈ Finset.range n, min (rest (p i) (d i)) L ≤
    (∏ i ∈ Finset.range n, g i) * L ^ (b n).primeFactors.card := by
  have hd0 : ∀ i, d i ≠ 0 := fun i => (lt_of_lt_of_le (pow_pos hL _) (hd i)).ne'
  have H := prefix_budget n hL hb hd0 h hle
  refine le_trans ?_ (H.trans (Nat.mul_le_mul_left _ (cap_bound _ _)))
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ (cap_pos hL))
  have := Finset.prod_le_prod' (s:=Finset.range n)
    (fun i _ => large_label hL (hd i) (hp i) (hm i))
  simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] using this

#print axioms OddTrunc.transfer
#print axioms OddTrunc.prefix_budget
#print axioms OddTrunc.large_label
#print axioms OddTrunc.cofactor_budget

end OddTrunc
