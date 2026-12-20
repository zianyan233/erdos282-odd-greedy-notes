import Mathlib

/-!
One-step contraction of a prime-power height for fresh odd-greedy steps.
No claim about termination follows from convergence of this rational height.
-/
namespace OddHeight

def J (t : ℕ) : ℚ := if t = 3 then 6/5 else max 1 ((t : ℚ) / 5)

def Q (n : ℕ) : ℚ := ∏ p ∈ n.primeFactors, J (p ^ n.factorization p)

def height (x : ℚ) : ℚ := x * Q x.den

private lemma J_one : J 1 = 1 := by norm_num [J]

private lemma J_ge (t : ℕ) : 1 ≤ J t := by
  unfold J
  split
  · norm_num
  · exact le_max_left _ _

private lemma J_pos (t : ℕ) : 0 < J t := lt_of_lt_of_le zero_lt_one (J_ge _)

private lemma J_lin (t : ℕ) : (t : ℚ)/5 ≤ J t := by
  unfold J
  split
  · subst t
    norm_num
  · exact le_max_right _ _

private lemma J_mono {u v : ℕ} (hv : 0 < v) (h : u ∣ v) : J u ≤ J v := by
  have hle := Nat.le_of_dvd hv h
  by_cases hu : u = 3
  · subst u
    rcases eq_or_ne v 3 with rfl | hne
    · exact le_rfl
    have hs : 6 ≤ v := by omega
    have hq : (6:ℚ) ≤ v := by exact_mod_cast hs
    exact le_trans (by norm_num [J]; linarith) (J_lin v)
  rw [J, if_neg hu]
  exact max_le (J_ge _) ((div_le_div_of_nonneg_right
    (by exact_mod_cast hle) (by norm_num)).trans (J_lin _))

private lemma J_two {t : ℕ} (h : 2 ≤ t) : J t ≤ (t:ℚ)/2 := by
  have hq : (2:ℚ) ≤ t := by exact_mod_cast h
  unfold J
  split
  · subst t
    norm_num
  · exact max_le (by linarith) (by linarith)

private lemma J_three {t : ℕ} (h : 3 ≤ t) : J t ≤ 2*(t:ℚ)/5 := by
  have hq : (3:ℚ) ≤ t := by exact_mod_cast h
  unfold J
  split
  · subst t
    norm_num
  · exact max_le (by linarith) (by linarith)

private lemma J_mul_aux {u v : ℕ} (hu : 2 ≤ u) (hv : 3 ≤ v) :
    J u * J v ≤ J (u*v) := by
  apply le_trans _ (J_lin _)
  have h := mul_le_mul (J_two hu) (J_three hv) (J_pos _).le (by positivity)
  push_cast
  linarith

private lemma J_mul {u v : ℕ} (hu : 0 < u) (hv : 0 < v) : J u * J v ≤ J (u*v) := by
  rcases eq_or_ne u 1 with rfl | hu'
  · simp [J_one]
  rcases eq_or_ne v 1 with rfl | hv'
  · simp [J_one]
  by_cases hv3 : 3 ≤ v
  · exact J_mul_aux (by omega) hv3
  by_cases hu3 : 3 ≤ u
  · rw [mul_comm, Nat.mul_comm]
    exact J_mul_aux (by omega) hu3
  have : u = 2 := by omega
  have : v = 2 := by omega
  subst u v
  norm_num [J]

private lemma J_prod (s : Finset ℕ) (f : ℕ → ℕ) (h : ∀ i ∈ s, 0 < f i) :
    ∏ i ∈ s, J (f i) ≤ J (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp [J_one]
  | @insert i s hs ih =>
    have h' : ∀ j ∈ s, 0 < f j := fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hs, Finset.prod_insert hs]
    exact (mul_le_mul_of_nonneg_left (ih h') (J_pos _).le).trans
      (J_mul (h i (Finset.mem_insert_self _ _)) (Finset.prod_pos h'))

lemma Q_bound {n : ℕ} (hn : n ≠ 0) : Q n ≤ J n := by
  unfold Q
  have h := J_prod n.primeFactors (fun p => p ^ n.factorization p)
    (fun p hp => pow_pos (Nat.pos_of_mem_primeFactors hp) _)
  simpa only [← Nat.prod_primeFactors_pow_factorization hn] using h

lemma Q_pos (n : ℕ) : 0 < Q n := Finset.prod_pos fun _ _ => J_pos _

private lemma Q_on {n : ℕ} {s : Finset ℕ} (h : n.primeFactors ⊆ s) :
    Q n = ∏ p ∈ s, J (p ^ n.factorization p) := by
  apply Finset.prod_subset h
  intro p _ hp
  have h0 : n.factorization p = 0 := by
    apply Finsupp.notMem_support_iff.mp
    simpa using hp
  simp [h0,J_one]

private lemma J_pair {p k i j : ℕ} (hp : 0 < p) (h : k ≤ max i j) :
    J (p^k) ≤ J (p^i) * J (p^j) := by
  rcases le_max_iff.mp h with hi | hj
  · exact (J_mono (pow_pos hp _) (pow_dvd_pow p hi)).trans
      (le_mul_of_one_le_right (J_pos _).le (J_ge _))
  · exact (J_mono (pow_pos hp _) (pow_dvd_pow p hj)).trans
      (le_mul_of_one_le_left (J_pos _).le (J_ge _))

lemma Q_lcm {b d e : ℕ} (hb : b ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (h : e ∣ b.lcm d) : Q e ≤ Q b * Q d := by
  let s := e.primeFactors ∪ b.primeFactors ∪ d.primeFactors
  rw [Q_on (n:=e) (s:=s) (by unfold s; grind),
      Q_on (n:=b) (s:=s) (by unfold s; grind),
      Q_on (n:=d) (s:=s) (by unfold s; grind), ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun _ _ => (J_pos _).le) ?_
  intro p hp
  have hpos : 0 < p := by
    simp only [s, Finset.mem_union] at hp
    rcases hp with (hp|hp)|hp <;> exact Nat.pos_of_mem_primeFactors hp
  apply J_pair hpos
  have hle := (Nat.factorization_le_iff_dvd he (Nat.lcm_ne_zero hb hd)).mpr h
  rw [Nat.factorization_lcm hb hd] at hle
  exact hle p

/-- Sharp rate for a fresh odd digit d at a rational x below one half.
The premise (d-2)*x < 1 is the greedy minimality inequality. -/
theorem contract {x : ℚ} {d : ℕ} (hx : 0 < x) (hx' : x < 1/2)
    (hodd : Odd d) (hmin : ((d : ℚ)-2) * x < 1) (hchoose : 1 ≤ (d:ℚ)*x) :
    height (x - 1/d) < (2/5) * height x := by
  have hd3 : 3 ≤ d := by
    by_contra! h
    have h2 : (d:ℚ) ≤ 2 := by exact_mod_cast (show d ≤ 2 by omega)
    nlinarith
  have hd : 0 < d := by omega
  have hdq : 0 < (d:ℚ) := by positivity
  have hrem : 0 ≤ x-1/d := sub_nonneg.mpr ((div_le_iff₀ hdq).mpr (by linarith))
  have hdiv : (x-1/d).den ∣ x.den.lcm d := by
    simpa only [one_div, Rat.inv_natCast_den_of_pos hd] using Rat.sub_den_dvd_lcm x (1/d)
  have hb := Q_lcm x.den_nz hd.ne' (x-1/d).den_nz hdiv
  have hreal : (x - 1/d) * J d < (2/5) * x := by
    by_cases h3 : d = 3
    · subst d
      norm_num [J]
      linarith
    have hd5 : 5 ≤ d := by obtain ⟨k,hk⟩ := hodd; omega
    have hJ : J d = (d:ℚ)/5 := by
      rw [J, if_neg h3, max_eq_right]
      have : (5:ℚ) ≤ d := by exact_mod_cast hd5
      linarith
    rw [hJ]
    field_simp
    nlinarith
  unfold height
  calc
    _ ≤ (x - 1/d) * (Q x.den * Q d) := mul_le_mul_of_nonneg_left hb hrem
    _ = (x - 1/d) * Q d * Q x.den := by ring
    _ ≤ (x - 1/d) * J d * Q x.den := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Q_bound hd.ne') hrem) (Q_pos _).le
    _ < (2/5) * x * Q x.den := mul_lt_mul_of_pos_right hreal (Q_pos _)
    _ = _ := by ring

#print axioms OddHeight.contract

end OddHeight
