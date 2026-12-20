import AuditR2

/-!
# A local obstruction for the surviving reciprocal gap law

A prime p > 3 dividing either reduced numerator of a period-two word
separates the starts from their entire future residue words. We only
use the labels in the phase immediately before that numerator.
-/

namespace OddAudit.Trace

variable {a b d g : ℕ → ℕ} (h : Trace a b d g)
  (ep : ∀ i, gap a g (i+2) = gap a g i)

include h ep

lemma shift_two (i k : ℕ) :
    a (i+2*k) = a i ∧ g (i+2*k) = g i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show i+2*k.succ = i+2*k+2 by omega]
    have he := (h.periodic_iff 2 0).mp (fun i _ => ep i) (i+2*k) (by omega)
    rw [he.1,he.2]
    exact ih

lemma two_full_dvd (i : ℕ) : g i * a (i+1) ∣ d i ^ 2 + 3 := by
  apply (h.step i).reduced.symm.dvd_of_dvd_mul_left
  rw [h.two_eq ep,mul_assoc]
  exact dvd_mul_left _ _

/-- Neither of the two reduced numerators is divisible by three. -/
theorem two_three (i : ℕ) : ¬ 3 ∣ a i := by
  intro ha
  have hcost := h.two_cost ep i
  have hg : 3 ∣ g (i+1) := by
    have hc := (h.step i).reduced.coprime_dvd_left ha
    apply hc.dvd_of_dvd_mul_left
    rw [mul_right_comm, hcost]
    exact dvd_mul_right _ _
  have hd := h.two_full_dvd ep (i+1)
  have hh : 9 ∣ d (i+1) ^ 2 + 3 := by
    rw [show i+1+1 = i+2 by rfl, (h.shift_two ep i 1).1] at hd
    exact (Nat.mul_dvd_mul hg ha).trans hd
  have he : 3 ∣ d (i+1) ^ 2 := by omega
  have ht := Nat.prime_three.dvd_of_dvd_pow he
  have hx : 9 ∣ d (i+1) ^ 2 := by rw [sq]; exact Nat.mul_dvd_mul ht ht
  omega

/-- In one of the next two phases there must be a numerator prime above three. -/
theorem two_prime (n : ℕ) :
    ∃ i ≥ n, ∃ p : ℕ, Nat.Prime p ∧ 3 < p ∧ p ∣ a (i+1) := by
  have hi : ∃ i ≥ n, Odd (a (i+1)) := by
    have he := h.parity (n+1)
    unfold T at he
    rw [Nat.mul_mod, Nat.odd_iff.mp (h.odd_cost _),
        Nat.mul_mod (cost g (n+1+1)),Nat.odd_iff.mp (h.odd_cost _)] at he
    by_cases ho : Odd (a (n+1))
    · exact ⟨n,le_rfl,ho⟩
    · exact ⟨n+1,by omega,by rw [Nat.odd_iff] at *; omega⟩
  obtain ⟨i,hi,ho⟩ := hi
  have h₂ := h.two (i+1)
  let p := (a (i+1)).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ a (i+1) := Nat.minFac_dvd _
  have hn := h.two_three ep (i+1)
  have hl : 3 < p := by
    have h₂' := hp.two_le
    have ho' := Nat.odd_iff.mp (ho.of_dvd_nat hd)
    by_contra! he
    apply hn
    rwa [show p = 3 by omega] at hd
  exact ⟨i,hi,p,hp,hl,hd⟩

/-- The linear factor multiplying the difference of two inputs at the same phase. -/
def coeff (a d g : ℕ → ℕ) (i j : ℕ) : ℤ :=
  a i * ((d j : ℤ) + d i) - (g i : ℤ) * a (i+1)

lemma secant (i q : ℕ) :
    coeff a d g i (i+2*q) * ((d (i+2*q) : ℤ) - d i) =
    (g i : ℤ) * a (i+1) * ((d (i+2*q+1) : ℤ) - d (i+1)) := by
  have f (j : ℕ) : (a j : ℤ) * ((d j : ℤ) ^ 2 + 3) =
      (d j + (d (j+1) : ℤ)) * g j * a (j+1) := by exact_mod_cast h.two_eq ep j
  have hh := f (i+2*q)
  rw [(h.shift_two ep i q).1,(h.shift_two ep i q).2,show i+2*q+1=i+1+2*q by omega,
    (h.shift_two ep (i+1) q).1,show i+1+2*q=i+2*q+1 by omega] at hh
  unfold coeff
  linear_combination hh - f i

lemma before_unit {i p q : ℕ} (hp : Nat.Prime p) (hl : 3 < p) (hd : p ∣ a (i+1))
    (he : (d (i+2*q) : ZMod p) = d i) :
    IsCoprime (p : ℤ) (coeff a d g i (i+2*q)) := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  have ha : (a i : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    have hc := (h.step i).reduced.coprime_dvd_right (hd.trans (dvd_mul_left _ _))
    exact hp.coprime_iff_not_dvd.mp hc.symm
  have hu : (d i : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    intro h₁
    have h₂ := (hd.trans (dvd_mul_left _ _)).trans (h.two_full_dvd ep i)
    have h₃ := (Nat.dvd_add_iff_right (dvd_pow h₁ (by decide : 2 ≠ 0))).mpr h₂
    exact hl.not_ge (Nat.le_of_dvd (by decide) h₃)
  have ht : (2 : ZMod p) ≠ 0 := by
    have hm : ¬ p ∣ 2 := fun hc => (show 2 < p by omega).not_ge (Nat.le_of_dvd (by decide) hc)
    simpa using (mt (ZMod.natCast_eq_zero_iff 2 p).mp hm)
  rw [(Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold coeff
  push_cast
  rw [he,(ZMod.natCast_eq_zero_iff _ _).mpr hd, mul_zero,sub_zero,← two_mul]
  exact mul_ne_zero ha (mul_ne_zero ht hu)

omit ep in
lemma after_unit {i p : ℕ} (q : ℕ) (hp : Nat.Prime p) (hd : p ∣ a (i+1)) :
    IsCoprime (p : ℤ) (coeff a d g (i+1) (i+1+2*q)) := by
  have hc := (h.step (i+1)).reduced.coprime_dvd_left hd
  have hu := hp.coprime_iff_not_dvd.mp hc
  rw [(Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold coeff
  push_cast
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd,zero_mul,zero_sub,neg_eq_zero,← Nat.cast_mul]
  exact mt (ZMod.natCast_eq_zero_iff _ _).mp hu


lemma before_divides {i p q k : ℕ} (hp : Nat.Prime p) (hl : 3 < p) (hd : p ∣ a (i+1))
    (he : (d (i+2*q) : ZMod p) = d i)
    (hk : (p : ℤ)^k ∣ (d (i+2+2*q) : ℤ) - d (i+2)) :
    (p : ℤ)^(k+1) ∣ (d (i+2*q) : ℤ) - d i := by
  have h₁ : (p : ℤ)^k ∣ (d (i+1+2*q) : ℤ) - d (i+1) := by
    apply (h.after_unit q hp hd).pow_left.dvd_of_dvd_mul_left
    rw [h.secant ep,show i+1+2*q+1 = i+2+2*q by omega]
    exact dvd_mul_of_dvd_right hk _
  apply (h.before_unit ep hp hl hd he).pow_left.dvd_of_dvd_mul_left
  rw [h.secant ep,show i+2*q+1 = i+1+2*q by omega,pow_succ']
  exact mul_dvd_mul (dvd_mul_of_dvd_right (by exact_mod_cast hd) _) h₁

/-- Agreement on k successive matching-phase residues forces agreement
    of the initial labels modulo p^k. The intermediate residues are unused. -/
theorem phase_bound {i p q : ℕ} (hp : Nat.Prime p) (hl : 3 < p) (hd : p ∣ a (i+1))
    (k : ℕ) (he : ∀ n < k, (d (i+2*n+2*q) : ZMod p) = d (i+2*n)) :
    (p : ℤ)^k ∣ (d (i+2*q) : ℤ) - d i := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    apply h.before_divides ep hp hl hd (by simpa using he 0 (by omega))
    refine ih ?_ ?_
    · rw [show i+2+1 = i+1+2*1 by omega,(h.shift_two ep (i+1) 1).1]
      exact hd
    · intro n hn
      rw [show i+2+2*n = i+2*(n+1) by omega]
      exact he (n+1) (by omega)

lemma two_rise (i : ℕ) : b i < b (i+2) := by
  have he : b i * (d i * d (i+1)) = 3 * b (i+2) := by
    rw [← mul_assoc,(h.step i).eq',mul_assoc,(h.step (i+1)).eq',
      ← mul_assoc,h.two_cost ep]
  have h₀ : 0 < b i := (h.apos i).trans (h.proper i)
  have h₁ : 3 < d i * d (i+1) := by
    nlinarith only [h.dlarge i,h.dlarge (i+1)]
  nlinarith only [he,Nat.mul_lt_mul_of_pos_left h₁ h₀]

lemma two_distinct (i q : ℕ) (hq : 0 < q) : d (i+2*q) ≠ d i := by
  have hb : b i < b (i+2*q) := by
    induction q, hq using Nat.le_induction with
    | base => exact h.two_rise ep i
    | succ q _ ih =>
      rw [show i+2*(q+1) = i+2*q+2 by omega]
      exact ih.trans (h.two_rise ep _)
  intro he
  have hh := (h.step (i+2*q)).eq
  rw [(h.shift_two ep i q).1,he,(h.step i).eq,(h.shift_two ep i q).2,
    show i+2*q+1=i+1+2*q by omega,(h.shift_two ep (i+1) q).1] at hh
  omega

/-- Every pair of distinct matching phases eventually separates modulo p. -/
theorem phase_separation {i p q : ℕ} (hp : Nat.Prime p) (hl : 3 < p)
    (hd : p ∣ a (i+1)) (hq : 0 < q) :
    ∃ n : ℕ, (d (i+2*n+2*q) : ZMod p) ≠ d (i+2*n) := by
  by_contra! he
  let D := (d (i+2*q) : ℤ) - d i
  have hn : D ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h.two_distinct ep i q hq)
  have hh : (p : ℤ)^D.natAbs ∣ D := h.phase_bound ep hp hl hd _ (fun n _ => he n)
  have h₁ : p^D.natAbs ∣ D.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hh
  have h₂ := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) h₁
  exact (Nat.lt_two_pow_self (n := D.natAbs)).not_ge ((Nat.pow_le_pow_left hp.two_le _).trans h₂)

/-- One fixed prime defeats every eventual period, with no hypothesis on a generator. -/
theorem no_periodic_residues :
    ∃ p : ℕ, Nat.Prime p ∧ 3 < p ∧ ∀ n q : ℕ, 0 < q →
      ∃ j ≥ n, (d (j+q) : ZMod p) ≠ d j := by
  obtain ⟨i,_,p,hp,hl,hd⟩ := h.two_prime ep 0
  refine ⟨p,hp,hl,fun n q hq => ?_⟩
  have hm : p ∣ a (i+2*n+1) := by
    rw [show i+2*n+1=i+1+2*n by omega,(h.shift_two ep (i+1) n).1]
    exact hd
  obtain ⟨k,hk⟩ := h.phase_separation ep hp hl hm hq
  by_contra! he
  rw [show i+2*n+2*k+2*q=i+2*n+2*k+q+q by omega,he _ (by omega),he _ (by omega)] at hk
  contradiction


/-- A fixed multiple of the reduced divisors in both phases. -/
def base (a : ℕ → ℕ) := 3 * (a 0 * a 1)

lemma divisor_base (i : ℕ) : g i * a (i+1) ∣ base a := by
  have hr : a i * a (i+1) = a 0 * a 1 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [show i.succ+1=i+2*1 by omega, (h.shift_two ep i 1).1,mul_comm]
      exact ih
  apply Nat.mul_dvd_mul
  · rw [← h.two_cost ep i]
    exact dvd_mul_right _ _
  · rw [← hr]
    exact dvd_mul_left _ _

lemma forward_window {p q i t : ℕ}
    (he : (base a : ℤ)^q * p ∣ (d (i+2*t) : ℤ) - d i)
    (u : ℕ) (hu : u ≤ q) :
    (p : ℤ) ∣ (d (i+u+2*t) : ℤ) - d (i+u) := by
  induction u generalizing i q with
  | zero => exact (dvd_mul_left _ _).trans he
  | succ u ih =>
    cases q with
    | zero => omega
    | succ q =>
      have h₀ : (g i : ℤ) * a (i+1) ≠ 0 := by
        have hg := h.gpos i
        have ha := h.apos (i+1)
        positivity
      have hd : (g i : ℤ) * a (i+1) ∣ (base a : ℤ) := by exact_mod_cast h.divisor_base ep i
      have hh : (base a : ℤ)^q * p ∣ (d (i+1+2*t) : ℤ) - d (i+1) := by
        apply (mul_dvd_mul_iff_left h₀).mp
        rw [show i+1+2*t=i+2*t+1 by omega,← h.secant ep]
        rw [pow_succ',mul_assoc] at he
        exact (mul_dvd_mul hd (dvd_refl _)).trans (dvd_mul_of_dvd_right he _)
      rw [show i+u.succ = i+1+u by omega]
      exact ih hh (by omega)

/-- For any sampling stride, one fixed modulus defeats every eventual period
of the sampled labels, even allowing the initial offset to vary. -/
theorem no_sampled_period (q : ℕ) (hq : 0 < q) :
    ∃ M : ℕ, 0 < M ∧ ∀ r n k : ℕ, 0 < k → ∃ j ≥ n,
      (d (r+q*(j+k)) : ZMod M) ≠ d (r+q*j) := by
  obtain ⟨p,hp,_,hb⟩ := h.no_periodic_residues ep
  let M := base a ^ q * p
  have hM : 0 < M := by
    have ha := h.apos 0
    have ha' := h.apos 1
    have h₁ := hp.pos
    unfold M base
    positivity
  refine ⟨M,hM,fun r n k hk => ?_⟩
  by_contra! he
  obtain ⟨u,hu,hn⟩ := hb (r+q*n) (2*(q*k)) (by positivity)
  let j := (u-r)/q
  let v := (u-r)%q
  have hj : n ≤ j := (Nat.le_div_iff_mul_le hq).mpr (by rw [mul_comm]; omega)
  have hv : v ≤ q := (Nat.mod_lt _ hq).le
  have hu' : u = r+q*j+v := by
    have hh := Nat.mod_add_div (u-r) q
    unfold j v
    omega
  have hd : (M : ℤ) ∣ (d (r+q*j+2*(q*k)) : ℤ) - d (r+q*j) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [show r+q*j+2*(q*k)=r+q*(j+k+k) by ring,he _ (by omega),he _ hj,sub_self]
  unfold M at hd
  push_cast at hd
  apply hn
  rw [hu',← sub_eq_zero]
  have hh := h.forward_window ep hd v hv
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hh
  push_cast at hh
  exact hh


/-- Even a deterministic finite process producing the sampled labels modulo
one suitable modulus is impossible. -/
theorem no_finite_model (q : ℕ) (hq : 0 < q) :
    ∃ M : ℕ, 0 < M ∧ ∀ (r : ℕ) {S : Type*} [Finite S] (u : ℕ → S),
    (∀ i j, u i = u j → u (i+1) = u (j+1)) →
    (∀ i j, u i = u j → (d (r+q*i) : ZMod M) = d (r+q*j)) → False := by
  obtain ⟨M,hM,hn⟩ := h.no_sampled_period ep q hq
  refine ⟨M,hM,fun r S _ u hs ho => ?_⟩
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite u
  have go (i j : ℕ) (hlt : i < j) (eq : u i = u j) : False := by
    have hs' (n : ℕ) (hg : i ≤ n) : u (n+(j-i)) = u n := by
      induction n, hg using Nat.le_induction with
      | base => rwa [Nat.add_sub_cancel' hlt.le,eq_comm]
      | succ n _ ih =>
        rw [show n+1+(j-i) = n+(j-i)+1 by omega]
        exact hs _ _ ih
    obtain ⟨n,hg,hne⟩ := hn r i (j-i) (by omega)
    exact hne (ho _ _ (hs' n hg))
  rcases lt_or_gt_of_ne hij with hlt|hlt
  · exact go i j hlt he
  · exact go j i hlt he.symm

/-- In particular an arbitrary finite-dimensional integral polynomial
machine cannot output any arithmetic progression of the period-two labels. -/
theorem no_integer_polynomial {ι : Type*} [Finite ι] (q : ℕ) (hq : 0 < q)
    (r : ℕ) (F : ι → MvPolynomial ι ℤ) (H : MvPolynomial ι ℤ) (z : ℕ → ι → ℤ)
    (hs : ∀ i j, z (i+1) j = MvPolynomial.eval (z i) (F j))
    (ho : ∀ i, (d (r+q*i) : ℤ) = MvPolynomial.eval (z i) H) : False := by
  obtain ⟨M,hM,hn⟩ := h.no_finite_model ep q hq
  let : NeZero M := ⟨hM.ne'⟩
  let f := Int.castRingHom (ZMod M)
  refine hn r (fun i => f ∘ z i) ?_ ?_
  · intro i j he
    funext k
    simp only [Function.comp_apply, hs, MvPolynomial.map_eval f]
    rw [he]
  · intro i j he
    have hh := congrArg f (ho i)
    have hk := congrArg f (ho j)
    rw [MvPolynomial.map_eval f,he,← MvPolynomial.map_eval f,← hk] at hh
    simpa only [f,Int.coe_castRingHom,Int.cast_natCast] using hh

end OddAudit.Trace
#print axioms OddAudit.Trace.two_prime
#print axioms OddAudit.Trace.phase_bound
#print axioms OddAudit.Trace.phase_separation
#print axioms OddAudit.Trace.no_periodic_residues
#print axioms OddAudit.Trace.no_sampled_period
#print axioms OddAudit.Trace.no_finite_model
#print axioms OddAudit.Trace.no_integer_polynomial
