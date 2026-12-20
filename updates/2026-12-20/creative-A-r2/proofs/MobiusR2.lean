import AuditR2

/-!
Rigidity for rational one-variable projective dynamics of the odd greedy gaps.
The determinant argument uses the unreduced numerators of AuditR2.
-/

namespace OddProjective
open OddAudit

variable {a b d g : ℕ → ℕ}

private lemma int_of_powers {x : ℚ} {z : ℤ} (hz : z ≠ 0)
    (H : ∀ n : ℕ, ∃ w : ℤ, x ^ n * z = (w : ℚ)) : ∃ k : ℤ, x = k := by
  refine ⟨x.num, ((Rat.den_eq_one_iff _).mp ?_).symm⟩
  obtain ⟨w,hw⟩ := H z.natAbs
  have he : x ^ z.natAbs = Rat.divInt w z := by
    rw [Rat.divInt_eq_div]
    exact (eq_div_iff (by exact_mod_cast hz)).mpr hw
  have hd := Rat.den_dvd w z
  rw [← he, Rat.den_pow] at hd
  have hd' : x.den ^ z.natAbs ∣ z.natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr hd
  by_contra hn
  have hge : 2 ≤ x.den := by have := x.den_pos; omega
  exact (Nat.lt_two_pow_self (n := z.natAbs)).not_ge
    ((Nat.pow_le_pow_left hge _).trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hd'))

private lemma int_of_zero {u : ℕ → ℤ} {x : ℚ} {y : ℤ}
    (u0 : u 0 = 0) (u1 : u 1 ≠ 0)
    (H : ∀ i, (u (i+2) : ℚ) = x * u (i+1) + y * u i) : ∃ k : ℤ, x = k := by
  have I (n i : ℕ) : ∃ w : ℤ, x ^ n * u i = (w : ℚ) := by
    induction n generalizing i with
    | zero => exact ⟨u i, by simp⟩
    | succ n ih =>
      cases i with
      | zero => exact ⟨0, by simp [u0]⟩
      | succ i =>
        obtain ⟨v, hv⟩ := ih (i+2)
        obtain ⟨w, hw⟩ := ih i
        refine ⟨v-y*w, ?_⟩
        push_cast
        rw [← hv, ← hw, H, pow_succ]
        ring
  exact int_of_powers u1 (fun n => I n 1)

/-- For an integer recurrence of true order two, *rational* coefficients are integral. -/
theorem integral_coeffs (t : ℕ → ℤ) (ht : t 0 * t 2 - t 1 * t 1 ≠ 0)
    {x y : ℚ} (H : ∀ i, (t (i+2) : ℚ) = x * t (i+1) + y * t i) :
    (∃ m : ℤ, x = m) ∧ (∃ n : ℤ, y = n) := by
  let D (i : ℕ) := t i * t (i+2) - t (i+1) * t (i+1)
  have step (i : ℕ) : (D (i+1) : ℚ) = (-y) * D i := by
    unfold D
    push_cast
    rw [H (i+1), H i]
    ring
  have power (i : ℕ) : (-y) ^ i * D 0 = (D i : ℚ) := by
    induction i with
    | zero => simp
    | succ i ih => rw [step, ← ih, pow_succ]; ring
  obtain ⟨m, hm⟩ := int_of_powers (x := -y) (z := D 0) ht (fun i => ⟨D i, power i⟩)
  have hy : y = ((-m : ℤ) : ℚ) := by push_cast; linarith
  refine ⟨?_, -m, hy⟩
  let u (i : ℕ) := t 0 * t (i+1) - t 1 * t i
  refine int_of_zero (u := u) (y := -m) (by simp [u,mul_comm]) ht ?_
  intro i
  unfold u
  simp only [Int.cast_mul, Int.cast_sub]
  rw [← hy, show i+2+1=i+1+2 by omega, H (i+1), H i]
  ring

private lemma adjacent_odd (h : Trace a b d g) (i : ℕ) :
    Odd ((T a g (i+2) : ℤ) * T a g i - T a g (i+1) * T a g (i+1)) := by
  have h0 := h.parity i
  have h1 : T a g (i+1) % 2 + T a g (i+2) % 2 = 1 := h.parity (i+1)
  rw [Int.odd_iff, Int.sub_emod, Int.mul_emod, Int.mul_emod (T a g (i+1) : ℤ)]
  rcases (show (T a g (i+1) : ℤ) % 2 = 0 ∨ (T a g (i+1) : ℤ) % 2 = 1 by omega) with e|e
  · rw [e,show (T a g (i+2) : ℤ) % 2 = 1 by omega,show (T a g i : ℤ) % 2 = 1 by omega]
    decide
  · rw [e,show (T a g (i+2) : ℤ) % 2 = 0 by omega,show (T a g i : ℤ) % 2 = 0 by omega]
    decide

theorem gap_coeffs (h : Trace a b d g) {x y : ℚ}
    (H : ∀ i, gap a g (i+1) * gap a g i = x * gap a g i + y) :
    (∃ m : ℤ, x = m) ∧ (∃ n : ℤ, y = n) := by
  apply integral_coeffs (fun i => T a g i)
  · rw [mul_comm (↑(T a g 0) : ℤ)]
    have he := Int.odd_iff.mp (adjacent_odd h 0)
    intro hz
    rw [hz] at he
    contradiction
  intro i
  have he := H i
  rw [h.gap_T, h.gap_T] at he
  have p : (0 : ℚ) < T a g i := by exact_mod_cast h.tpos i
  have q : (0 : ℚ) < T a g (i+1) := by exact_mod_cast h.tpos (i+1)
  field_simp at he
  push_cast
  linarith

private lemma delta_even (h : Trace a b d g) (i : ℕ) :
    Even ((T a g (i+3) : ℤ) * T a g i - T a g (i+1) * T a g (i+2)) := by
  have h0 := h.parity i
  have h1 : T a g (i+1) % 2 + T a g (i+2) % 2 = 1 := h.parity (i+1)
  have h2 : T a g (i+2) % 2 + T a g (i+3) % 2 = 1 := h.parity (i+2)
  rw [Int.even_iff, Int.sub_emod, Int.mul_emod, Int.mul_emod (T a g (i+1) : ℤ)]
  rcases (show (T a g (i+1) : ℤ) % 2 = 0 ∨ (T a g (i+1) : ℤ) % 2 = 1 by omega) with e|e
  · rw [e,show (T a g (i+3) : ℤ) % 2 = 0 by omega]
    simp
  · rw [e,show (T a g i : ℤ) % 2 = 0 by omega,show (T a g (i+2) : ℤ) % 2 = 0 by omega]
    simp

private lemma four_dvd (h : Trace a b d g) (k : ℤ)
    (eq : (gap a g 2 - gap a g 0) * (gap a g 3 - gap a g 1) =
      k * (gap a g 1 - gap a g 0) * (gap a g 3 - gap a g 2)) : 4 ∣ k := by
  let t (i : ℕ) : ℤ := T a g i
  have e : (t 3 * t 0 - t 1 * t 2) * (t 4 * t 1 - t 2 * t 3) =
      k * (t 2 * t 0 - t 1 * t 1) * (t 4 * t 2 - t 3 * t 3) := by
    have p (i : ℕ) : (0:ℚ) < T a g i := by exact_mod_cast h.tpos i
    simp only [h.gap_T] at eq
    norm_num at eq
    rw [div_sub_div _ _ (p 2).ne' (p 0).ne',div_sub_div _ _ (p 3).ne' (p 1).ne',
        div_sub_div _ _ (p 1).ne' (p 0).ne',div_sub_div _ _ (p 3).ne' (p 2).ne'] at eq
    field_simp [p 0, p 1, p 2, p 3] at eq
    replace eq := (div_left_inj' (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (p 3).ne' (p 0).ne') (p 2).ne') (p 1).ne')).mp eq
    unfold t
    apply_fun (fun n : ℤ => (n : ℚ)) using Int.cast_injective
    push_cast
    linear_combination eq
  have h4 : 4 ∣ (t 3 * t 0 - t 1 * t 2) * (t 4 * t 1 - t 2 * t 3) :=
    mul_dvd_mul (even_iff_two_dvd.mp (delta_even h 0)) (even_iff_two_dvd.mp (delta_even h 1))
  rw [e, mul_assoc] at h4
  have odd : Odd ((t 2 * t 0 - t 1 * t 1) * (t 4 * t 2 - t 3 * t 3)) :=
    (adjacent_odd h 0).mul (adjacent_odd h 2)
  obtain ⟨u, hu⟩ := odd
  rw [hu] at h4
  have e4 := Int.emod_eq_zero_of_dvd h4
  rw [Int.mul_emod] at e4
  rcases (show (2*u+1)%4 = 1 ∨ (2*u+1)%4 = 3 by omega) with e|e <;>
    rw [e] at e4 <;> omega

theorem reciprocal_rule (h : Trace a b d g) {x y : ℚ}
    (H : ∀ i, gap a g (i+1) * gap a g i = x * gap a g i + y) :
    x = 0 ∧ y = 3 := by
  obtain ⟨⟨m,rfl⟩,n,rfl⟩ := gap_coeffs h H
  obtain ⟨rfl,rfl⟩ := h.rigidity (h.rec_gap.mpr H)
  norm_num


private lemma reduce_period {X : Type} {u : ℕ → X} {p : ℕ} (hp : 0 < p)
    (per : ∀ i, u (i+p) = u i) (i : ℕ) : ∃ j < p, u i = u j := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i < p
    · exact ⟨i,hi,rfl⟩
    obtain ⟨j,hj,he⟩ := ih (i-p) (by omega)
    exact ⟨j,hj,by simpa only [show i-p+p=i by omega] using (per (i-p)).trans he⟩

private lemma period_max {u : ℕ → ℚ} {p : ℕ} (hp : 0 < p)
    (per : ∀ i, u (i+p) = u i) : ∃ k, ∀ i, |u i| ≤ |u (k+1)| := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image (Finset.range p)
    (fun i => |u i|) (show (Finset.range p).Nonempty from ⟨0,Finset.mem_range.mpr hp⟩)
  refine ⟨j+p-1, fun i => ?_⟩
  obtain ⟨l,hl,e⟩ := reduce_period hp per i
  rw [e,show j+p-1+1=j+p by omega,per]
  exact hj l (Finset.mem_range.mpr hl)

private lemma period_scale {u : ℕ → ℚ} {p : ℕ} (hp : 0 < p)
    (per : ∀ i, u (i+p) = u i) :
    ∃ L : ℕ, 0 < L ∧ ∀ i, ∃ w : ℤ, L * u i = (w : ℚ) := by
  let L := ∏ j ∈ Finset.range p, (u j).den
  refine ⟨L, Finset.prod_pos (fun j _ => Rat.den_pos _), fun i => ?_⟩
  obtain ⟨j,hj,e⟩ := reduce_period hp per i
  have hd : (u i).den ∣ L := by
    rw [e]
    exact Finset.dvd_prod_of_mem (fun k => (u k).den) (Finset.mem_range.mpr hj)
  obtain ⟨m,hm⟩ := hd
  exact ⟨(u i).num*m, by rw [hm]; push_cast; rw [← Rat.den_mul_eq_num]; ring⟩

private lemma cyclic_coeff {v : ℕ → ℚ} {c : ℚ} {p : ℕ}
    (hp : 0 < p) (per : ∀ i, v (i+p) = v i)
    (rec : ∀ i, v (i+2) + v i = c * v (i+1)) (nz : ∃ i, v i ≠ 0) :
    (∃ z : ℤ, c = z) ∧ |c| ≤ 2 := by
  obtain ⟨k,hk⟩ := period_max hp per
  obtain ⟨j,hj⟩ := nz
  have hpos := (abs_pos.mpr hj).trans_le (hk j)
  constructor
  · obtain ⟨L,hL,h⟩ := period_scale hp per
    have I (n i : ℕ) : ∃ w : ℤ, c^n * (L * v i) = (w : ℚ) := by
      induction n generalizing i with
      | zero => simpa only [pow_zero, one_mul] using h i
      | succ n ih =>
        let r := i+p-1
        have eq : v (r+2) + v r = c * v i := by
          rw [rec,show r+1=i+p by unfold r; omega,per]
        obtain ⟨x,hx⟩ := ih r
        obtain ⟨y,hy⟩ := ih (r+2)
        refine ⟨y+x, ?_⟩
        rw [Int.cast_add,← hx,← hy,pow_succ]
        linear_combination -(c^n * L) * eq
    obtain ⟨z,hz⟩ := h j
    have ne : z ≠ 0 := by
      have h₀ : (z : ℚ) ≠ 0 := by rw [← hz]; exact mul_ne_zero (by positivity) hj
      exact_mod_cast h₀
    exact int_of_powers ne (fun n => by rw [← hz]; exact I n j)
  · apply le_of_mul_le_mul_right _ hpos
    rw [← abs_mul, ← rec]
    linarith [abs_add_le (v (k+2)) (v k), hk (k+2), hk k]

private lemma diff_zero {v : ℕ → ℚ} {c : ℚ} {p : ℕ} (hp : 0 < p)
    (per : ∀ i, v (i+p) = v i) (diff : ∀ i, v (i+1) - v i = c) : c = 0 := by
  have eq (i : ℕ) : v i = v 0 + i * c := by
    induction i with
    | zero => simp
    | succ i ih =>
      push_cast
      linarith [diff i]
  have he : (p : ℚ) * c = 0 := by linarith [eq p,show v p = v 0 by simpa using per 0]
  exact (mul_eq_zero.mp he).resolve_left (by positivity)


private lemma cyclic_cross {s : ℕ → ℚ} {p : ℕ} {K : ℚ}
    (hp : 0 < p) (per : ∀ i, s (i+p) = s i)
    (hne : ∀ i, s (i+1) ≠ s i) (hne' : ∀ i, s (i+2) ≠ s i)
    (H : ∀ i, (s (i+2) - s i) * (s (i+3) - s (i+1)) =
      K * (s (i+1) - s i) * (s (i+3) - s (i+2))) :
    ∃ k : ℤ, K = k ∧ 0 < k ∧ k < 4 := by
  let u (i : ℕ) := (s (i+1) - s i)⁻¹
  let v (i : ℕ) := u (i+1) - u i
  have du (i : ℕ) : (s (i+1) - s i) * u i = 1 := mul_inv_cancel₀ (sub_ne_zero.mpr (hne i))
  have pu (i : ℕ) : u (i+p) = u i := by
    unfold u
    rw [show i+p+1=i+1+p by omega,per,per]
  have pv (i : ℕ) : v (i+p) = v i := by
    unfold v
    rw [show i+p+1=i+1+p by omega,pu,pu]
  have nu (i : ℕ) : u i ≠ 0 := inv_ne_zero (sub_ne_zero.mpr (hne i))
  have nex : ∃ i, v i ≠ 0 := by
    by_contra! hv
    have hu (i : ℕ) : u i = u 0 := by
      induction i with
      | zero => rfl
      | succ i ih => exact (sub_eq_zero.mp (hv i)).trans ih
    have e := diff_zero (c := s 1 - s 0) hp per (fun i => inv_injective (hu i))
    exact hne 0 (sub_eq_zero.mp e)
  have add (i : ℕ) : u i + u (i+1) = (s (i+2) - s i) * u i * u (i+1) := by
    linear_combination -u i * du (i+1) - u (i+1) * du i
  have non (i : ℕ) : u i + u (i+1) ≠ 0 := by
    rw [add]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hne' i)) (nu i)) (nu (i+1))
  have link (i : ℕ) :
      (u i + u (i+1)) * (u (i+1) + u (i+2)) = K * u (i+1)^2 := by
    rw [add i,add (i+1)]
    calc
      _ = ((s (i+2)-s i)*(s (i+3)-s (i+1))) * u i * u (i+2) * u (i+1)^2 := by ring
      _ = K * ((s (i+1)-s i)*u i) * ((s (i+3)-s (i+2))*u (i+2)) * u (i+1)^2 := by
        rw [H]; ring
      _ = _ := by rw [du i, du (i+2)]; ring
  have step_v (i : ℕ) : v (i+2) + v i = (K-2)*v (i+1) := by
    apply mul_left_cancel₀ (non (i+1))
    unfold v
    linear_combination link (i+1) - link i
  obtain ⟨⟨z,hz⟩,hc⟩ := cyclic_coeff hp pv step_v nex
  have hne0 : K ≠ 0 := by
    intro h
    exact mul_ne_zero (non 0) (non 1) (by rw [link 0,h,zero_mul])
  have hne4 : K ≠ 4 := by
    intro h
    have e (i : ℕ) : v (i+1) - v i = v 1 - v 0 := by
      induction i with
      | zero => rfl
      | succ i ih => have hh := step_v i; rw [h] at hh; linarith
    have zero := diff_zero hp pv e
    have eq (i : ℕ) : v i = v 0 := by
      induction i with
      | zero => rfl
      | succ i ih => linarith [e i]
    have nv := diff_zero (c := v 0) hp pu eq
    obtain ⟨i,hi⟩ := nex
    exact hi ((eq i).trans nv)
  obtain ⟨lo,hi⟩ := abs_le.mp hc
  have low : (0:ℚ) < K := lt_of_le_of_ne (by linarith) hne0.symm
  have high : K < 4 := lt_of_le_of_ne (by linarith) hne4
  refine ⟨z+2, by push_cast; linarith, ?_, ?_⟩
  · have : (0:ℚ) < z + 2 := by linarith
    exact_mod_cast this
  · have : (z:ℚ) + 2 < 4 := by linarith
    exact_mod_cast this

/-- A nondegenerate fractional linear rule. Integer coefficients allow
arbitrary rational coefficients by clearing common denominators. -/
structure Rule (s : ℕ → ℚ) (A B C D : ℤ) : Prop where
  det : (A:ℚ)*D - B*C ≠ 0
  pole : ∀ i, (C:ℚ)*s i + D ≠ 0
  apply : ∀ i, s (i+1) * (C*s i + D) = A*s i + B

variable {A B C D : ℤ} {s : ℕ → ℚ}

private lemma Rule.delta (r : Rule s A B C D) (i j : ℕ) :
    (s (i+1) - s (j+1)) * (C*s i + D) * (C*s j + D) =
      ((A:ℚ)*D-B*C) * (s i-s j) := by
  linear_combination (C*s j+D)*r.apply i - (C*s i+D)*r.apply j

private lemma Rule.repeats (r : Rule s A B C D) {m p : ℕ} (e : s (m+p) = s m) :
    ∀ i, s (i+p) = s i := by
  have base : s (0+p) = s 0 := by
    induction m with
    | zero => exact e
    | succ m ih =>
      apply ih
      have he := r.delta (m+p) m
      rw [show m+1+p=m+p+1 by omega] at e
      rw [e,sub_self,zero_mul,zero_mul] at he
      exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left r.det)
  intro i
  induction i with
  | zero => exact base
  | succ i ih =>
    rw [show i+1+p=i+p+1 by omega]
    have eq := r.apply (i+p)
    rw [ih, ← r.apply i] at eq
    exact mul_right_cancel₀ (r.pole i) eq

private lemma Rule.cross (r : Rule s A B C D) (i : ℕ) :
    (s (i+2) - s i) * (s (i+3) - s (i+1)) =
      (((A:ℚ)+D)^2 / ((A:ℚ)*D-B*C)) * (s (i+1)-s i) * (s (i+3)-s (i+2)) := by
  have jump (j : ℕ) :
      (s (j+2)-s j) * (C*s (j+1)+D) = ((A:ℚ)+D)*(s (j+1)-s j) := by
    linear_combination r.apply (j+1) - r.apply j
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply (eq_div_iff r.det).mpr
  apply mul_right_cancel₀ (r.pole (i+1))
  apply mul_right_cancel₀ (r.pole (i+2))
  calc
    _ = (s (i+2)-s i) * (C*s (i+1)+D) * ((s (i+3)-s (i+1)) * (C*s (i+2)+D)) *
        ((A:ℚ)*D-B*C) := by ring
    _ = _ := by
      rw [jump i,jump (i+1)]
      linear_combination -(((A:ℚ)+D)^2 * (s (i+1)-s i)) * r.delta (i+2) (i+1)

private lemma denom_bound (h : Trace a b d g) (r : Rule (gap a g) A B C D)
    (hd : D ≠ 0) (i : ℕ) : a (i+1) ≤ D.natAbs := by
  let x : ℤ := ↑(g i * a (i+1))
  let y : ℤ := a i
  have py : (y:ℚ) ≠ 0 := by exact_mod_cast (show y ≠ 0 by unfold y; exact_mod_cast (h.apos i).ne')
  have hs : gap a g i = (x:ℚ) / y := by simp [x,y,gap]
  have he : gap a g (i+1) = Rat.divInt (A*x+B*y) (C*x+D*y) := by
    rw [Rat.divInt_eq_div]
    push_cast
    have hp := r.pole i
    have hr := r.apply i
    rw [hs] at hp hr
    field_simp at hp hr
    have hn := (div_ne_zero_iff.mp hp).1
    exact (eq_div_iff (by intro e; apply hn; linarith)).mpr (by linarith)
  have hh := Rat.den_dvd (A*x+B*y) (C*x+D*y)
  rw [← he,h.gap_den] at hh
  have hx : (a (i+1):ℤ) ∣ C*x := dvd_mul_of_dvd_right (by simp [x]) _
  have hy : (a (i+1):ℤ) ∣ D*y := by simpa using dvd_sub hh hx
  have hy' : a (i+1) ∣ D.natAbs * a i := by
    simpa [y,Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hy
  have hc := Nat.Coprime.coprime_dvd_right (dvd_mul_left _ (g i)) (h.step i).reduced
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hd) (hc.symm.dvd_of_dvd_mul_right hy')


private lemma bounded_period (h : Trace a b d g) (r : Rule (gap a g) A B C D)
    (hd : D ≠ 0) : ∃ p > 0, ∀ i, gap a g (i+p) = gap a g i := by
  let f : ℕ → Fin (D.natAbs+1) × Fin (2*D.natAbs+1) := fun i =>
    (⟨a (i+1), Nat.lt_succ_of_le (denom_bound h r hd i)⟩,
      ⟨g (i+1)*a (i+1+1), by have := (h.step (i+1)).gap; have := denom_bound h r hd i; omega⟩)
  obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite f
  wlog lt : i < j generalizing i j
  · exact this j i ne.symm eq.symm (by omega)
  have ha : a (i+1) = a (j+1) := congrArg (fun z => z.1.val) eq
  have hb : g (i+1)*a (i+1+1) = g (j+1)*a (j+1+1) := congrArg (fun z => z.2.val) eq
  refine ⟨j-i, by omega, r.repeats (m := i+1) ?_⟩
  rw [show i+1+(j-i)=j+1 by omega]
  unfold gap
  rw [ha,hb]

/-- Every projective gap rule is forced onto the alternating product-three case. -/
theorem projective (h : Trace a b d g) (r : Rule (gap a g) A B C D) :
    ∀ i, gap a g (i+1) * gap a g i = 3 := by
  by_cases hd : D = 0
  · subst D
    have hc : (C:ℚ) ≠ 0 := by
      intro e
      have hn := r.det
      simp [e] at hn
    have H (i : ℕ) : gap a g (i+1) * gap a g i =
        ((A:ℚ)/C)*gap a g i + (B:ℚ)/C := by
      have hr := r.apply i
      rw [Int.cast_zero, add_zero] at hr
      field_simp
      linarith
    obtain ⟨m,n⟩ := reciprocal_rule h H
    intro i
    rw [H,m,n,zero_mul,zero_add]
  obtain ⟨p,hp,per⟩ := bounded_period h r hd
  by_cases ht : ∃ i, gap a g (i+2) = gap a g i
  · obtain ⟨i,hi⟩ := ht
    exact h.two_iff.mp (r.repeats hi)
  push Not at ht
  obtain ⟨k,hk,hpos,hsmall⟩ := cyclic_cross hp per h.gap_ne ht r.cross
  have e := r.cross 0
  rw [hk] at e
  have := four_dvd h k e
  omega

#print axioms integral_coeffs
#print axioms gap_coeffs
#print axioms reciprocal_rule
#print axioms cyclic_cross
#print axioms projective
end OddProjective
