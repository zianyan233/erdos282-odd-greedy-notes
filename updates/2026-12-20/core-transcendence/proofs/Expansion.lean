import Growth

/-!
# Moving finite expansions

For every shift s the two coordinates B,Z have arbitrarily accurate
auxiliary forms of controlled bidegree. All constants, including the
coefficients found by linear dependence, lie in the same field F.
-/

namespace OddGreedy.PowerTest.Moving
open Filter Hyperreal Polynomial Mahler
noncomputable section
set_option maxHeartbeats 1400000

variable {a b : ℕ → ℕ} {t : ℝ}

structure Data (a b : ℕ → ℕ) (t : ℝ) : Prop where
  word : Word a
  chain : Chain a b
  pos : 0 ≤ t
  close : ∀ i, |wave a i t ^ 2 - square a i (b i)| ≤ 1

lemma Data.center (h : Data a b t) (i : ℕ) :
    |wave a i t - 2*(b i:ℝ) - a (i+1)| ≤ 1 := by
  have hc := h.word.center h.pos i _ 1 ((h.word.pos i).trans_le (h.word.bound i))
    (h.chain.adm i).1 (h.close i)
  push_cast at hc
  rw [sub_sub,abs_le]
  constructor <;> linarith [(abs_le.mp hc).1,(abs_le.mp hc).2]

lemma Data.upper (h : Data a b t) (i : ℕ) : (b i:ℝ) ≤ t^(2^i) := by
  have hp : (1:ℝ) ≤ b i := by exact_mod_cast (h.chain.adm i).2.1.pos
  have hl : (b i:ℝ) ≤ wave a i t := by
    linarith [(abs_le.mp (h.center i)).1,Nat.cast_nonneg (α := ℝ) (a (i+1))]
  exact hl.trans (div_le_self (pow_nonneg h.pos _) (by exact_mod_cast h.word.scale_pos i))

lemma Data.offset (h : Data a b t) (s : ℕ) : Slow (Z a t s - 2 * B b s) := by
  have hh : Slow (Z a t s - 2 * B b s - B a (s+1)) := by
    apply slow_one.down
    change |ofSeq (fun n => wave a (n+s) t - 2*(b (n+s):ℝ) - a (n+s+1))| ≤ 1
    rw [abs_seq]
    exact (ofSeq_le_ofSeq (g := fun _ => 1)).mpr (Eventually.of_forall fun n => h.center (n+s))
  simpa only [sub_add_cancel] using hh.add (letter_mem h.word (s+1)).1

lemma Data.step (h : Data a b t) (s : ℕ) :
    B a s * B b (s+1) = B b s * (B b s + B a (s+1)) := by
  change ofSeq (fun n => (a (n+s):ℝ)*b (n+s+1)) =
    ofSeq (fun n => (b (n+s):ℝ) * (b (n+s) + (a (n+s+1):ℝ)))
  exact eq_seq.mpr (Eventually.of_forall fun n => by exact_mod_cast h.chain.law (n+s))

lemma Data.square (h : Data a b t) (s : ℕ) :
    Z a t s ^ 2 = 2 * B a s * Z a t (s+1) := by
  change ofSeq (fun n => wave a (n+s) t ^ 2) =
    ofSeq (fun n => 2*(a (n+s):ℝ)*wave a (n+s+1) t)
  exact eq_seq.mpr (Eventually.of_forall fun n => h.word.squaring (n+s) t)

lemma letter_nonzero (ha : Word a) (s : ℕ) : B a s ≠ 0 :=
  ((_root_.map_ne_zero (algebraMap F ℝ*)).mpr (letter_ne ha s))

/-- The same expansions apply to rational estimates following the maps
over longer and longer finite windows. -/
structure Frame (a : ℕ → ℕ) (f g : ℕ → ℝ*) : Prop where
  word : Word a
  one : ∀ s, 1 ≤ f s
  big : ∀ s, ¬ Slow (f s)
  offset : ∀ s, Slow (g s - 2*f s)
  step : ∀ s, B a s * f (s+1) = f s * (f s + B a (s+1))
  square : ∀ s, g s ^ 2 = 2 * B a s * g (s+1)

lemma Data.frame (h : Data a b t) : Frame a (B b) (Z a t) :=
  ⟨h.word,B_one h.chain,B_big h.word h.chain,h.offset,h.step,h.square⟩

variable {f g : ℕ → ℝ*}

lemma Frame.Z_far (h : Frame a f g) (s : ℕ) : Transcendental F (g s) := by
  apply faster
  intro hs
  apply h.big s
  have hh := hs.sub (h.offset s)
  rw [sub_sub_cancel] at hh
  exact hh.down (by rw [abs_of_pos (zero_lt_one.trans_le (h.one s))]; linarith [h.one s])

variable {x u v : ℝ*} {k m N : ℕ}

def Expansion (x : ℝ*) (k : ℕ) (u : ℝ*) :=
  ∃ p : Polynomial F, Slow (x^k * (u - aeval x⁻¹ p))

lemma lower (hx : 1 ≤ x) (hm : m ≤ k) (hu : Slow (x^k*u)) : Slow (x^m*u) := by
  apply hu.abs.down
  rw [abs_mul,abs_mul,abs_pow,abs_pow,abs_of_nonneg (zero_le_one.trans hx)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx hm) (abs_nonneg _)

lemma Expansion.lowerOrder (hx : 1 ≤ x) (hm : m ≤ k) (hu : Expansion x k u) :
    Expansion x m u := by
  obtain ⟨P,hP⟩ := hu
  exact ⟨P,lower hx hm hP⟩

lemma slow_inv (hx : 1 ≤ x) : Slow x⁻¹ :=
  slow_one.down (by rw [abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hx))]
                    exact inv_le_one_of_one_le₀ hx)

lemma Expansion.slow (hx : 1 ≤ x) (hu : Expansion x k u) : Slow u := by
  obtain ⟨P,hP⟩ := hu
  simpa only [pow_zero,one_mul,sub_add_cancel] using
    (lower hx (Nat.zero_le _) hP).add (slow_poly (slow_inv hx) P)

lemma Expansion.mul (hx : 1 ≤ x) (hu : Expansion x k u) (hv : Expansion x k v) :
    Expansion x k (u*v) := by
  have hs := hv.slow hx
  obtain ⟨P,hP⟩ := hu
  obtain ⟨Q,hQ⟩ := hv
  refine ⟨P*Q,?_⟩
  rw [map_mul]
  convert (hP.mul hs).add ((slow_poly (slow_inv hx) P).mul hQ) using 1
  ring

lemma Expansion.exact (x : ℝ*) (k : ℕ) (P : Polynomial F) :
    Expansion x k (aeval x⁻¹ P) :=
  ⟨P,by rw [sub_self,mul_zero]; exact slow_zero⟩

lemma Expansion.pow (hx : 1 ≤ x) (hu : Expansion x k u) (n : ℕ) : Expansion x k (u^n) := by
  induction n with
  | zero => simpa only [map_one,pow_zero] using Expansion.exact x k 1
  | succ n ih => rw [pow_succ]; exact ih.mul hx hu

lemma rootStep (hx : 1 ≤ x) (ht : Slow (x * (u - 1)))
    (hu : Expansion x (k+1) u) (hs : Expansion x (k+2) (u^2)) :
    Expansion x (k+2) u := by
  obtain ⟨P,hP⟩ := hu
  obtain ⟨Q,hQ⟩ := hs
  have he := lower hx (show 1 ≤ k+1 by omega) hP
  rw [pow_one] at he
  have hr := he.sub (ht.add ht)
  have hc : Slow (1/2) := by simpa only [map_div₀,map_one,map_ofNat] using slow_coef (1/2)
  refine ⟨P + C (1/2) * (Q-P^2),?_⟩
  simp only [map_add,map_mul,aeval_C,map_sub,map_pow,map_div₀,map_one,map_ofNat]
  convert hc.mul ((hP.mul hr).add hQ) using 1
  ring

lemma root (hx : 1 ≤ x) (ht : Slow (x * (u - 1))) (hs : Expansion x (k+1) (u^2)) :
    Expansion x (k+1) u := by
  induction k with
  | zero => exact ⟨1,by simpa only [map_one,Nat.zero_add,pow_one] using ht⟩
  | succ k ih => exact rootStep hx ht (ih (hs.lowerOrder hx (by omega))) hs

lemma rootPower (hx : 1 ≤ x) (ht : Slow (x * (u - 1))) (r : ℕ)
    (hs : Expansion x (k+1) (u^(2^r))) : Expansion x (k+1) u := by
  have hu : Slow u := by
    have hh := lower hx (by decide : 0 ≤ 1) (u := u-1) (by rwa [pow_one])
    simpa using hh.add slow_one
  have hc (n : ℕ) : Slow (x * (u^n - 1)) := by
    induction n with
    | zero => simpa using slow_zero
    | succ n ih =>
      rw [pow_succ]
      convert (ih.mul hu).add ht using 1
      ring
  induction r with
  | zero => simpa using hs
  | succ r ih =>
    rw [pow_succ (2:ℕ) r,pow_mul] at hs
    exact ih (root hx (hc _) hs)

lemma Frame.scaled (h : Frame a f g) (s r : ℕ) :
    (∃ P : Polynomial F, aeval (f s)⁻¹ P * f s ^ (2^r) = f (s+r)) ∧
    ∃ c : F, c ≠ 0 ∧ g s ^ (2^r) = algebraMap F ℝ* c * g (s+r) := by
  induction r with
  | zero => exact ⟨⟨1,by simp⟩,1,one_ne_zero,by simp⟩
  | succ r ih =>
    obtain ⟨⟨P,hP⟩,c,hc,he⟩ := ih
    let A := letter a h.word (s+r)
    let D := letter a h.word (s+r+1)
    have hn : f s ≠ 0 := (zero_lt_one.trans_le (h.one s)).ne'
    have ha := letter_nonzero h.word (s+r)
    rw [pow_succ (2:ℕ) r,pow_mul,pow_mul,← Nat.add_assoc s r]
    refine ⟨⟨C A⁻¹ * P * (P + C D * X^(2^r)),?_⟩, c^2*(2*A),
      mul_ne_zero (pow_ne_zero _ hc) (mul_ne_zero (by norm_num) (letter_ne h.word _)),?_⟩
    · have hi := h.step (s+r)
      rw [← hP] at hi
      simp only [map_mul,map_add,aeval_C,map_inv₀,map_pow,aeval_X,inv_pow]
      rw [show algebraMap F ℝ* A = B a (s+r) by rfl,
        show algebraMap F ℝ* D = B a (s+r+1) by rfl]
      field_simp
      simp only [one_div]
      linear_combination -hi
    · rw [he,mul_pow,h.square,map_mul,map_pow,map_mul,map_ofNat,
        show algebraMap F ℝ* A = B a (s+r) by rfl]
      ring

lemma Frame.series (h : Frame a f g) (s k : ℕ) :
    Expansion (f s) (k+1) (g s / (2*f s)) := by
  have hx := h.one s
  have hn := (zero_lt_one.trans_le hx).ne'
  have ht : Slow (f s * (g s / (2*f s) - 1)) := by
    have hc : Slow (1/2) := by simpa only [map_div₀,map_one,map_ofNat] using slow_coef (1/2)
    convert hc.mul (h.offset s) using 1
    field_simp
  apply rootPower hx ht k
  apply Expansion.lowerOrder hx (Nat.lt_two_pow_self (n := k))
  obtain ⟨⟨P,hP⟩,c,_,he⟩ := h.scaled s k
  refine ⟨C (c/2^(2^k)) * C 2 * P,?_⟩
  convert (slow_coef (c/2^(2^k))).mul (h.offset (s+k)) using 1
  rw [← hP,div_pow,mul_pow,he]
  simp only [map_mul,aeval_C,map_div₀,map_pow,map_ofNat]
  field_simp

def mon (x z : ℝ*) (j : Box N) :=
  (x⁻¹)^(2*N) * (z^j.1.val * x^j.2.val)

lemma mono_approx (hx : 1 ≤ x) (hs : Expansion x k (u/(2*x))) (j : Box N) :
    Expansion x k (mon x u j) := by
  have hn := (zero_lt_one.trans_le hx).ne'
  have hi : Expansion x k x⁻¹ := by simpa using Expansion.exact x k X
  have ht : Expansion x k 2 := by simpa only [map_ofNat] using Expansion.exact x k 2
  let r := 2*N-(j.1.val+j.2.val)
  have he : r + (j.1.val+j.2.val) = 2*N := Nat.sub_add_cancel (by omega)
  convert (hi.pow hx r).mul hx ((ht.mul hx hs).pow hx j.1.val) using 1
  rw [mon,← he,pow_add,pow_add,mul_pow,div_pow,mul_pow,inv_pow,inv_pow,inv_pow]
  field_simp

theorem auxiliary {I : Type} [Fintype I] (hx : 1 ≤ x) (v : I → ℝ*)
    (hv : ∀ j, Expansion x k (v j)) (hk : k < Fintype.card I) :
    ∃ c : I → F, (∃ j, c j ≠ 0) ∧ Slow (x^k * ∑ j, algebraMap F ℝ* (c j) * v j) := by
  choose P hP using hv
  let w : I → Fin k → F := fun j r => (P j).coeff r.val
  have hn : ¬LinearIndependent F w := by
    intro hi
    have := hi.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at this
    omega
  obtain ⟨c,hc,he⟩ := Fintype.not_linearIndependent_iff.mp hn
  let p : Polynomial F := ∑ j, C (c j) * P j
  have hd : X^k ∣ p := by
    apply X_pow_dvd_iff.mpr
    intro r hr
    have ht := congrFun hc ⟨r,hr⟩
    simpa only [p,finsetSum_coeff,coeff_C_mul,w,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,Pi.zero_apply] using ht
  obtain ⟨Q,hQ⟩ := hd
  have hh := congrArg (aeval x⁻¹) hQ
  simp only [p,map_sum,map_mul,aeval_C,map_pow,aeval_X] at hh
  have hp : x^k * (∑ j, algebraMap F ℝ* (c j) * aeval x⁻¹ (P j)) = aeval x⁻¹ Q := by
    rw [hh,inv_pow]
    have := (zero_lt_one.trans_le hx).ne'
    field_simp
  refine ⟨c,he,?_⟩
  convert (slow_sum Finset.univ (fun j => (slow_coef (c j)).mul (hP j))).add
    (slow_poly (slow_inv hx) Q) using 1
  rw [← hp,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

def expression (c : Box N → ℝ*) (x z : ℝ*) := ∑ j, c j * (z^j.1.val * x^j.2.val)

/-- A common bidegree for every shift, with coefficients in the small
integer ring and one extra power of the denominator in the error. -/
theorem Frame.small_form (h : Frame a f g) (r s : ℕ) :
    ∃ c : Box (r+4) → ℝ*, (∃ j, c j ≠ 0) ∧ (∀ j, c j ∈ integers) ∧
      Slow (f s ^ (r*(r+4)+1) * expression c (f s) (g s)) := by
  let N := r+4
  let k := r*N + 2*N
  have hk : k+1 < Fintype.card (Box N) := by
    simp only [Box,Fintype.card_prod,Fintype.card_fin]
    unfold k N
    nlinarith
  have hx := h.one s
  obtain ⟨c,⟨j,hj⟩,hs⟩ := auxiliary hx (mon (f s) (g s) (N := N))
    (mono_approx hx (h.series s k)) hk
  obtain ⟨d,hd,hn,hc⟩ := common_den c
  refine ⟨fun i => d*algebraMap F ℝ* (c i),⟨j,mul_ne_zero hn ((_root_.map_ne_zero _).mpr hj)⟩,
    hc,?_⟩
  convert hd.1.mul hs using 1
  rw [expression,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have := (zero_lt_one.trans_le hx).ne'
  unfold k mon N
  rw [pow_succ,pow_succ,pow_add,inv_pow]
  field_simp

end
end OddGreedy.PowerTest.Moving
