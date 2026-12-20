import Waves
import Divisor

/-! # Archimedean upper bound and algebraic norm estimate -/

namespace OddGreedy.PowerTest.Mahler
open Filter Forced Topology Polynomial OddGreedy.PowerTest.Dyadic
noncomputable section
set_option maxHeartbeats 900000

variable {b : ℕ → ℕ} {t : ℝ} {N k : ℕ}

def coord (t : ℝ) (i : ℕ) := alpha t ^ time i

def mono (m w : ℕ) (b : ℕ → ℕ) (t : ℝ) (j : Box N) (i : ℕ) :=
  ((size b i)⁻¹)^((255*m+1)*N) * ((coord t i ^ m - w) ^ j.1.val * size b i ^ j.2.val)

lemma coord_eq (h : Chain word b) (t : ℝ) (i : ℕ) :
    coord t i = ((2:ℝ)^255 / D * unit b t i ^ 255) * size b i ^ 255 := by
  have hp := ((size_base h).pos i).ne'
  have hd : (D : ℝ) ≠ 0 := by exact_mod_cast Dpos.ne'
  rw [coord,← normalized,unit,div_pow,mul_pow]
  field_simp

lemma Approx.sub {B f g : ℕ → ℝ} (hf : Approx B k f) (hg : Approx B k g) :
    Approx B k (fun i => f i - g i) := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hg
  refine ⟨P-Q,?_⟩
  convert hP.sub hQ using 1
  funext i
  simp only [val,eval₂_sub]
  ring

lemma approx_mono (m w : ℕ) (h : Chain word b) (t : ℝ)
    (hs : Approx (size b) k (unit b t)) (j : Box N) :
    Approx (size b) k (mono m w b t j) := by
  have hb := size_base h
  let r := (255*m+1)*N-((255*m)*j.1.val+j.2.val)
  have hr : r + ((255*m)*j.1.val+j.2.val) = (255*m+1)*N := by
    apply Nat.sub_add_cancel
    rw [add_mul,one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ j.1.isLt))
      (Nat.le_of_lt_succ j.2.isLt)
  have hc : Approx (size b) k (fun _ => (2:ℝ)^255 / D) := by
    have H := Approx.const (size b) k ((2:ℚ)^255 / D)
    push_cast at H
    exact H
  have hw : Approx (size b) k (fun _ => (w:ℝ)) := by
    simpa only [Rat.cast_natCast] using Approx.const (size b) k w
  let A := fun i => ((2:ℝ)^255 / D * unit b t i ^ 255)^m - w*((size b i)⁻¹)^(255*m)
  have ha : Approx (size b) k A := ((hc.mul hb (hs.pow hb 255)).pow hb m).sub
    (hw.mul hb ((Approx.inv _ _).pow hb (255*m)))
  convert ((Approx.inv _ _).pow hb r).mul hb (ha.pow hb j.1.val) using 1
  funext i
  have hp := (hb.pos i).ne'
  have eq : coord t i ^ m - w = A i * size b i ^ (255*m) := by
    rw [coord_eq h,mul_pow,← pow_mul]
    unfold A
    rw [inv_pow]
    field_simp
  rw [mono,eq,← hr,pow_add,inv_pow,inv_pow,pow_add,pow_mul,mul_pow]
  field_simp

lemma time_inf : Tendsto time atTop atTop := by
  have ht : StrictMono time := by
    intro i j h
    exact pow_lt_pow_right₀ (by decide : (1:ℕ) < 2) (show 8*i < 8*j by omega)
  exact ht.tendsto_atTop

lemma clear_le (h : Chain word b) (r i N : ℕ) :
    (r:ℝ)^(time i*N) ≤ size b i ^ (r*N) := by
  have he : 2 ^ time i ≤ point b i := by
    have : 16 * 2 ^ time i ≤ point b i := height h _
    omega
  have hr : (r:ℝ) ≤ 2^r := by exact_mod_cast (Nat.lt_two_pow_self (n := r)).le
  have ht : (2:ℝ)^time i ≤ size b i := by unfold size; exact_mod_cast he
  rw [pow_mul,pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ ((2:ℝ)^r)^time i := pow_le_pow_left₀ (by positivity) hr _
    _ = ((2:ℝ)^time i)^r := by rw [← pow_mul,mul_comm,pow_mul]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) ht _

/-- Every possible denominator growth rate gives an auxiliary form which
is eventually too small after clearing all denominators. -/
theorem small_form (m w : ℕ) (h : Chain word b) (ht : 0 ≤ t)
    (he : ∀ i, |wave word i t ^ 2 - square word i (b i)| ≤ 1) (r : ℕ) :
    ∃ N, ∃ c : Box N → ℤ, 0 < N ∧ (∃ j, c j ≠ 0) ∧ ∀ᶠ i in atTop,
      |(r:ℝ)^(time i*N) * ∑ j : Box N, (c j:ℝ) *
        ((coord t i ^ m - w) ^ j.1.val * size b i ^ j.2.val)| < 1 := by
  let N := 255*m+1+r
  let K := r*N + (255*m+1)*N
  have hc : K+1 < Fintype.card (Box N) := by
    simp only [Box,Fintype.card_prod,Fintype.card_fin]
    unfold K N
    nlinarith
  have hb := size_base h
  obtain ⟨c,hn,hs⟩ := auxiliary hb (mono m w b t (N := N))
    (approx_mono m w h _ (series h ht he K)) hc
  let F := fun i => ∑ j : Box N, (c j:ℝ) *
    ((coord t i ^ m - w) ^ j.1.val * size b i ^ j.2.val)
  refine ⟨N,c,by unfold N; omega,hn,?_⟩
  have hi := hb.vanish (k := K) (f := fun i => ∑ j, (c j:ℝ) * mono m w b t j i) hs
  filter_upwards [hi.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1))] with i hi
  have hp := hb.pos i
  have eq : size b i ^ K * (∑ j, (c j:ℝ)*mono m w b t j i) = size b i ^ (r*N) * F i := by
    unfold K F
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mono,inv_pow,pow_add]
    field_simp
  change |size b i ^ K * (∑ j, (c j:ℝ)*mono m w b t j i)| < 1 at hi
  rw [eq,abs_mul,abs_of_pos (by positivity : 0 < size b i ^ (r*N))] at hi
  change |(r:ℝ)^(time i*N) * F i| < 1
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (r:ℝ)^(time i*N))]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (clear_le h r i N) (abs_nonneg _)) hi

end
end OddGreedy.PowerTest.Mahler

/- # The height estimate for the auxiliary polynomial -/

namespace OddGreedy.PowerTest.Mahler
open Filter Topology Forced NumberField OddGreedy.PowerTest.Dyadic
noncomputable section
set_option maxHeartbeats 1200000
variable {N : ℕ}

def form {K : Type*} [CommRing K] (c : Box N → ℤ) (z : K) (x : ℕ) : K :=
  ∑ j : Box N, (c j:K) * (z ^ j.1.val * (x:K) ^ j.2.val)

lemma form_map {K L : Type*} [CommRing K] [CommRing L] (σ : K →+* L)
    (c : Box N → ℤ) (z : K) (x : ℕ) : σ (form c z x) = form c (σ z) x := by
  simp only [form,map_sum,map_mul,map_pow,map_intCast,map_natCast]

variable {K : Type*} [Field K] [NumberField K]

lemma house_nat (n : ℕ) : house (n:K) = n := by
  simpa using house_intCast (K := K) (n : ℤ)

lemma one_norm {z : K} (hi : IsIntegral ℤ z) (hz : z ≠ 0) :
    1 ≤ ‖Algebra.norm ℚ z‖ := by
  let a : 𝓞 K := ⟨z,hi⟩
  have he : (Algebra.norm ℤ a : ℚ) = Algebra.norm ℚ z := Algebra.coe_norm_int a
  have hn : Algebra.norm ℤ a ≠ 0 := by
    intro h
    rw [h,Int.cast_zero] at he
    exact hz (Algebra.norm_eq_zero_iff.mp he.symm)
  rw [← he,← Rat.norm_cast_real,Rat.cast_intCast,Real.norm_eq_abs]
  exact_mod_cast Int.one_le_abs hn

omit [NumberField K] in
lemma form_integral (c : Box N → ℤ) {z : K} {d : ℕ} (hd : IsIntegral ℤ ((d:K)*z))
    (w s x : ℕ) : IsIntegral ℤ ((d:K)^(s*N) * form c (z^s - w) x) := by
  rw [form,Finset.mul_sum]
  apply IsIntegral.sum
  intro j _
  let k := j.1.val
  have he : N = (N-k)+k := (Nat.sub_add_cancel (Nat.le_of_lt_succ j.1.isLt)).symm
  have h : IsIntegral ℤ (((d:K)*z)^s - (d:K)^s*w) :=
    (hd.pow _).sub (((isIntegral_natCast _).pow _).mul (isIntegral_natCast _))
  have hh := ((((isIntegral_natCast (R := ℤ) (B := K) d).pow s).pow (N-k)).mul
    (isIntegral_intCast (R := ℤ) (B := K) (c j))).mul ((h.pow k).mul ((isIntegral_natCast (R := ℤ) (B := K) x).pow j.2.val))
  convert hh using 1
  rw [pow_mul]
  conv_lhs => lhs; rw [he,pow_add]
  rw [mul_pow (d:K) z,← mul_sub,mul_pow]
  unfold k
  ring

lemma form_house {R : ℝ} (hR : 1 ≤ R) {c : Box N → ℤ}
    (hc : ∑ j, |(c j:ℝ)| ≤ R^N) {y : K} (hy : house y ≤ R^2)
    {x : ℕ} (hx : (x:ℝ) ≤ R) : house (form c y x) ≤ (R^N)^4 := by
  have hr : 0 ≤ R := by linarith
  calc
    _ ≤ ∑ j : Box N, house ((c j:K) * (y^j.1.val * (x:K)^j.2.val)) :=
      house_sum_le_sum_house _ _
    _ ≤ ∑ j : Box N, |(c j:ℝ)| * ((R^2)^N * R^N) := by
      apply Finset.sum_le_sum
      intro j _
      refine (house_mul_le _ _).trans ?_
      rw [house_intCast,Int.cast_abs]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      refine (house_mul_le _ _).trans ?_
      apply mul_le_mul _ _ (house_nonneg _) (by positivity)
      · exact (house_pow_le _ _).trans ((pow_le_pow_left₀ (house_nonneg _) hy _).trans
          (pow_le_pow_right₀ (one_le_pow₀ hR) (Nat.le_of_lt_succ j.1.isLt)))
      · refine (house_pow_le _ _).trans ?_
        rw [house_nat]
        exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hx _).trans
          (pow_le_pow_right₀ hR (Nat.le_of_lt_succ j.2.isLt))
    _ = (∑ j, |(c j:ℝ)|) * ((R^2)^N * R^N) := (Finset.sum_mul ..).symm
    _ ≤ (R^N) * ((R^2)^N * R^N) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

lemma coord_house {z : K} {C w s : ℕ} (hz : house z ≤ C)
    (hw : w ≤ 1) (hC : 2 ≤ C) (hs : 0 < s) :
    house (z ^ s - w) ≤ ((C:ℝ)^s)^2 := by
  have hc : (2:ℝ) ≤ (C:ℝ)^s := by
    have hc₁ : (2:ℝ) ≤ C := by exact_mod_cast hC
    exact hc₁.trans (le_self_pow₀ (by linarith) hs.ne')
  rw [sub_eq_add_neg,← Int.cast_natCast,← Int.cast_neg]
  refine (house_add_le _ _).trans ?_
  rw [house_intCast,Int.cast_abs,Int.cast_neg,Int.cast_natCast,abs_neg,abs_of_nonneg (by positivity)]
  have hn : (w:ℝ) ≤ 1 := by exact_mod_cast hw
  have hp := (house_pow_le z s).trans (pow_le_pow_left₀ (house_nonneg _) hz s)
  nlinarith

theorem vanishing (σ : K →+* ℝ) (z : K) (w : ℕ) (hw : w ≤ 1)
    (X : ℕ → ℕ) {T : ℝ} (hT : 0 ≤ T) (hX : ∀ i, (X i:ℝ) ≤ T ^ time i) :
    ∃ r : ℕ, ∀ N, 0 < N → ∀ c : Box N → ℤ, ∀ᶠ i in atTop,
      |(r:ℝ)^(time i*N) * form c (σ z ^ time i - w) (X i)| < 1 →
        form c (z ^ time i - w) (X i) = 0 := by
  obtain ⟨d,hd,a,ha,_⟩ := exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow z
  have hi : IsIntegral ℤ ((d:K)*z) := ha.symm ▸ (show IsIntegral ℤ (a:K) from a.2)
  obtain ⟨C,hC⟩ := exists_nat_gt (max (max 2 (d:ℝ)) (max (house z) T))
  rcases max_lt_iff.mp hC with ⟨hl,hu⟩
  obtain ⟨h₂,h₁⟩ := max_lt_iff.mp hl
  obtain ⟨hz,h₃⟩ := max_lt_iff.mp hu
  let n := Module.finrank ℚ K - 1
  refine ⟨C^(1+5*n),fun N hN c => ?_⟩
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (by linarith : (1:ℝ) < C)).comp time_inf
  filter_upwards [ht.eventually (eventually_ge_atTop (∑ j, |(c j:ℝ)|))] with i hc
  intro hsmall
  let s := time i
  let R := (C:ℝ)^s
  let B := R^N
  let F := form c (z^s - w) (X i)
  have hr : 1 ≤ R := one_le_pow₀ (by linarith)
  have hc' : ∑ j, |(c j:ℝ)| ≤ B := le_trans (show _ ≤ R from hc) (le_self_pow₀ hr hN.ne')
  have hd' : (d:ℝ)^(s*N) ≤ B := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) h₁.le s) _
  have hf : house F ≤ B^4 := form_house hr hc'
    (coord_house hz.le hw (by exact_mod_cast h₂.le) (by unfold s time; positivity))
    ((hX i).trans (pow_le_pow_left₀ hT h₃.le s))
  let A := (d:K)^(s*N)*F
  have hb : 0 ≤ B := pow_nonneg (zero_le_one.trans hr) _
  have hA : house A ≤ B^5 := by
    refine (house_mul_le _ _).trans ?_
    rw [pow_succ' B 4]
    exact mul_le_mul ((house_pow_le _ _).trans (by rw [house_nat]; exact hd')) hf
      (house_nonneg _) hb
  by_contra hne
  have hn : A ≠ 0 := mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hd)) hne
  have hu := (one_norm (form_integral c hi w s (X i)) hn).trans
    (norm_norm_le_norm_mul_house_pow A (Complex.ofRealHom.comp σ))
  rw [RingHom.comp_apply,Complex.ofRealHom_eq_coe,Complex.norm_real,Real.norm_eq_abs] at hu
  have σA : σ A = (d:ℝ)^(s*N)*σ F := by simp only [A,map_mul,map_pow,map_natCast]
  rw [σA,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ d^(s*N))] at hu
  have hbound : 1 ≤ (B*|σ F|)*(B^5)^n :=
    hu.trans (mul_le_mul (mul_le_mul_of_nonneg_right hd' (abs_nonneg _))
      (pow_le_pow_left₀ (house_nonneg _) hA n) (pow_nonneg (house_nonneg _) _) (by positivity))
  apply hsmall.not_ge
  rw [Nat.cast_pow,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ ((C:ℝ)^(1+5*n))^(time i*N))]
  have eq : σ F = form c (σ z ^ time i - w) (X i) := by
    unfold F
    rw [form_map,map_sub,map_pow,map_natCast]
  rw [← eq]
  refine hbound.trans (le_of_eq ?_)
  unfold B R s
  ring

end
end OddGreedy.PowerTest.Mahler
