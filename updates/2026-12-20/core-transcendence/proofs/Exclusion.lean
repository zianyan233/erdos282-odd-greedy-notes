import Auxiliary
import Ceiling
import Period

/-!
# Transcendence on the eight-cycle and the unrestricted reduction

A small form must vanish in a fixed number field. In a dyadic embedding,
translate by one at a unit, or reverse the order of the coefficients at a
pole. An extremal coefficient then converges to zero on every late turn.
-/

namespace OddGreedy.PowerTest
open Forced Filter Topology
namespace Mahler
open OddGreedy.PowerTest.Dyadic Polynomial
noncomputable section
set_option maxHeartbeats 1200000

local notation "L" => PadicAlgCl 2

variable {t : ℝ} {b : ℕ → ℕ} {N : ℕ}

lemma large (ht : Test word t) : 32 < t := by
  obtain ⟨h,he⟩ := ht.2 0
  have hh := word_ok.center ht.1 0 _ 1 (by decide) h.1 he
  rw [wave_zero] at hh
  have hb : (65536:ℝ) ≤ witness word t 0 := by
    exact_mod_cast (show 65536 ≤ witness word t 0 from h.1)
  push_cast at hh
  linarith [(abs_le.mp hh).1,Nat.cast_nonneg (α := ℝ) (word (0+1))]

lemma alpha_gt (ht : Test word t) : 1 < alpha t := by
  have hd : (0:ℝ) < D := by exact_mod_cast Dpos
  have hb : (D:ℝ) < 32^255 := by exact_mod_cast (show D < 32^255 by decide +kernel)
  exact (one_lt_div hd).mpr (hb.trans_le (pow_le_pow_left₀ (by norm_num) (large ht).le _))

def reordered (c : Box N → ℤ) (e : Fin (N+1) → ℕ) (z : L) (x : ℕ) : L :=
  ∑ j, z ^ (e j) * (((row c j).eval (x : ℤ) : ℤ) : L)

lemma as_rows (c : Box N → ℤ) (z : L) (x : ℕ) :
    form c z x = reordered c Fin.val z x := by
  unfold form Box reordered
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  simp only [row,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,Int.cast_mul,Int.cast_natCast,
    Int.cast_pow,Int.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

lemma reverse_rows (c : Box N → ℤ) {z : L} (hz : z ≠ 0) (x : ℕ) :
    (z⁻¹)^N * form c z x = reordered c (fun j => N-j.val) z⁻¹ x := by
  rw [as_rows,reordered,reordered,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have he : z ^ N = z^j.val * z^(N-j.val) :=
    (pow_mul_pow_sub z (Nat.le_of_lt_succ j.isLt)).symm
  rw [inv_pow,inv_pow,he]
  field_simp

lemma bound_row (c : Box N → ℤ) {e : Fin (N+1) → ℕ} (he : Function.Injective e)
    {j : Fin (N+1)} (hj : ∀ i, row c i ≠ 0 → e j ≤ e i)
    {z : L} (hz : z ≠ 0) (hl : ‖z‖ ≤ 1) {x : ℕ} (h : reordered c e z x = 0) :
    ‖(((row c j).eval (x : ℤ) : ℤ) : L)‖ ≤ ‖z‖ := by
  classical
  let f := fun i => z ^ e i * (((row c i).eval (x : ℤ) : ℤ) : L)
  change ∑ i, f i = 0 at h
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)] at h
  apply le_of_mul_le_mul_left _ (pow_pos (norm_pos_iff.mpr hz) (e j))
  rw [← norm_pow,← norm_mul,show z ^ e j * _ = f j from rfl,
    eq_neg_of_add_eq_zero_right h,norm_neg,norm_pow,← pow_succ]
  rcases (Finset.univ.erase j).eq_empty_or_nonempty with hem|hne
  · rw [hem,Finset.sum_empty,norm_zero]
    positivity
  obtain ⟨i,hi,hm⟩ := (PadicAlgCl.isNonarchimedean 2).finset_image_add_of_nonempty f hne
  refine hm.trans ?_
  by_cases h₀ : row c i = 0
  · simp only [f,h₀,eval_zero,Int.cast_zero,mul_zero,norm_zero]
    positivity
  have lt := lt_of_le_of_ne (hj i h₀) (fun hh => (Finset.mem_erase.mp hi).1 (he hh).symm)
  unfold f
  rw [norm_mul,norm_pow]
  exact (mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_intCast_le_one _ _)).trans
    (pow_le_pow_of_le_one (norm_nonneg _) hl lt)

/-- No nontrivial form vanishes eventually when the first variable tends
to zero dyadically through nonzero values, in either order of the exponents. -/
theorem no_zeros (h : Chain word b) {c : Box N → ℤ} (hc : ∃ l, c l ≠ 0)
    {e : Fin (N+1) → ℕ} (he : Function.Injective e)
    {z : ℕ → L} (hn : ∀ i, z i ≠ 0) (ht : Tendsto z atTop (𝓝 0)) :
    ¬ ∀ᶠ i in atTop, reordered c e (z i) (point b i) = 0 := by
  classical
  intro hz
  obtain ⟨r,hr⟩ := row_nonzero hc
  let S := Finset.univ.filter fun i => row c i ≠ 0
  obtain ⟨j,hj,hmin⟩ := S.exists_min_image e ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩⟩
  apply no_divergence h (row c j) (Finset.mem_filter.mp hj).2
  intro k
  have hu : Tendsto (fun i => ‖z i‖) atTop (𝓝 0) := by simpa only [norm_zero] using ht.norm
  filter_upwards [hz,hu.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    hu.eventually (gt_mem_nhds (show (0:ℝ) < (2⁻¹:ℝ)^k by positivity))] with i hi hl hu
  have h₁ := bound_row c he (j := j)
    (fun r hr => hmin r (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩)) (hn i) hl.le hi
  have h₂ := PadicAlgCl.norm_extends 2 (((row c j).eval (point b i : ℤ) : ℤ) : ℚ_[2])
  rw [map_intCast] at h₂
  rw [h₂] at h₁
  have hd := PadicInt.norm_int_le_pow_iff_dvd (p := 2) (n := k)
    (k := (row c j).eval (point b i : ℤ))
  rw [PadicInt.norm_def,PadicInt.coe_intCast,zpow_neg,zpow_natCast,← inv_pow] at hd
  simpa using hd.mp (h₁.trans hu.le)

lemma size_upper (h : Chain word b) (ht : 0 ≤ t)
    (he : ∀ i, |wave word i t ^ 2 - square word i (b i)| ≤ 1) (i : ℕ) :
    (point b i:ℝ) ≤ t ^ time i := by
  let n := 8*i
  have hcap : 1 ≤ cap word n := (word_ok.pos n).trans_le (word_ok.bound n)
  have hc := word_ok.center ht n _ 1 hcap (h.adm n).1 (he n)
  have hp : (1:ℝ) ≤ b n := by exact_mod_cast (h.adm n).2.1.pos
  push_cast at hc
  have hl : (b n:ℝ) ≤ wave word n t := by
    linarith [(abs_le.mp hc).1,Nat.cast_nonneg (α := ℝ) (word (n+1))]
  refine hl.trans ?_
  exact div_le_self (pow_nonneg ht _) (by exact_mod_cast word_ok.scale_pos n)

variable {K : Type*} [Field K] [NumberField K]

theorem relation (ht : Test word t) (h : Chain word b)
    (he : ∀ i, |wave word i t ^ 2 - square word i (b i)| ≤ 1)
    (σ : K →+* ℝ) (η : K →+* L) {z : K} (hz : σ z = alpha t) (m w : ℕ) (hw : w ≤ 1) :
    ∃ N, ∃ c : Box N → ℤ, (∃ j, c j ≠ 0) ∧ ∀ᶠ i in atTop,
      form c ((η z ^ m)^time i - w) (point b i) = 0 := by
  obtain ⟨r,hr⟩ := vanishing σ (z^m) w hw _ ht.1 (size_upper h ht.1 he)
  obtain ⟨N,c,hN,hc,hs⟩ := small_form m w h ht.1 he r
  refine ⟨N,c,hc,?_⟩
  filter_upwards [hs,hr N hN c] with i hi hu
  have ha : σ (z^m)^time i = coord t i ^ m := by
    rw [map_pow,hz,coord,← pow_mul,mul_comm,pow_mul]
  rw [ha] at hu
  have eq := congrArg η (hu hi)
  rwa [form_map,map_sub,map_pow,map_pow,map_natCast,map_zero] at eq

theorem no_field (ht : Test word t) (σ : K →+* ℝ) {z : K} (hz : σ z = alpha t) : False := by
  obtain ⟨b,h,he⟩ := ((test_iff word_ok).mp ht).realized word_ok
  let η : K →+* L := (IsAlgClosed.lift (R := ℚ) (S := K) (M := L)).toRingHom
  have hn (m w i : ℕ) (hm : 0 < m) (hw : w ≤ 1) : (η z ^ m)^time i - w ≠ 0 := by
    intro hz'
    have heq : (z^m)^time i - w = 0 := η.injective (by
      rw [map_sub,map_pow,map_pow,map_natCast,map_zero,hz'])
    have hu := congrArg σ heq
    rw [map_sub,map_pow,map_pow,hz,map_natCast,map_zero,sub_eq_zero] at hu
    have h₁ : (w:ℝ) ≤ 1 := by exact_mod_cast hw
    have h₂ := one_lt_pow₀ (one_lt_pow₀ (alpha_gt ht) hm.ne')
      (show time i ≠ 0 by unfold time; positivity)
    exact h₂.not_ge (hu.le.trans h₁)
  have aff (m w : ℕ) (hm : 0 < m) (hw : w ≤ 1)
      (ha : Tendsto (fun i => (η z ^ m)^time i - w) atTop (𝓝 0)) : False := by
    obtain ⟨N,c,hc,hv⟩ := relation ht h he σ η hz m w hw
    apply no_zeros h hc Fin.val_injective (fun i => hn m w i hm hw) ha
    simpa only [as_rows] using hv
  rcases lt_trichotomy ‖η z‖ 1 with hl|hl|hl
  · apply aff 1 0 one_pos (by decide)
    simp only [pow_one,Nat.cast_zero,sub_zero]
    exact (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hl).comp time_inf
  · obtain ⟨m,hm,hu⟩ := near_one hl
    apply aff m 1 hm le_rfl
    simp only [Nat.cast_one]
    exact (contract_two hu).comp (show Tendsto (fun i : ℕ => 8*i) atTop atTop from
      tendsto_atTop_mono (fun i => by dsimp; omega) tendsto_id)
  · obtain ⟨N,c,hc,hv⟩ := relation ht h he σ η hz 1 0 (by decide)
    have hi : Function.Injective (fun j : Fin (N+1) => N-j.val) := by
      intro j k heq
      apply Fin.ext
      dsimp only at heq
      omega
    have he' : ‖(η z)⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hl
    have h₀ : ∀ i, (η z)^time i ≠ 0 := by
      intro i
      simpa only [pow_one,Nat.cast_zero,sub_zero] using hn 1 0 i one_pos (by decide)
    apply no_zeros h hc hi (z := fun i => ((η z)^time i)⁻¹) (fun i => inv_ne_zero (h₀ i))
    · simp only [← inv_pow]
      exact (tendsto_pow_atTop_nhds_zero_of_norm_lt_one he').comp time_inf
    · filter_upwards [hv] with i hv
      simp only [pow_one,Nat.cast_zero,sub_zero] at hv
      rw [← reverse_rows c (h₀ i),hv,mul_zero]

end
end Mahler

open IntermediateField in
theorem test_word_transcendental {t : ℝ} (ht : Test word t) : Transcendental ℚ t := by
  intro ha
  let E := ℚ⟮t⟯
  let : FiniteDimensional ℚ E := IntermediateField.adjoin.finiteDimensional ha.isIntegral
  let : NumberField E := NumberField.of_module_finite ℚ E
  let u : E := ⟨t,mem_adjoin_simple_self _ _⟩
  apply Mahler.no_field ht E.val.toRingHom (z := u^255 / Mahler.D)
  rw [map_div₀,map_pow,map_natCast]
  rfl

theorem no_test_word_algebraic {t : ℝ} (ha : IsAlgebraic ℚ t) : ¬ Test word t :=
  fun ht => test_word_transcendental ht ha

theorem test_word_wave_transcendental {t : ℝ} (ht : Test word t) (i : ℕ) :
    Transcendental ℚ (wave word i t) := by
  intro ha
  have hs : (scale word i : ℝ) ≠ 0 := by exact_mod_cast (word_ok.scale_pos i).ne'
  apply (test_word_transcendental ht).pow (show 0 < 2^i by positivity)
  have he := ha.mul (isAlgebraic_natCast (R := ℚ) (A := ℝ) (scale word i))
  rwa [wave,div_mul_cancel₀ _ hs] at he

theorem test_word_power_irrational {t : ℝ} (ht : Test word t) {m : ℕ}
    (hm : 0 < m) : Irrational (t^m) := ((test_word_transcendental ht).pow hm).irrational

theorem test_word_irrational {t : ℝ} (ht : Test word t) : Irrational t :=
  (test_word_transcendental ht).irrational

theorem no_test_word_rational (x : ℚ) : ¬ Test word x :=
  fun ht => test_word_irrational ht ⟨x,rfl⟩

open Erdos282 in
theorem ceiling_transcendental {B : ℕ} (lo : 16 ≤ B) (hi : B ≤ 33) :
    (∀ {x : ℚ}, x ∈ Set.Ioo 0 1 → Odd x.den → (∃ T, ∀ i ≥ T, U x i ≤ B) →
      greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0) ↔
        ∀ t : ℝ, Transcendental ℚ t → ¬ Test word t := by
  rw [ceiling_explicit lo hi]
  exact ⟨fun h t _ => h t, fun h t ht => h t (test_word_transcendental ht) ht⟩

end OddGreedy.PowerTest

/- # Consequences for the unrestricted independent power tests -/

namespace OddGreedy.PowerTest
open Forced
noncomputable section
set_option maxHeartbeats 1000000

/-- The reduced symbol can be read off the word alone. -/
def primitiveSymbol (a : ℕ → ℕ) (i : ℕ) := a i / (a i).gcd (a (i+1))

variable {a b v : ℕ → ℕ} {s G : ℕ} {t : ℝ}

lemma Chain.common (ha : Word a) (h : Chain a b) (i : ℕ) :
    ∃ g, 0 < g ∧ Odd g ∧ a i = g * num (state a b i) ∧
      b i = g * (state a b i).den ∧ primitiveSymbol a i = num (state a b i) := by
  let x := state a b i
  have hx := (h.state_bounds ha i).1.1
  have hb := (h.adm i).2.1
  have hd : x.den ∣ b i := by
    have hh := Rat.den_dvd (a i) (b i)
    rw [Rat.divInt_eq_div,Int.cast_natCast,Int.cast_natCast] at hh
    exact Int.ofNat_dvd.mp hh
  obtain ⟨g,hg⟩ := hd
  rw [mul_comm] at hg
  have ho := hb.of_dvd_nat (show g ∣ b i from ⟨_,hg⟩)
  have hu : a i = g * num x := by
    have hq : (num x:ℚ)/x.den = (a i:ℚ)/b i := as_fraction hx
    have hp := x.den_pos
    rw [hg, Nat.cast_mul] at hq
    have hv : (0:ℚ) < g := by exact_mod_cast ho.pos
    have hh : (a i:ℚ) = g * (num x:ℚ) := by
      field_simp at hq
      first | exact hq.symm | linarith
    exact_mod_cast hh
  refine ⟨g,ho.pos,ho,hu,hg,?_⟩
  have hgcd : (a i).gcd (a (i+1)) = (a i).gcd (b i) := by
    have hl := (h.adm i).2.2
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.dvd_add_iff_left
        (Nat.gcd_dvd_right _ _)).mpr ((Nat.gcd_dvd_left _ _).trans hl))
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.dvd_add_iff_right
        (Nat.gcd_dvd_right _ _)).mpr ((Nat.gcd_dvd_left _ _).trans hl))
  unfold primitiveSymbol
  have hc : (num x).gcd x.den = 1 := x.reduced
  rw [hgcd,hu,hg,Nat.gcd_mul_left,hc,mul_one,Nat.mul_div_cancel_left _ ho.pos]

lemma Chain.scaledTail (ha : Word a) (h : Chain a b)
    (hv : Tail (fun i => num (state a b (s+i))) v)
    (hd : ∀ i, (state a b (s+i)).den = v i) :
    ∃ g, 0 < g ∧ Odd g ∧ ∀ i, a (s+i) = g * word i ∧ b (s+i) = g * v i := by
  choose g hp ho hu he _ using fun i => h.common ha (s+i)
  have ua (i) : a (s+i) = g i * word i := (hu i).trans (by rw [← hv.cycle])
  have ub (i) : b (s+i) = g i * v i := (he i).trans (by rw [hd])
  have eq (i) : g i = g 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      refine Eq.trans ?_ ih
      have hh := h.law (s+i)
      rw [Nat.add_assoc,ua,ub,ub,ua] at hh
      apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (hp i) (Nat.mul_pos (hv.odd i).pos (hv.odd i).pos))
      linear_combination (norm := ring) hh - g i * g (i+1) * hv.law i
  exact ⟨g 0,hp 0,ho 0,fun i => by rw [ua,ub,eq]; exact ⟨rfl,rfl⟩⟩

lemma divide_wave {u : ℕ → ℕ} (ha : Word a) (hu : Word u) (hg : 0 < G)
    (hs : ∀ i, a (s+i) = G * u i) (t : ℝ) (i : ℕ) :
    wave a (s+i) t = G * wave u i (wave a s t / G) := by
  induction i with
  | zero =>
    rw [Nat.add_zero,wave_zero,mul_div_cancel₀ _ (by positivity : (G:ℝ) ≠ 0)]
  | succ i ih =>
    have he := ha.squaring (s+i) t
    rw [ih,mul_pow,hu.squaring,hs,Nat.cast_mul,Nat.add_assoc] at he
    apply mul_left_cancel₀ (show (2:ℝ)*(G*u i) ≠ 0 from
      mul_ne_zero (by norm_num) (mul_ne_zero (by positivity)
        (by exact_mod_cast (hu.pos i).ne')))
    rw [← he]
    ring

theorem divide_test {u : ℕ → ℕ} (ha : Word a) (hu : Word u) (h : Chain a b) (ht : 0 ≤ t)
    (he : ∀ i, |wave a i t ^ 2 - square a i (b i)| ≤ 1) (hg : 0 < G)
    (hs : ∀ i, a (s+i) = G * u i ∧ b (s+i) = G * v i)
    (ho : ∀ i, Odd (v i)) (hd : ∀ i, u i ∣ v i + u (i+1)) :
    Test u (wave a s t / G) := by
  apply (test_iff hu).mpr
  refine ⟨by unfold wave; positivity,fun i => ⟨v i,⟨?_,ho i,hd i⟩,?_⟩⟩
  · have hlu : G * cap u i ≤ cap a (s+i) := by
      have hs₀ : a s = G * u 0 := (hs 0).1
      have hx := ha.bound s
      rw [hs₀] at hx
      unfold cap at *
      rw [pow_add]
      simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul_left (2^i) hx
    apply Nat.le_of_mul_le_mul_left _ hg
    calc
      _ ≤ G^3 * (128 * cap u i ^ 3) := Nat.mul_le_mul_right _ (le_self_pow₀ (show 1 ≤ G from hg) (by decide))
      _ = 128 * (G * cap u i)^3 := by ring
      _ ≤ 128 * cap a (s+i)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlu _)
      _ ≤ b (s+i) := (h.adm _).1
      _ = _ := (hs i).2
  · have sq : square a (s+i) (b (s+i)) = (G:ℝ)^2 * square u i (v i) := by
      unfold square
      rw [Nat.add_assoc,Nat.add_assoc,(hs i).2,(hs i).1,(hs (i+1)).1,(hs (i+2)).1]
      push_cast
      ring
    have hh := he (s+i)
    rw [divide_wave ha hu hg (fun i => (hs i).1),sq,mul_pow,← mul_sub,abs_mul,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ (G:ℝ)^2)] at hh
    exact le_trans (le_mul_of_one_le_left (abs_nonneg _)
      (one_le_pow₀ (by exact_mod_cast hg : (1:ℝ) ≤ G))) hh

/-- Either the primitive symbols reach 34 arbitrarily late, or this very
parameter descends to a transcendental passing parameter on the eight-cycle. -/
theorem test_dichotomy (ha : Word a) (ht : Test a t) :
    (∀ T, ∃ i ≥ T, 34 ≤ primitiveSymbol a i) ∨
    (Transcendental ℚ t ∧ ∃ s G : ℕ, 0 < G ∧ Odd G ∧
      (∀ i, a (s+i) = G * word i) ∧ Test word (wave a s t / G)) := by
  by_cases h : ∀ T, ∃ i ≥ T, 34 ≤ primitiveSymbol a i
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨T,hT⟩ := h
  obtain ⟨b,hb,he⟩ := ((test_iff ha).mp ht).realized ha
  obtain ⟨hx,ho,_⟩ := hb.state_bounds ha 0
  have hu (i) : U (state a b 0) i = primitiveSymbol a (i+1) := by
    unfold U
    rw [hb.initial ha]
    obtain ⟨_,_,_,_,_,eq⟩ := hb.common ha (i+1)
    exact eq.symm
  obtain ⟨k,_,hk⟩ := forced_thirty_three hx ho (hb.failure ha) (T := T)
    (fun i hi => by rw [hu]; exact Nat.le_of_lt_succ (hT _ (by omega : T ≤ i+1)))
  let v := fun i => V (state a b 0) (k+i)
  have hd (i) : (state a b (k+1+i)).den = v i := by
    unfold v V
    rw [hb.initial ha,show k+i+1 = k+1+i by omega]
  have hh : Tail (fun i => num (state a b (k+1+i))) v := by
    have eq : (fun i => num (state a b (k+1+i))) = (fun i => U (state a b 0) (k+i)) := by
      funext i
      unfold U
      rw [hb.initial ha,show k+i+1 = k+1+i by omega]
    rw [eq]
    exact hk
  obtain ⟨G,hg,hgo,hs⟩ := hb.scaledTail ha hh hd
  have ht' := divide_test ha word_ok hb ht.1 he hg hs hh.odd hh.div
  refine ⟨?_,k+1,G,hg,hgo,fun i => (hs i).1,ht'⟩
  intro hta
  apply test_word_transcendental ht'
  have hi (n : ℕ) : IsAlgebraic ℚ (n:ℝ)⁻¹ := by
    simpa only [Rat.cast_inv,Rat.cast_natCast] using isAlgebraic_ratCast ℚ (A := ℝ) (n:ℚ)⁻¹
  rw [wave,div_eq_mul_inv,div_eq_mul_inv]
  exact ((hta.pow _).mul (hi _)).mul (hi _)

/-- Unconditional size obstruction to algebraic parameters for arbitrary words. -/
theorem test_algebraic_large (ha : Word a) (ht : Test a t) (halg : IsAlgebraic ℚ t) :
    ∀ T, ∃ i ≥ T, 34 ≤ primitiveSymbol a i :=
  (test_dichotomy ha ht).resolve_right fun h => h.1 halg

/-- Restart the independent tests at an arbitrary index, removing exactly
the common factor at that index. The reduced symbols are preserved. -/
theorem restart (ha : Word a) (ht : Test a t) (s : ℕ) :
    ∃ u, Word u ∧ (u 0).Coprime (u 1) ∧ u 0 = primitiveSymbol a s ∧
      (∀ i, primitiveSymbol u i = primitiveSymbol a (s+i)) ∧
      Test u (wave a s t / ((a s).gcd (a (s+1)):ℝ)) := by
  obtain ⟨b,hb,he⟩ := ((test_iff ha).mp ht).realized ha
  let g := (a s).gcd (a (s+1))
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (ha.pos s)
  have hd (i : ℕ) : g ∣ a (s+i) ∧ g ∣ b (s+i) := by
    induction i with
    | zero =>
      have hu : g ∣ a s := Nat.gcd_dvd_left _ _
      exact ⟨hu,(Nat.dvd_add_iff_left (show g ∣ a (s+1) from Nat.gcd_dvd_right _ _)).mpr
        (hu.trans (hb.adm s).2.2)⟩
    | succ i ih =>
      obtain ⟨d,_,_,_,hd'⟩ := (hb.path ha).label ha (s+i)
      rw [← Nat.add_assoc]
      exact ⟨(Nat.dvd_add_iff_right ih.2).mpr (ih.1.trans (hb.adm (s+i)).2.2),
        hd' ▸ dvd_mul_of_dvd_left ih.2 d⟩
  choose u hu using fun i => (hd i).1
  choose v hv using fun i => (hd i).2
  have hw : Word u := by
    constructor
    · intro i
      have hp := ha.pos (s+i)
      rw [hu] at hp
      exact Nat.pos_of_mul_pos_left hp
    · intro i
      have gap := ha.gap (s+i)
      rw [Nat.add_assoc,hu,hu,mul_left_comm 2] at gap
      exact Nat.lt_of_mul_lt_mul_left gap
  have hc : (u 0).Coprime (u 1) := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    apply Nat.mul_left_cancel hg
    rw [← Nat.gcd_mul_left,← hu,← hu,mul_one]
    rfl
  have hn (i) : primitiveSymbol u i = primitiveSymbol a (s+i) := by
    unfold primitiveSymbol
    rw [Nat.add_assoc,hu,hu,Nat.gcd_mul_left,Nat.mul_div_mul_left _ _ hg]
  refine ⟨u,hw,hc,?_,hn,?_⟩
  · simpa [primitiveSymbol,hc.gcd_eq_one] using hn 0
  apply divide_test ha hw hb ht.1 he hg (v := v) (fun i => ⟨hu i,hv i⟩)
  · intro i
    exact (hb.adm _).2.1.of_dvd_nat (show v i ∣ b (s+i) by rw [hv]; exact dvd_mul_left _ _)
  · intro i
    have hh := (hb.adm (s+i)).2.2
    rw [Nat.add_assoc,hu,hv,hu,← mul_add] at hh
    exact Nat.dvd_of_mul_dvd_mul_left hg hh

/-- The full conjecture reduced to disjoint searches by initial symbol.
The large-symbol alternative is decoded from the real parameter and k. -/
theorem unrestricted_refined :
    (type_of% @Erdos282.erdos_282) ↔
    (∀ t : ℝ, Transcendental ℚ t → ¬ Test word t) ∧
    (∀ t : ℝ, ∀ k : ℕ, 34 ≤ k → k ≤ ⌊t⌋₊ →
      let a := symbols t k
      Word a → (a 0).Coprime (a 1) →
      (∀ T, ∃ i ≥ T, 34 ≤ primitiveSymbol a i) →
      (∀ s p, (∀ i ≥ s, a (i+p) = a i) → 8 ∣ p) → ¬ Test a t) := by
  rw [unrestricted]
  constructor
  · intro H
    exact ⟨fun t _ ht => H _ word_ok t ((test_iff word_ok).mp ht),
      fun t k _ _ hu _ _ _ ht => H _ hu t ((test_iff hu).mp ht)⟩
  rintro ⟨hs,hl⟩ a ha t hh
  have ht := (test_iff ha).mpr hh
  rcases test_dichotomy ha ht with h|⟨_,s,G,_,_,_,hw⟩
  · obtain ⟨s,_,hk⟩ := h 0
    obtain ⟨u,hu,hc,h0,hn,hv⟩ := restart ha ht s
    let r := wave a s t / ((a s).gcd (a (s+1)):ℝ)
    have hr : Hits u r := (test_iff hu).mp hv
    have he : symbols r (u 0) = u := by
      funext i
      rw [symbols,hr.decode_eq hu]
    have hh' := hl r (u 0) (h0.symm ▸ hk) (hr.search_limit hu)
    rw [he] at hh'
    refine hh' hu hc ?_ (fun _ _ hp => test_period_eight hu hv hp) hv
    intro T
    obtain ⟨j,hj,hj'⟩ := h (s+T)
    exact ⟨j-s,by omega,by rwa [hn,Nat.add_sub_of_le (by omega : s ≤ j)]⟩
  · exact hs _ (test_word_transcendental hw) hw

end
end OddGreedy.PowerTest
