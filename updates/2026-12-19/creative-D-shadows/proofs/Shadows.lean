import FormalConjectures.ErdosProblems.«282»

/-!
# Terminal continuations of prescribed length

The same construction applies to odd labels and square labels. The extra
terms have denominators B times odd squares. Each prefix denominator is
multiplied by a common odd square, including the initial denominator.
-/
namespace OMA.Shadows
open Erdos282 Filter

/-- Remainder after exactly i steps, including the original input at i = 0. -/
noncomputable def R (A : Set ℕ) (x : ℚ) : ℕ → ℚ
  | 0 => x
  | i+1 => greedyUnitFractionRem A x i

noncomputable def digit (A : Set ℕ) (x : ℚ) :=
  sInf {n | n ∈ A ∧ 1/x ≤ (n:ℚ)}

theorem onward {A : Set ℕ} {x : ℚ} {d : ℕ} (hx : 0 < x) (hd : digit A x = d)
    (i : ℕ) : R A x (i+1) = R (A \ {d}) (x-1/(d:ℚ)) i := by
  unfold digit at hd
  cases i <;> rw [R, R, greedyUnitFractionRem, if_neg (not_le.mpr hx)] <;> simp only [hd]

def Supply (A : Set ℕ) (B : ℕ) : Prop := ∃ k, ∀ h : ℕ, k < h → Odd h → B*h^2 ∈ A

theorem Supply.erase {A : Set ℕ} {B : ℕ} (ha : Supply A B) (hb : 0 < B) (d : ℕ) :
    Supply (A \ {d}) B := by
  obtain ⟨k,hk⟩ := ha
  refine ⟨max k d, fun h hh ho => ⟨hk h (by omega) ho, ?_⟩⟩
  change B*h^2 ≠ d
  have ht : h ≤ B*h^2 := by nlinarith [Nat.mul_le_mul_right (h^2) hb]
  omega

theorem Supply.chosen {A : Set ℕ} {B : ℕ} (ha : Supply A B) (hb : 0 < B) (x : ℚ) :
    digit A x ∈ A ∧ 1/x ≤ (digit A x:ℚ) := by
  obtain ⟨k,hk⟩ := ha
  obtain ⟨n,hn⟩ := exists_nat_gt (1/x)
  let h := 2*(k+n)+1
  have ho : Odd h := ⟨k+n,rfl⟩
  have hn' : n ≤ B*h^2 := by
    have he : h ≤ B*h^2 := by nlinarith [Nat.mul_le_mul_right (h^2) hb]
    exact le_trans (by unfold h; omega) he
  exact Nat.sInf_mem (s := {n | n ∈ A ∧ 1/x ≤ (n:ℚ)})
    ⟨_, hk h (by unfold h; omega) ho, hn.le.trans (by exact_mod_cast hn')⟩

/-- An upper bound using the full set of natural numbers works for any subrule. -/
theorem force {A : Set ℕ} {d : ℕ} {x : ℚ} (hd : d ∈ A) (hd1 : 1 < d)
    (hl : 1/(d:ℚ) ≤ x) (hu : x < 1/((d:ℚ)-1)) : digit A x = d := by
  have hd' : (1:ℚ) < d := by exact_mod_cast hd1
  have hx : 0 < x := lt_of_lt_of_le (by positivity) hl
  apply IsLeast.csInf_eq
  refine ⟨⟨hd, (div_le_iff₀ hx).mpr ?_⟩, ?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ (by linarith : (0:ℚ) < d)).mp hl
  · rintro n ⟨_,hn⟩
    by_contra! he
    have hn' : (n:ℚ)+1 ≤ d := by exact_mod_cast he
    rw [div_le_iff₀ hx] at hn
    rw [lt_div_iff₀ (by linarith : 0 < (d:ℚ)-1)] at hu
    nlinarith

def EndAt (A : Set ℕ) (x : ℚ) (B N t : ℕ) : Prop :=
  (∀ i < t, 0 < R A x (N+i) ∧ ∃ h : ℕ, Odd h ∧
    R A x (N+i) - R A x (N+i+1) = 1/((B:ℚ)*h^2)) ∧
  ∀ i ≥ t, R A x (N+i) = 0

theorem coprime_one {m h : ℕ} (he : h ≡ 1 [MOD m]) : h.Coprime m := by
  apply Nat.coprime_of_dvd
  intro p hp hph hpm
  have hx : h ≡ 1 [MOD p] := he.of_dvd hpm
  exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp
    (hx.symm.trans (Nat.modEq_zero_iff_dvd.mpr hph)))

theorem combine {B m t h u j : ℕ} (hh : h = B*m*t+1)
    (hu : u ≡ 1 [MOD m*h]) (hj : j.Coprime u) :
    ((h+1)*t*u^2+h^3*j).Coprime (h*u) := by
  have uh : u.Coprime h := coprime_one (hu.of_dvd (dvd_mul_left _ _))
  have th : t.Coprime h := by
    have ht : h ≡ 1 [MOD t] := by rw [hh]; simp [Nat.ModEq]
    exact (coprime_one ht).symm
  have lh : ((h+1)*t*u^2).Coprime h :=
    ((Nat.coprime_self_add_left.mpr (Nat.coprime_one_left h)).mul_left th).mul_left
      (uh.pow_left 2)
  have ru : (h^3*j).Coprime u := (uh.symm.pow_left 3).mul_left hj
  apply Nat.Coprime.mul_right
  · apply Nat.coprime_of_dvd
    intro p hp hv hp'
    have ht : p ∣ h^3*j := dvd_mul_of_dvd_left (dvd_pow hp' (by decide : (3:ℕ) ≠ 0)) _
    exact (hp.coprime_iff_not_dvd.mp (lh.symm.of_dvd_left hp'))
      ((Nat.dvd_add_left ht).mp hv)
  · apply Nat.coprime_of_dvd
    intro p hp hv hp'
    have ht : p ∣ (h+1)*t*u^2 := dvd_mul_of_dvd_right (dvd_pow hp' (by decide : (2:ℕ) ≠ 0)) _
    exact (hp.coprime_iff_not_dvd.mp (ru.symm.of_dvd_left hp'))
      ((Nat.dvd_add_right ht).mp hv)

def Shift (x y : ℚ) (m u : ℕ) : Prop :=
  0 < u ∧ Odd u ∧ u ≡ 1 [MOD m] ∧
  ∃ j : ℕ, j.Coprime u ∧ (u:ℚ)^2*(x-y) = (m:ℚ)*j

theorem Shift.prepend {x z : ℚ} {B m t h u : ℕ} (hb : 0 < B)
    (hh : h = B*m*t+1) (ho : Odd h) (hs : Shift x z (m*h) u) :
    Shift (1/(B:ℚ)+x) (1/((B:ℚ)*h^2)+z) m (h*u) := by
  obtain ⟨hp,hu,hu1,j,hj,he⟩ := hs
  have hh0 : 0 < h := by omega
  have hh1 : h ≡ 1 [MOD m] := by rw [hh, mul_right_comm]; simp [Nat.ModEq]
  refine ⟨by positivity, ho.mul hu, by simpa using hh1.mul (hu1.of_dvd (dvd_mul_right m h)),
    (h+1)*t*u^2+h^3*j, combine hh hu1 hj, ?_⟩
  push_cast at he ⊢
  have hr : (h:ℚ) = (B:ℚ)*m*t+1 := by exact_mod_cast hh
  have hf : (h:ℚ)^2 - 1 = (B:ℚ)*m*((h+1)*t) := by rw [hr]; ring
  field_simp
  linear_combination (u:ℚ)^2 * hf + B*(h:ℚ)^2 * he

theorem large {B m : ℕ} (hb : 0 < B) (hm : 0 < m) {A : Set ℕ}
    (ha : Supply A B) {ε : ℚ} (he : 0 < ε) :
    ∃ t h : ℕ, h = B*m*t+1 ∧ Odd h ∧ B*h^2 ∈ A ∧ 1 < B*h^2 ∧
      1/((B:ℚ)*h^2) < ε := by
  obtain ⟨k,hk⟩ := ha
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  let t := 2*(k+n+1)
  let h := B*m*t+1
  have heq : h = B*m*t+1 := rfl
  have ho : Odd h := ⟨B*m*(k+n+1), by unfold h t; ring⟩
  have ht : t < h := Nat.lt_succ_of_le (Nat.le_mul_of_pos_left t (by positivity))
  have hle : h ≤ B*h^2 := by nlinarith [Nat.mul_le_mul_right (h^2) hb]
  unfold t at ht
  refine ⟨t,h,heq,ho,hk h (by omega) ho,by omega, ?_⟩
  have hn' : (n:ℚ) < (B:ℚ)*h^2 := by exact_mod_cast (show n < B*h^2 by omega)
  have hz : (0:ℚ) < (B:ℚ)*h^2 := by linarith
  rw [div_lt_iff₀ hz, mul_comm]
  exact (div_lt_iff₀ he).mp (hn.trans hn')

set_option maxHeartbeats 450000 in
theorem tail {B : ℕ} (hb : 0 < B) (t : ℕ) {A : Set ℕ} (ha : Supply A B)
    {m : ℕ} (hm : 0 < m) {ε : ℚ} (he : 0 < ε) :
    ∃ z u, 0 ≤ z ∧ z < ε ∧ Shift ((t:ℚ)/B) z m u ∧ EndAt A z B 0 t := by
  induction t generalizing A m ε with
  | zero =>
    refine ⟨0,1,le_rfl,he,⟨by decide,by decide,Nat.ModEq.refl _,0,by decide,by simp⟩,
      by simp,?_⟩
    intro i _
    cases i <;> simp [R,greedyUnitFractionRem]
  | succ t ih =>
    obtain ⟨v,h,hh,ho,hd,hd1,ht⟩ := large hb hm ha he
    have hh0 : 0 < h := by omega
    let d := B*h^2
    have hd2 : (1:ℚ) < d := by exact_mod_cast hd1
    have hde : (d:ℚ) = (B:ℚ)*h^2 := by simp [d]
    rw [← hde] at ht
    have hu := one_div_lt_one_div_of_lt (by linarith : 0 < (d:ℚ)-1)
      (by linarith : (d:ℚ)-1 < d)
    obtain ⟨z,u,hz,hsmall,hs,hr,he'⟩ := ih (ha.erase hb d) (show 0 < m*h by positivity)
      (lt_min (sub_pos.mpr ht) (sub_pos.mpr hu))
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hsmall
    let y : ℚ := 1/(d:ℚ)+z
    have hly : 1/(d:ℚ) ≤ y := le_add_of_nonneg_right hz
    have hy : 0 < y := lt_of_lt_of_le (by positivity) hly
    have hdig : digit A y = d := force hd hd1 hly (by unfold y; linarith)
    have heq (i : ℕ) : R A y (i+1) = R (A \ {d}) z i := by
      rw [onward hy hdig, show y-1/(d:ℚ)=z by unfold y; ring]
    refine ⟨y,h*u,hy.le,by unfold y; linarith, ?_, ?_, ?_⟩
    · have hs' := hs.prepend hb hh ho
      rw [← hde, ← add_div, add_comm (1:ℚ)] at hs'
      simpa only [Nat.cast_succ] using hs'
    · rintro (_|i) hi
      · refine ⟨hy,h,ho,?_⟩
        rw [heq 0, R, R, ← hde]
        exact add_sub_cancel_right _ _
      · simp only [zero_add,heq]
        simpa only [zero_add] using hr i (by omega)
    · rintro (_|i) hi
      · omega
      · rw [zero_add,heq]
        simpa only [zero_add] using he' i (by omega)

/- Coordinate reduction adapted from OMA.coord_congr in the supplied
sq-repo/lean/LocalObstructions.lean by @zianyan233. -/
theorem coord_congr {x y : ℚ} {m b a : ℕ} (h : x.den ∣ m) (hb : b.Coprime m)
    (h1 : b ≡ 1 [MOD m]) (ha : a.Coprime b) (he : (b:ℚ)*(x-y) = (m:ℚ)*a)
    (hb0 : 0 < b) : y.num ≡ x.num [ZMOD (m : ℤ)] ∧ y.den ≡ x.den [MOD m] ∧
      y.den = x.den * b := by
  have hd := x.den_pos
  have hdp : 0 < (x.den:ℤ) * b := by positivity
  have hdb : IsCoprime (x.den:ℤ) (b:ℤ) := (hb.symm.of_dvd_left h).isCoprime
  have hc : IsCoprime (x.num*b - (m:ℤ)*a*x.den) ((x.den:ℤ)*b) := by
    apply IsCoprime.mul_right
    · have hxd : IsCoprime x.num (x.den:ℤ) :=
        Int.isCoprime_iff_nat_coprime.mpr (by simpa using x.reduced)
      simpa only [neg_mul, sub_eq_add_neg] using
        (hxd.mul_left hdb.symm).add_mul_right_left (-((m:ℤ)*a))
    · have hmb := ((hb.symm.isCoprime.mul_left ha.isCoprime).mul_left hdb).neg_left
      rw [sub_eq_add_neg, add_comm]
      exact hmb.add_mul_right_left x.num
  have hf : y = ((↑(x.num*b - (m:ℤ)*a*x.den) : ℚ) / (↑((x.den:ℤ)*b) : ℚ)) := by
    push_cast
    have hnum : (x.num:ℚ) = x * x.den := (div_eq_iff (by positivity)).mp x.num_div_den
    rw [hnum]
    field_simp
    linarith only [he]
  have h1' : (b:ℤ) ≡ 1 [ZMOD (m:ℤ)] := by simpa using Int.natCast_modEq_iff.mpr h1
  rw [hf]
  constructor
  · rw [Rat.num_div_eq_of_coprime hdp (Int.isCoprime_iff_nat_coprime.mp hc)]
    have hm : (m:ℤ)*a*x.den ≡ 0 [ZMOD (m:ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    simpa using (h1'.mul_left x.num).sub hm
  · have hden := Rat.den_div_eq_of_coprime hdp (Int.isCoprime_iff_nat_coprime.mp hc)
    constructor
    · rw [← Int.natCast_modEq_iff, hden]
      simpa using h1'.mul_left x.den
    · exact_mod_cast hden

def Match (m u : ℕ) (x y : ℚ) : Prop :=
  y.num ≡ x.num [ZMOD (m:ℤ)] ∧ y.den ≡ x.den [MOD m] ∧ y.den = x.den*u^2

theorem Match.lower {x y : ℚ} {m n u : ℕ} (h : Match (m*n) u x y) :
    Match m u x y :=
  ⟨h.1.of_dvd (by exact_mod_cast (dvd_mul_right m n)),h.2.1.of_dvd (dvd_mul_right m n),h.2.2⟩

theorem Shift.lower {x y : ℚ} {m n u : ℕ} (h : Shift x y (m*n) u) :
    Shift x y m u := by
  obtain ⟨hp,ho,he,j,hj,ha⟩ := h
  have hc : n.Coprime u := (coprime_one (he.of_dvd (dvd_mul_left n m))).symm
  refine ⟨hp,ho,he.of_dvd (dvd_mul_right m n),n*j,hc.mul_left hj,?_⟩
  push_cast at ha ⊢
  rw [ha, mul_assoc]

theorem Shift.match {x y : ℚ} {m u : ℕ} (h : Shift x y (m*x.den) u) :
    Match m u x y := by
  obtain ⟨hp,_,he,j,hj,ha⟩ := h
  have h1 : u^2 ≡ 1 [MOD m*x.den] := by simpa using he.pow 2
  have hs : Match (m*x.den) u x y := coord_congr (dvd_mul_left _ _) (coprime_one h1) h1
    (hj.pow_right 2) (by rw [Nat.cast_pow]; exact ha) (by positivity)
  exact hs.lower

theorem R.pos {A : Set ℕ} {x : ℚ} {N : ℕ} (h : 0 < R A x N) : 0 < x := by
  cases N with
  | zero => exact h
  | succ n =>
    by_contra! hn
    rw [R,greedyUnitFractionRem,if_pos hn] at h
    exact lt_irrefl _ h

theorem same_digit {A : Set ℕ} {x y : ℚ} {d : ℕ}
    (hd : d ∈ A) (hp : 0 < d) (he : digit A x = d)
    (hl : 1/(d:ℚ) < y) (hu : y < x) : digit A y = d := by
  have hy : 0 < y := lt_trans (by positivity) hl
  apply IsLeast.csInf_eq
  refine ⟨⟨hd, (div_le_iff₀ hy).mpr ?_⟩, ?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ (by positivity : (0:ℚ) < d)).mp hl.le
  · rintro n ⟨hn,hf⟩
    rw [← he]
    exact Nat.sInf_le (s := {n | n ∈ A ∧ 1/x ≤ (n:ℚ)})
      ⟨hn, (one_div_lt_one_div_of_lt hy hu).le.trans hf⟩

/-- The prescribed positive prefix and the full length of the new tail. -/
def Tracks (A : Set ℕ) (x y : ℚ) (N m u : ℕ) : Prop :=
  ∀ i ≤ N, 0 < R A y i ∧ x-y = R A x i - R A y i ∧ Match m u (R A x i) (R A y i)

def Replacement (A : Set ℕ) (x : ℚ) (N m B t : ℕ) : Prop :=
  ∃ y u, 0 < y ∧ y < x ∧ Shift x y m u ∧ Tracks A x y N m u ∧ EndAt A y B N t

/-- A positive cut with R = t/B can be continued to a stop in exactly t
more steps at a smaller input. This requires a supply of B times odd squares. -/
theorem prescribed {N B t m : ℕ} {A : Set ℕ} {x : ℚ}
    (hb : 0 < B) (hm : 0 < m) (ha : Supply A B) (hr : 0 < R A x N)
    (ht : R A x N = (t:ℚ)/B) : Replacement A x N m B t := by
  induction N generalizing A x m with
  | zero =>
    rw [R] at hr ht
    have ht0 : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp [ht] at hr)
    obtain ⟨y,u,_,hxy,hs,he⟩ := tail hb t ha (Nat.mul_pos hm x.den_pos) hr
    rw [← ht] at hs
    have hy : 0 < y := (he.1 0 ht0).1
    refine ⟨y,u,hy,hxy,hs.lower,?_,he⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    exact ⟨hy,rfl,hs.match⟩
  | succ N ih =>
    have hx := R.pos hr
    let d := digit A x
    obtain ⟨hmem,hle⟩ := ha.chosen hb x
    have hd : 0 < d := by
      exact_mod_cast (lt_of_lt_of_le (show (0:ℚ) < 1/x by positivity) hle)
    have hdx : digit A x = d := rfl
    rw [onward hx hdx] at hr ht
    obtain ⟨z,u,hz,hzx,hs,htrack,hend⟩ :=
      ih (Nat.mul_pos hm x.den_pos) (ha.erase hb d) hr ht
    let y := 1/(d:ℚ)+z
    have hy : 0 < y := by unfold y; positivity
    have hxy : y < x := by unfold y; linarith
    have hdy : digit A y = d := same_digit hmem hd hdx (by unfold y; linarith) hxy
    have hstep (j : ℕ) : R A y (j+1) = R (A \ {d}) z j := by
      rw [onward hy hdy, show y-1/(d:ℚ)=z by unfold y; ring]
    have hdiff : x-y = x-1/(d:ℚ)-z := by unfold y; ring
    have hs' : Shift x y (m*x.den) u := by unfold Shift; rw [hdiff]; exact hs
    refine ⟨y,u,hy,hxy,hs'.lower,?_,?_,?_⟩
    · rintro (_|i) hi
      · exact ⟨hy,rfl,hs'.match⟩
      · rw [hstep, onward hx hdx, hdiff]
        obtain ⟨hp,he,hc⟩ := htrack i (by omega)
        exact ⟨hp,he,hc.lower⟩
    · intro i hi
      rw [Nat.succ_add,hstep,hstep]
      exact hend.1 i hi
    · intro i hi
      rw [Nat.succ_add,hstep]
      exact hend.2 i hi

theorem odd_rem {A : Set ℕ} {x : ℚ} {N : ℕ} (hx : Odd x.den)
    (ha : Supply A 1) (ho : A ⊆ {n | Odd n}) (hr : 0 < R A x N) :
    Odd (R A x N).den := by
  induction N generalizing A x with
  | zero => exact hx
  | succ N ih =>
    have h := R.pos hr
    let d := digit A x
    obtain ⟨hd,hle⟩ := ha.chosen (by decide) x
    have hp : 0 < d := by exact_mod_cast (lt_of_lt_of_le (show (0:ℚ) < 1/x by positivity) hle)
    have he : digit A x = d := rfl
    rw [onward h he] at hr ⊢
    apply ih _ (ha.erase (by decide) d) (fun _ hn => ho hn.1) hr
    apply Odd.of_dvd_nat _ (Rat.sub_den_dvd _ _)
    rw [one_div,Rat.inv_natCast_den_of_pos hp]
    exact hx.mul (ho hd)

theorem numerator {r : ℚ} (hp : 0 < r) : r = (r.num.toNat:ℚ)/r.den := by
  have h1 := Int.toNat_of_nonneg (Rat.num_pos.mpr hp).le
  have h2 : (r.num.toNat:ℚ) = r.num := by exact_mod_cast h1
  rw [h2,r.num_div_den]

/-- All positive odd multiples of the current numerator can be exact
continuation lengths. The multiplier s is prescribed in advance. -/
theorem odd {x : ℚ} {N m s : ℕ} (hx : Odd x.den)
    (hr : 0 < R {n | Odd n} x N) (hm : 0 < m) (hs : Odd s) :
    Replacement {n | Odd n} x N m
      ((R {n | Odd n} x N).den*s) ((R {n | Odd n} x N).num.toNat*s) := by
  have ho : Supply {n | Odd n} 1 := ⟨0, fun h _ hh => by simpa using (hh.pow (n:=2))⟩
  have hd := odd_rem hx ho Set.Subset.rfl hr
  have hp : 0 < s := by rw [Nat.odd_iff] at hs; omega
  apply prescribed (Nat.mul_pos (Rat.den_pos _) hp) hm
    ⟨0, fun _ _ hh => (hd.mul hs).mul hh.pow⟩ hr
  rw [Nat.cast_mul,Nat.cast_mul,mul_div_mul_right _ _ (by positivity : (s:ℚ) ≠ 0)]
  exact numerator hr

/-- The same construction works for the square variant, at any positive cut. -/
theorem squares {x : ℚ} {N m s : ℕ}
    (hr : 0 < R {n | IsSquare n} x N) (hm : 0 < m) (hs : 0 < s) :
    Replacement {n | IsSquare n} x N m
      (((R {n | IsSquare n} x N).den*s)^2)
      ((R {n | IsSquare n} x N).num.toNat*(R {n | IsSquare n} x N).den*s^2) := by
  let r := R {n | IsSquare n} x N
  have hd := r.den_pos
  have h : Supply {n | IsSquare n} ((r.den*s)^2) :=
    ⟨0, fun h _ _ => ⟨r.den*s*h,by ring⟩⟩
  apply prescribed (pow_pos (Nat.mul_pos hd hs) _) hm h hr
  have he : r = (r.num.toNat:ℚ)/r.den := numerator hr
  change r = ((r.num.toNat*r.den*s^2:ℕ):ℚ)/(((r.den*s)^2:ℕ):ℚ)
  push_cast
  calc
    _ = _ := he
    _ = _ := by field_simp

end OMA.Shadows
#print axioms OMA.Shadows.odd
#print axioms OMA.Shadows.squares

namespace OMA.Shadows
open Erdos282 Filter

/-- At step j the used labels are below 1/x + 2j. -/
def Available (A : Set ℕ) (x : ℚ) (j : ℕ) : Prop :=
  ∀ d : ℕ, Odd d → 1/x + 2*j ≤ (d:ℚ) → d ∈ A

theorem Available.bound {A : Set ℕ} {x : ℚ} {j : ℕ} (ha : Available A x j)
    (hx : 0 < x) (hu : x ≤ 1) : 0 < digit A x ∧
      (digit A x:ℚ) < 1/x + 2*j + 2 := by
  have ht : 1 ≤ 1/x := (le_div_iff₀ hx).mpr (by linarith)
  let a := (1/x + 2*(j:ℚ) - 1)/2
  have hp : 0 ≤ a := by unfold a; linarith [Nat.cast_nonneg (α:=ℚ) j]
  let d := 2*⌈a⌉₊ + 1
  have hl : 1/x + 2*j ≤ (d:ℚ) := by
    have h := Nat.le_ceil a
    unfold d
    push_cast
    unfold a at *
    linarith
  have hh : (d:ℚ) < 1/x + 2*j + 2 := by
    have h := Nat.ceil_lt_add_one hp
    unfold d
    push_cast
    unfold a at *
    linarith
  let S := {n | n ∈ A ∧ 1/x ≤ (n:ℚ)}
  have hd : d ∈ S := ⟨ha d ⟨_,rfl⟩ hl, by linarith⟩
  have h1 := (Nat.sInf_mem (s := S) ⟨_, hd⟩).2
  have h2 : sInf S ≤ d := Nat.sInf_le hd
  exact ⟨by exact_mod_cast (lt_of_lt_of_le (show (0:ℚ) < 1/x by positivity) h1),
    lt_of_le_of_lt (by exact_mod_cast h2) hh⟩

theorem one_step {x : ℚ} {d j : ℕ} (hx : 0 < x) (hu : ((j:ℚ)+2)*x ≤ 2)
    (hd : 0 < d) (hd' : (d:ℚ) < 1/x + 2*j + 2) :
    ((j:ℚ)+3)*(x-1/(d:ℚ)) ≤ 2 := by
  have h1 : (d:ℚ)*x < 1 + (2*(j:ℚ)+2)*x := by
    have := mul_lt_mul_of_pos_right hd' hx
    rw [add_mul,add_mul,div_mul_cancel₀ _ hx.ne'] at this
    linarith
  have h2 : (2*(j:ℚ)+2)*x ≤ (j:ℚ)+2 := by
    apply le_of_mul_le_mul_left _ (show 0 < (j:ℚ)+2 by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*(j:ℚ)+2 by positivity),
      sq_nonneg (j:ℚ)]
  have h3 : x ≤ ((j:ℚ)+3)*(1/(d:ℚ)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < (d:ℚ))]
    linarith
  linarith

theorem rem_bound {A : Set ℕ} {x : ℚ} {j n : ℕ}
    (h : 0 < R A x n) (hu : ((j:ℚ)+2)*x ≤ 2) (ha : Available A x j) :
    ((j:ℚ)+n+2)*R A x n ≤ 2 := by
  induction n generalizing A x j with
  | zero => simpa [R] using hu
  | succ n ih =>
    have hx := R.pos h
    have hu' : x ≤ 1 := by nlinarith
    let d := digit A x
    obtain ⟨hd,hb⟩ := ha.bound hx hu'
    have hd' : digit A x = d := rfl
    rw [onward hx hd'] at h ⊢
    have hy := R.pos h
    have hlt : x - 1/(d:ℚ) < x := sub_lt_self _ (by unfold d; positivity)
    have inv := one_div_lt_one_div_of_lt hy hlt
    have ha' : Available (A \ {d}) (x-1/(d:ℚ)) (j+1) := by
      intro k hk hl
      push_cast at hl
      refine ⟨ha k hk (by linarith),?_⟩
      change k ≠ d
      intro he
      rw [he,← hd'] at hl
      linarith
    have hn : (((j+1:ℕ):ℚ)+2)*(x-1/(d:ℚ)) ≤ 2 := by
      push_cast
      linarith [one_step hx hu hd hb]
    have hi := ih h hn ha'
    push_cast at hi ⊢
    linarith

theorem EndAt.eventual {A : Set ℕ} {x : ℚ} {B N t : ℕ} (h : EndAt A x B N t) :
    greedyUnitFractionRem A x =ᶠ[atTop] 0 := by
  filter_upwards [eventually_ge_atTop (N+t)] with i hi
  have he := h.2 (i+1-N) (by omega)
  rw [show N+(i+1-N)=i+1 by omega,R] at he
  exact he

/-- Archimedean and finite-place approximation in the odd problem, with
a prescribed odd multiple of the residual numerator as the exact tail length. -/
theorem odd_shadow {N m s : ℕ} {x : ℚ}
    (hx : x ∈ Set.Ioo 0 1) (hd : Odd x.den)
    (hr : 0 < R {n | Odd n} x N) (hm : 0 < m) (hs : Odd s) :
    ∃ y : ℚ, ∃ u : ℕ, 0 < y ∧ y < x ∧ x-y < 2/((N:ℚ)+2) ∧
      Odd y.den ∧ Odd u ∧ u ≡ 1 [MOD m] ∧ Tracks {n | Odd n} x y N m u ∧
      EndAt {n | Odd n} y ((R {n | Odd n} x N).den*s) N
        ((R {n | Odd n} x N).num.toNat*s) ∧
      greedyUnitFractionRem {n | Odd n} y =ᶠ[atTop] 0 := by
  obtain ⟨y,u,hp,hxy,hshift,ht,he⟩ := odd hd hr hm hs
  have hu : ((0:ℕ):ℚ) + 2 = 2 := by norm_num
  have hbound := rem_bound (j:=0) hr (by rw [hu]; linarith [hx.2]) (fun _ ho _ => ho)
  rw [Nat.cast_zero,zero_add] at hbound
  have hden : y.den = x.den*u^2 := (ht 0 (Nat.zero_le _)).2.2.2.2
  refine ⟨y,u,hp,hxy,?_,by rw [hden]; exact hd.mul hshift.2.1.pow,
    hshift.2.1,hshift.2.2.1,ht,he,he.eventual⟩
  obtain ⟨hy,hδ,_⟩ := ht N le_rfl
  rw [hδ]
  apply lt_of_lt_of_le (sub_lt_self _ hy)
  rw [le_div_iff₀ (by positivity : (0:ℚ) < N+2),mul_comm]
  exact hbound

end OMA.Shadows
#print axioms OMA.Shadows.odd_shadow
