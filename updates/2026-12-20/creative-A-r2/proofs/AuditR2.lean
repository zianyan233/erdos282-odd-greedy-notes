import FormalConjectures.ErdosProblems.«282»

/-!
# Rigidity of a gap recurrence on the actual odd greedy remainders

The first namespace reproduces the fresh tail bridge by @zianyan233
and contributors from odd-repo/lean/forced_word.lean at e18ab15,
lines 14–16, 91–119, 402–721 and 744. Its source license follows.
The new proofs start in namespace OddAudit.
MIT License

Copyright (c) 2026 Yuanhongde Wang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
open Filter Erdos282

namespace OddGreedy.Forced
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option Elab.async false

/-- One positive step in reduced terms with exact cancellation factor g. -/
structure Step (a b c e n g : ℕ) : Prop where
  ab : a.Coprime b
  ce : c.Coprime e
  ob : Odd b
  on' : Odd n
  eq : a*n = b + g*c
  eq' : b*n = g*e
  gap : g*c < 2*a

variable {a b c e n g : ℕ}

lemma Step.reduced (h : Step a b c e n g) : a.Coprime (g*c) := by
  have hd : (a.gcd (g*c)) ∣ b := by
    have hd : (a.gcd (g*c)) ∣ b + g*c :=
      h.eq ▸ dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
    exact (Nat.dvd_add_iff_left (Nat.gcd_dvd_right _ _)).mpr hd
  exact Nat.coprime_iff_gcd_eq_one.mpr <| Nat.eq_one_of_dvd_one
    (h.ab.gcd_eq_one ▸ (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hd : a.gcd (g*c) ∣ a.gcd b))

lemma Step.odd (h : Step a b c e n g) : Odd g ∧ Odd e := by
  have p := h.ob.mul h.on'
  rw [h.eq'] at p
  exact ⟨p.of_dvd_nat (dvd_mul_right _ _), p.of_dvd_nat (dvd_mul_left _ _)⟩

noncomputable abbrev rem := greedyUnitFractionRem
/-- Some remainder with index at least k is nonzero. -/
def Alive (A : Set ℕ) (x : ℚ) (k : ℕ) : Prop := ∃ i ≥ k, rem A x i ≠ 0
noncomputable def pick (A : Set ℕ) (x : ℚ) :=
  sInf { n | n ∈ A ∧ 1 / x ≤ n }

variable {A : Set ℕ} {x y : ℚ}

variable {k : ℕ}

lemma live_of_failure (h : ¬ (rem A x =ᶠ[atTop] 0)) (k : ℕ) : Alive A x k := by
  by_contra! hn
  apply h
  refine eventually_atTop.mpr ⟨k,fun i hi => ?_⟩
  by_contra he
  exact hn ⟨i,hi,he⟩

lemma Alive.pos (h : Alive A x k) : 0 < x := by
  obtain ⟨i,_,hi⟩ := h
  by_contra! hn
  apply hi
  rw [rem, greedyUnitFractionRem, if_pos hn]

lemma rem_succ (h : 0 < x) (t : ℕ) :
    rem A x (t+1) = rem (A \ {pick A x}) (x-1/pick A x) t := by
  rw [rem, greedyUnitFractionRem, if_neg (not_le.mpr h)]
  rfl

lemma Alive.sub_eq (h : Alive A x k) :
    rem A x 0 = x - 1/pick A x := by
  rw [rem, greedyUnitFractionRem, if_neg (not_le.mpr h.pos)]
  rfl

lemma Alive.next (h : Alive A x (k+1)) :
    Alive (A \ {pick A x}) (x-1/pick A x) k := by
  have hx := h.pos
  obtain ⟨_|i,hi,hh⟩ := h
  · omega
  rw [rem_succ hx] at hh
  exact ⟨i,by omega,hh⟩

lemma Alive.positive_step (h : Alive A x k) : 0 < x-1/pick A x := by
  have hx := h.pos
  have hs := h.sub_eq
  obtain ⟨_|i,_,hh⟩ := h
  · rw [hs] at hh
    refine lt_of_le_of_ne ?_ (Ne.symm hh)
    apply sub_nonneg.mpr
    let S := {n | n ∈ A ∧ 1/x ≤ n}
    rcases S.eq_empty_or_nonempty with he|he
    · have hp : pick A x = 0 := by change sInf S = 0; rw [he, Nat.sInf_empty]
      rw [hp]
      simpa using hx.le
    · have hp : pick A x ∈ S := Nat.sInf_mem he
      have hf : 1/x ≤ (pick A x : ℚ) := hp.2
      have hn : (0:ℚ) < pick A x := lt_of_lt_of_le (by positivity) hf
      exact (div_le_iff₀' hn).mpr ((div_le_iff₀ hx).mp hf)
  · rw [rem_succ hx] at hh
    exact Alive.pos (k := 0) ⟨i, Nat.zero_le _, hh⟩

def num (x : ℚ) := x.num.natAbs

lemma positive_num (h : 0 < x) : 0 < num x := by
  have := Rat.num_pos.mpr h
  unfold num
  omega

lemma as_fraction (h : 0 < x) : (num x : ℚ) / x.den = x := by
  have e : (num x : ℤ) = x.num := by have := Rat.num_nonneg.mpr h.le; unfold num; omega
  rw [← Int.cast_natCast, e, Rat.num_div_den]

lemma reduced_step (hx : 0 < x) (hy : 0 < y) (hn : 0 < n) (he : y = x - 1/n) :
    ∃ g : ℕ, num x * n = x.den + g*num y ∧ x.den*n = g*y.den := by
  have h₁ : (num x*n)*y.den = x.den*y.den + x.den*n*num y := by
    have h' : (num y : ℚ)/y.den = (num x : ℚ)/x.den - 1/n := by
      rw [as_fraction hx, as_fraction hy, he]
    have hb : 0 < x.den := x.den_pos
    have hd : 0 < y.den := y.den_pos
    have hh : ((num x : ℚ)*n)*y.den =
        (x.den : ℚ)*y.den + (x.den : ℚ)*n*num y := by
      field_simp at h'
      linarith
    exact_mod_cast hh
  have hd : y.den ∣ x.den*n*num y := by
    apply (Nat.dvd_add_iff_right (dvd_mul_left _ _)).mpr
    rw [← h₁]
    exact dvd_mul_left _ _
  obtain ⟨g,hg⟩ := y.reduced.symm.dvd_of_dvd_mul_right hd
  rw [mul_comm y.den] at hg
  refine ⟨g, Nat.mul_right_cancel y.den_pos ?_, hg⟩
  rw [h₁, hg]
  ring

/-- Every eligible odd denominator is still available. -/
structure Fresh (A : Set ℕ) (x : ℚ) : Prop where
  odd : ∀ n ∈ A, Odd n
  avail : ∀ k : ℕ, Odd k → 1/x ≤ k → k ∈ A
  small : x < 2/3
  den : Odd x.den

lemma Fresh.least (f : Fresh A x) :
    Odd (pick A x) ∧ 1/x ≤ pick A x ∧
    ∀ k : ℕ, Odd k → 1/x ≤ k → pick A x ≤ k := by
  let S := {n | n ∈ A ∧ 1/x ≤ n}
  have hS : S.Nonempty := by
    obtain ⟨k,hk⟩ := exists_nat_gt (1/x)
    have ht : 1/x ≤ ((2*k+1 : ℕ) : ℚ) := by push_cast; linarith
    exact ⟨_, f.avail _ ⟨k,rfl⟩ ht, ht⟩
  have h : pick A x ∈ S := Nat.sInf_mem hS
  exact ⟨f.odd _ h.1, h.2, fun k hk he =>
    Nat.sInf_le (s := S) (show k ∈ S from ⟨f.avail _ hk he, he⟩)⟩

lemma Alive.two (h : Alive A x k) (f : Fresh A x) : 2 ≤ num x := by
  have hp := h.pos
  have ht := positive_num hp
  by_contra! hsmall
  have e : num x = 1 := by omega
  have hb := as_fraction hp
  rw [e, Nat.cast_one] at hb
  have hf : 1/x = (x.den : ℚ) := by
    calc
      _ = 1 / (1 / (x.den : ℚ)) := congrArg (1 / ·) hb.symm
      _ = _ := by simp
  have he : pick A x = x.den := by
    apply le_antisymm (f.least.2.2 _ f.den hf.le)
    have hr := f.least.2.1
    rw [hf] at hr
    exact_mod_cast hr
  have hh := h.positive_step
  rw [he, hb, sub_self] at hh
  exact lt_irrefl _ hh

lemma Alive.move (h : Alive A x k) (f : Fresh A x) :
    Fresh (A \ {pick A x}) (x-1/pick A x) ∧
    ∃ g, Step (num x) x.den (num (x-1/pick A x)) (x-1/pick A x).den (pick A x) g := by
  set n := pick A x
  have hx := h.pos
  have hy := h.positive_step
  obtain ⟨ho, hf, hl⟩ := f.least
  have hs := f.small
  have hn : 1 < n := by
    have hr := (div_le_iff₀ hx).mp hf
    by_contra! ht
    have hq : (n : ℚ) ≤ 1 := by exact_mod_cast ht
    nlinarith
  have hn' : 3 ≤ n := by have := Nat.odd_iff.mp ho; omega
  have hgap : ((n : ℚ)-2)*x < 1 := by
    have hp : ((n-2 : ℕ) : ℚ) < 1/x := by
      by_contra! he
      have hl' := hl _ (show Odd (n-2) by rw [Nat.odd_iff]; have := Nat.odd_iff.mp ho; omega) he
      omega
    rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat] at hp
    exact (lt_div_iff₀ hx).mp hp
  obtain ⟨g, h₁, h₂⟩ := reduced_step hx hy (show 0 < n by omega) rfl
  have hg : num x*n < x.den + 2*num x := by
    have hd := x.den_pos
    have he : ((n : ℚ)-2)*((num x : ℚ)/x.den) < 1 := by rw [as_fraction hx]; exact hgap
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity : (0:ℚ) < x.den)] at he
    have hh : (num x : ℚ)*n < (x.den : ℚ)+2*num x := by linarith
    exact_mod_cast hh
  have step : Step (num x) x.den (num (x-1/n)) (x-1/n).den n g :=
    ⟨x.reduced, Rat.reduced _, f.den, ho, h₁, h₂, by rw [h₁] at hg; exact Nat.lt_of_add_lt_add_left hg⟩
  have hnx : (n : ℚ)*x < 2 := by
    by_cases k : n = 3
    · rw [k]; norm_num; linarith
    have hk : 4 ≤ (n : ℚ) := by exact_mod_cast (by omega : 4 ≤ n)
    nlinarith
  have hi : (n : ℚ) < 1/(x-1/n) := by
    rw [lt_div_iff₀ hy, mul_sub, mul_one_div_cancel (by positivity : (n:ℚ) ≠ 0)]
    linarith
  refine ⟨⟨fun k hk => f.odd _ hk.1, ?_, (sub_lt_self x (by positivity : (0:ℚ) < 1/n)).trans hs, step.odd.2⟩,
    g, step⟩
  intro k hk he
  have hnk : n < k := by exact_mod_cast hi.trans_le he
  exact ⟨f.avail _ hk (hf.trans (by exact_mod_cast hnk.le)), ne_of_gt hnk⟩

/-- After t steps the remaining run agrees with one where every eligible odd number is available. -/
def Clear (A : Set ℕ) (x : ℚ) (t k : ℕ) : Prop :=
  ∃ B y, Alive B y k ∧ Fresh B y ∧ ∀ i, rem A x (t+i) = rem B y i

lemma Clear.next {t : ℕ} (h : Clear A x t (k+1)) : Clear A x (t+1) k := by
  obtain ⟨B,y,hb,fb,he⟩ := h
  exact ⟨_,_,hb.next,(hb.move fb).1,fun i => by
    rw [Nat.succ_add, ← Nat.add_succ, he, rem_succ hb.pos]⟩

lemma Alive.clear {t : ℕ} (h : Alive A x (t+k)) (f : Fresh A x) : Clear A x t k := by
  induction t generalizing k with
  | zero =>
    rw [Nat.zero_add] at h
    exact ⟨_,_,h,f,by simp⟩
  | succ t ih =>
    rw [Nat.succ_add, ← Nat.add_succ] at h
    exact (ih h).next

lemma shift_clear {t : ℕ} (h : 0 < x)
    (hc : Clear (A \ {pick A x}) (x-1/pick A x) t k) : Clear A x (t+1) k := by
  obtain ⟨B,y,hb,fb,he⟩ := hc
  exact ⟨B,y,hb,fb,fun i => by rw [Nat.succ_add, rem_succ h,he]⟩

/-- A possible initial segment with consecutive odd choices beginning at 3. -/
structure Early (A : Set ℕ) (x : ℚ) (d : ℕ) (r : ℚ) : Prop where
  odd : Odd d
  mem : ∀ n : ℕ, n ∈ A ↔ Odd n ∧ (n = 1 ∨ d ≤ n)
  top : x < 1
  upper : x < r
  den : Odd x.den

variable {d t : ℕ} {r : ℚ}

lemma Early.fresh (p : Early A x d r) (hx : 0 < x) (hs : x < 1/d) (hd : 3 ≤ d) :
    Fresh A x := by
  have hd' : (3:ℚ) ≤ d := by exact_mod_cast hd
  have h : (d:ℚ) < 1/x := (lt_div_iff₀' hx).mpr ((lt_div_iff₀ (by positivity : (0:ℚ) < d)).mp hs)
  refine ⟨fun n hn => ((p.mem _).mp hn).1, ?_, ?_, p.den⟩
  · intro k hk he
    exact (p.mem k).mpr ⟨hk, Or.inr (by exact_mod_cast (h.le.trans he))⟩
  · have := (lt_div_iff₀' hx).mp h
    nlinarith

lemma Early.more (h : Alive A x (t+1+k)) (p : Early A x d r) (hd : 3 ≤ d)
    (ih : ∀ {B : Set ℕ} {y : ℚ}, Alive B y (t+k) → Early B y (d+2) (r-1/d) → Clear B y t k) :
    Clear A x (t+1) k := by
  by_cases hs : x < 1/d
  · exact h.clear (p.fresh h.pos hs hd)
  have hf : 1/x ≤ d := by
    rw [div_le_iff₀' h.pos]
    exact (div_le_iff₀ (by positivity : (0:ℚ) < d)).mp (le_of_not_gt hs)
  have he : pick A x = d := by
    apply IsLeast.csInf_eq
    refine ⟨⟨(p.mem d).mpr ⟨p.odd, Or.inr le_rfl⟩,hf⟩, ?_⟩
    rintro n ⟨hn,hfit⟩
    rcases ((p.mem n).mp hn).2 with rfl|hn'
    · have hh := (div_le_iff₀ h.pos).mp hfit
      rw [Nat.cast_one, one_mul] at hh
      exact (not_le_of_gt p.top hh).elim
    · exact hn'
  apply shift_clear h.pos
  rw [Nat.succ_add] at h
  apply ih h.next
  rw [he]
  have hy := h.positive_step
  rw [he] at hy
  obtain ⟨g, _, hg⟩ := reduced_step h.pos hy (show 0 < d by omega) rfl
  have ho := p.den.mul p.odd
  rw [hg] at ho
  refine ⟨by rw [Nat.odd_iff]; have := Nat.odd_iff.mp p.odd; omega, ?_,
    (sub_lt_self _ (by positivity : (0:ℚ) < 1/d)).trans p.top, by linarith [p.upper],
    ho.of_dvd_nat (dvd_mul_left _ _)⟩
  intro n
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, p.mem, Nat.odd_iff]
  have := Nat.odd_iff.mp p.odd
  omega

/-- Either the next consecutive odd number is too small, after which all previous
choices are ineligible, or 3,5,7,9,11,13 are taken and the remainder is below 1/15. -/
lemma ready {x : ℚ} (hx : x ∈ Set.Ioo 0 1) (hx_den : Odd x.den)
    {t : ℕ} (h : Alive {n | Odd n} x (t+k)) (ht : 6 ≤ t) : Clear {n | Odd n} x t k := by
  induction t, ht using Nat.le_induction generalizing k with
  | succ _ _ ih =>
    rw [Nat.succ_add, ← Nat.add_succ] at h
    exact (ih h).next
  | base =>
    have p : Early {n | Odd n} x 3 1 := by
      refine ⟨by decide, ?_, hx.2, hx.2, hx_den⟩
      intro n
      change Odd n ↔ _
      rw [Nat.odd_iff]
      omega
    iterate 6
      apply Early.more h p (by decide)
      clear h p
      intro B y h p
    have hf := p.fresh h.pos (p.upper.trans (by norm_num)) (by decide)
    exact h.clear hf

/-- Absolute reduced numerator of the remainder after i+1 odd choices. -/
noncomputable def U (x : ℚ) (i : ℕ) :=
  num (greedyUnitFractionRem {n | Odd n} x i)

lemma ready_inf (hx : x ∈ Set.Ioo 0 1) (hx_den : Odd x.den)
    (h : ¬ (greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0))
    {t : ℕ} (ht : 6 ≤ t) : Clear {n | Odd n} x t 2 :=
  ready hx hx_den (live_of_failure h _) ht

lemma tail_info {t : ℕ} (hc : Clear {n | Odd n} x t 2) :
    let y := rem {n | Odd n} x t
    let z := rem {n | Odd n} x (t+1)
    0 < U x (t+1) ∧ U x t < y.den ∧
      ∃ n g, Step (U x t) y.den (U x (t+1)) z.den n g := by
  obtain ⟨B,w,hb,fb,he⟩ := hc
  have hm := he 0
  rw [Nat.add_zero, hb.sub_eq] at hm
  have hm' := he 1
  rw [show 1 = 0+1 by rfl, rem_succ hb.pos, hb.next.sub_eq] at hm'
  simp only [U, rem] at *
  rw [hm, hm']
  have hsmall := (hb.move fb).1.small
  refine ⟨positive_num hb.next.next.pos, ?_, _, (hb.next.move (hb.move fb).1).2⟩
  have hh := as_fraction hb.next.pos
  have he' : (num (w-1/pick B w) : ℚ) / (w-1/pick B w).den < 1 := by rw [hh]; linarith
  have hf := (div_lt_iff₀ (by exact_mod_cast (w-1/pick B w).den_pos :
      (0:ℚ) < (w-1/pick B w).den)).mp he'
  rw [one_mul] at hf
  exact_mod_cast hf


/-- Reduced denominator of the upstream remainder after i+1 choices. -/
noncomputable def V (x : ℚ) (i : ℕ) :=
  (greedyUnitFractionRem {n | Odd n} x i).den

lemma two_inf (hx : x ∈ Set.Ioo 0 1) (hx_den : Odd x.den)
    (h : ¬ (greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0))
    {t : ℕ} (ht : 6 ≤ t) : 2 ≤ U x t := by
  obtain ⟨B,w,hb,fb,he⟩ := ready_inf hx hx_den h ht
  have hm := he 0
  rw [Nat.add_zero, hb.sub_eq] at hm
  change 2 ≤ num (rem {n | Odd n} x t)
  rw [hm]
  exact hb.next.two (hb.move fb).1

end OddGreedy.Forced

namespace OddAudit

open OddGreedy.Forced


/-- Positive reduced steps, with the exact choices and cancellations. -/
structure Trace (a b d g : ℕ → ℕ) : Prop where
  two : ∀ i, 2 ≤ a i
  proper : ∀ i, a i < b i
  step : ∀ i, Step (a i) (b i) (a (i+1)) (b (i+1)) (d i) (g i)

noncomputable def A (x : ℚ) (m i : ℕ) := U x (m+i)
noncomputable def B (x : ℚ) (m i : ℕ) := V x (m+i)

/-- The starting remainder index can be any m ≥ 6. -/
theorem upstream {x : ℚ} (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den)
    (hl : ¬ (greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0))
    {m : ℕ} (hm : 6 ≤ m) :
    ∃ d g, Trace (A x m) (B x m) d g := by
  have info (i : ℕ) : A x m i < B x m i ∧
      ∃ d g, Step (A x m i) (B x m i) (A x m (i+1)) (B x m (i+1)) d g :=
    (tail_info (ready_inf hx ho hl (show 6 ≤ m+i by omega))).2
  choose d g hs using fun i => (info i).2
  exact ⟨d,g, fun i => two_inf hx ho hl (show 6 ≤ m+i by omega),
    fun i => (info i).1, hs⟩

def cost (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => cost g i * g i

/-- The unreduced numerator, with the denominator multiplied by each choice. -/
def T (a g : ℕ → ℕ) (i : ℕ) := cost g i * a i
def W (b g : ℕ → ℕ) (i : ℕ) := cost g i * b i

/-- The difference from the current reciprocal to the least eligible odd choice. -/
def gap (a g : ℕ → ℕ) (i : ℕ) : ℚ := ↑(g i * a (i+1)) / (a i : ℚ)

variable {a b d g : ℕ → ℕ}

namespace Trace
variable (h : Trace a b d g)
include h

lemma apos (i : ℕ) : 0 < a i := by have := h.two i; omega
lemma gpos (i : ℕ) : 0 < g i := by have := Nat.odd_iff.mp (h.step i).odd.1; omega
lemma dlarge (i : ℕ) : 1 < d i := by
  by_contra! hl
  have he := (h.step i).eq
  have hp := h.proper i
  have hu := Nat.mul_le_mul_left (a i) hl
  omega

lemma cpos (i : ℕ) : 0 < cost g i := by
  induction i with
  | zero => exact Nat.zero_lt_one
  | succ i ih => exact mul_pos ih (h.gpos i)

lemma tpos (i : ℕ) : 0 < T a g i := mul_pos (h.cpos i) (h.apos i)

lemma tlt (i : ℕ) : T a g (i+1) < 2 * T a g i := by
  unfold T
  rw [cost]
  nlinarith only [Nat.mul_lt_mul_of_pos_left (h.step i).gap (h.cpos i)]

lemma teq (i : ℕ) : T a g i * d i = W b g i + T a g (i+1) := by
  unfold T W
  rw [cost, mul_assoc, (h.step i).eq]
  ring

lemma weq (i : ℕ) : W b g i * d i = W b g (i+1) := by
  unfold W
  rw [cost, mul_assoc, (h.step i).eq', mul_assoc]

lemma gap_actual (i : ℕ) : gap a g i = d i - (b i : ℚ) / a i := by
  have hp : (0:ℚ) < a i := by exact_mod_cast h.apos i
  have he : (a i : ℚ) * d i = b i + (↑(g i * a (i+1)) : ℚ) := by
    exact_mod_cast (h.step i).eq
  unfold gap
  field_simp
  linarith

lemma gap_T (i : ℕ) : gap a g i = (T a g (i+1) : ℚ) / T a g i := by
  have hp : (0:ℚ) < a i := by exact_mod_cast h.apos i
  have hc : (0:ℚ) < cost g i := by exact_mod_cast h.cpos i
  unfold gap T
  rw [cost]
  push_cast
  field_simp

lemma gap_pos (i : ℕ) : 0 < gap a g i := by
  rw [h.gap_T i]
  exact div_pos (by exact_mod_cast h.tpos _) (by exact_mod_cast h.tpos _)

lemma gap_lt (i : ℕ) : gap a g i < 2 := by
  rw [h.gap_T i]
  exact (div_lt_iff₀ (by exact_mod_cast h.tpos i : (0:ℚ) < T a g i)).mpr (by exact_mod_cast h.tlt i)

lemma gap_den (i : ℕ) : (gap a g i).den = a i := by
  have ea : (0:ℤ) < a i := by exact_mod_cast h.apos i
  have er : (↑(g i * a (i+1)) : ℤ).natAbs.Coprime (a i : ℤ).natAbs := by
    simpa only [Int.natAbs_natCast] using (h.step i).reduced.symm
  have hh := Rat.den_div_eq_of_coprime ea er
  simp only [Int.cast_natCast] at hh
  exact_mod_cast hh

/-- An equality of two gaps identifies the reduced numerator even for unbounded symbols. -/
lemma gap_equal {i j : ℕ} (e : gap a g j = gap a g i) :
    a j = a i ∧ g j * a (j+1) = g i * a (i+1) := by
  have ha : a j = a i := by rw [← h.gap_den j, ← h.gap_den i, e]
  refine ⟨ha, ?_⟩
  unfold gap at e
  rw [ha] at e
  have hp : (0:ℚ) < a i := by exact_mod_cast h.apos i
  exact_mod_cast (div_left_inj' hp.ne').mp e

theorem periodic_iff (k n : ℕ) :
    (∀ i ≥ n, gap a g (i+k) = gap a g i) ↔
    (∀ i ≥ n, a (i+k) = a i ∧ g (i+k) = g i) := by
  constructor
  · intro ep i hi
    obtain ⟨ha,he⟩ := h.gap_equal (ep i hi)
    refine ⟨ha, ?_⟩
    rw [show i+k+1=i+1+k by omega, (h.gap_equal (ep (i+1) (by omega))).1] at he
    exact Nat.eq_of_mul_eq_mul_right (h.apos _) he
  · intro ep i hi
    unfold gap
    rw [(ep i hi).1,(ep i hi).2,show i+k+1=i+1+k by omega,(ep (i+1) (by omega)).1]

lemma odd_cost (i : ℕ) : Odd (cost g i) := by
  induction i with
  | zero => exact odd_one
  | succ i ih => exact ih.mul (h.step i).odd.1

lemma odd_W (i : ℕ) : Odd (W b g i) := (h.odd_cost i).mul (h.step i).ob

lemma parity (i : ℕ) : T a g i % 2 + T a g (i+1) % 2 = 1 := by
  have he := congrArg (· % 2) (h.teq i)
  rw [Nat.mul_mod, Nat.odd_iff.mp (h.step i).on', mul_one, Nat.mod_mod,
      Nat.add_mod, Nat.odd_iff.mp (h.odd_W i)] at he
  omega

lemma twoStep (i : ℕ) :
    T a g (i+2) + T a g i * (d i)^2 = (d i + d (i+1)) * T a g (i+1) := by
  nlinarith only [h.teq (i+1), h.weq i, congrArg (· * d i) (h.teq i)]


/-- Every second odd unreduced numerator changes sign modulo four. -/
lemma odd_mod_four {i : ℕ} (hi : Odd (T a g i)) :
    (T a g (i+2) + T a g i) % 4 = 0 := by
  have hm : T a g (i+1) % 2 = 0 := by have := h.parity i; have := Nat.odd_iff.mp hi; omega
  have h1 := Nat.odd_iff.mp (h.step i).on'
  have h2 := Nat.odd_iff.mp (h.step (i+1)).on'
  have ee : 4 ∣ (d i + d (i+1)) * T a g (i+1) := by
    exact Nat.mul_dvd_mul (show 2 ∣ d i + d (i+1) by omega) (Nat.dvd_of_mod_eq_zero hm)
  rw [← h.twoStep i] at ee
  have hd : (d i)^2 % 4 = 1 := by
    rw [sq,Nat.mul_mod]
    rcases (show d i % 4 = 1 ∨ d i % 4 = 3 by omega) with hx|hx <;> rw [hx]
  have he := Nat.mod_eq_zero_of_dvd ee
  rw [Nat.add_mod, Nat.mul_mod, hd, mul_one, Nat.mod_mod] at he
  rwa [Nat.add_mod]

lemma odd_index : ∃ i : ℕ, Odd (T a g i) := by
  by_cases ho : Odd (T a g 0)
  · exact ⟨0,ho⟩
  · exact ⟨0+1, by rw [Nat.odd_iff] at *; have := h.parity 0; omega⟩

lemma parity_shift (i k : ℕ) : T a g (i+k) % 2 = (T a g i + k) % 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := h.parity (i+k)
    rw [← Nat.add_assoc]
    omega

theorem even_period {k n : ℕ} (ep : ∀ i ≥ n, gap a g (i+k) = gap a g i) :
    Even k := by
  have ha := ((h.periodic_iff k n).mp ep n le_rfl).1
  have he : T a g (n+k) % 2 = T a g n % 2 := by
    unfold T
    rw [ha, Nat.mul_mod,Nat.odd_iff.mp (h.odd_cost _),Nat.mul_mod (cost g n),
      Nat.odd_iff.mp (h.odd_cost n)]
  rw [h.parity_shift] at he
  rw [Nat.even_iff]
  omega

lemma gap_ne (i : ℕ) : gap a g (i+1) ≠ gap a g i := by
  intro e
  have ha := (h.gap_equal e).1
  have he := h.parity i
  unfold T at he
  rw [ha,Nat.mul_mod,Nat.odd_iff.mp (h.odd_cost _),Nat.mul_mod (cost g (i+1)),
    Nat.odd_iff.mp (h.odd_cost _)] at he
  omega

end Trace

/-- A reciprocal-affine gap rule makes the unreduced numerators a linear recurrence. -/
def Rec (t : ℕ → ℕ) (α β : ℤ) : Prop :=
  ∀ i, (t (i+2) : ℤ) = α * t (i+1) + β * t i

private lemma drift {s : ℕ → ℚ} (hs : ∀ i, s i < 2) (h₀ : s 0 < s 1)
    (inc : ∀ i, 0 < s (i+1) - s i → s (i+1) - s i ≤ s (i+2) - s (i+1)) : False := by
  let ε := s 1 - s 0
  have hp : 0 < ε := sub_pos.mpr h₀
  have hh (n : ℕ) : ε ≤ s (n+1) - s n ∧ s 0 + n * ε ≤ s n := by
    induction n with
    | zero => simp [ε]
    | succ n ih =>
      refine ⟨ih.1.trans (inc n (hp.trans_le ih.1)), ?_⟩
      push_cast
      linarith [ih.1, ih.2]
  obtain ⟨n, hn⟩ := exists_nat_gt ((2-s 0)/ε)
  linarith [(hh n).2,hs n,(div_lt_iff₀ hp).mp hn]

private lemma range_affine {s : ℕ → ℚ} (hp : ∀ i, 0 < s i) (hs : ∀ i, s i < 2)
    (hne : s 1 ≠ s 0) {α β : ℚ} (hf : ∀ i, s (i+1) * s i = α * s i + β) :
    -2 < α ∧ α < 4 := by
  have hd (i : ℕ) :
      s (i+1) * (s (i+2) - s (i+1)) = (α - s (i+1)) * (s (i+1) - s i) := by
    linarith only [hf i, hf (i+1)]
  constructor
  · by_contra! h
    let ε := |s 1 - s 0|
    have he : 0 < ε := abs_pos.mpr (sub_ne_zero.mpr hne)
    have grow (n : ℕ) : (n+1 : ℚ)*ε ≤ |s (n+1) - s n| := by
      induction n with
      | zero => simp [ε]
      | succ n ih =>
        have hm := congrArg abs (hd n)
        rw [abs_mul,abs_mul,abs_of_pos (hp _),abs_of_nonpos (by linarith [hp (n+1)] :
          α - s (n+1) ≤ 0)] at hm
        have hx : ε ≤ |s (n+1) - s n| := by
          nlinarith only [ih,he,show (0:ℚ) ≤ n by positivity]
        have hu : 2*|s (n+1) - s n| ≤ |s (n+2) - s (n+1)| := by
          apply (mul_le_mul_iff_right₀ (hp (n+1))).mp
          rw [hm]
          nlinarith [mul_le_mul_of_nonneg_right
            (show 2*s (n+1) ≤ -(α - s (n+1)) by linarith [hs (n+1)]) (abs_nonneg (s (n+1)-s n))]
        push_cast
        linarith
    obtain ⟨n,hn⟩ := exists_nat_gt (2/ε)
    have hh : |s (n+1) - s n| < 2 := abs_lt.mpr ⟨by linarith [hs n,hp (n+1)],
      by linarith [hs (n+1),hp n]⟩
    linarith [grow n,(div_lt_iff₀ he).mp hn]
  · by_contra! h
    rcases lt_or_gt_of_ne hne with h₀|h₀
    · apply drift (s := fun i => -s i) (fun i => by linarith [hp i]) (neg_lt_neg h₀)
      intro i hi
      apply (mul_le_mul_iff_right₀ (hp (i+1))).mp
      nlinarith only [hd i, mul_le_mul_of_nonneg_right
        (show s (i+1) ≤ α - s (i+1) by linarith [hs (i+1)]) hi.le]
    · apply drift hs h₀
      intro i hi
      apply (mul_le_mul_iff_right₀ (hp (i+1))).mp
      nlinarith only [hd i, mul_le_mul_of_nonneg_right
        (show s (i+1) ≤ α - s (i+1) by linarith [hs (i+1)]) hi.le]

namespace Trace
variable (h : Trace a b d g)
include h

theorem rec_gap {α β : ℤ} : Rec (T a g) α β ↔
    (∀ i, gap a g (i+1) * gap a g i = (α : ℚ) * gap a g i + β) := by
  have H (i : ℕ) : (0:ℚ) < T a g i := by exact_mod_cast h.tpos i
  unfold Rec
  apply forall_congr'
  intro i
  rw [h.gap_T (i+1),h.gap_T i]
  have hi := H i
  have hj := H (i+1)
  field_simp
  rw [mul_comm α,mul_comm β]
  norm_cast

theorem coefficients {α β : ℤ} (hr : Rec (T a g) α β) :
    (α = 0 ∧ β = 3) ∨ (α = 2 ∧ β = -1) := by
  have hb := range_affine h.gap_pos h.gap_lt (h.gap_ne 0) (h.rec_gap.mp hr)
  have hb' : -2 < α ∧ α < 4 := by exact_mod_cast hb
  have eo : ∃ i, T a g i % 2 = 0 := by
    obtain ⟨i,hi⟩ := h.odd_index
    rw [Nat.odd_iff] at hi
    exact ⟨i+1, by have := h.parity i; omega⟩
  have ha : α % 2 = 0 := by
    obtain ⟨i,hi⟩ := eo
    have hj := h.parity i
    have hk := h.parity (i+1)
    change T a g (i+1) % 2 + T a g (i+2) % 2 = 1 at hk
    have he := congrArg (· % 2) (hr i)
    rw [Int.add_emod,Int.mul_emod,Int.mul_emod β,
      show (T a g i : ℤ) % 2 = 0 by omega,
      show (T a g (i+1) : ℤ) % 2 = 1 by omega] at he
    omega
  have hb4 : β % 4 = 3 := by
    obtain ⟨i,hi⟩ := h.odd_index
    have he4 := h.odd_mod_four hi
    rw [Nat.odd_iff] at hi
    have hj := h.parity i
    have h4 : (α * (T a g (i+1) : ℤ)) % 4 = 0 := by
      have hdm := mul_dvd_mul (show (2:ℤ) ∣ α by omega)
        (show (2:ℤ) ∣ (T a g (i+1) : ℤ) by omega)
      exact Int.emod_eq_zero_of_dvd hdm
    have he := congrArg (· % 4) (hr i)
    rw [Int.add_emod,h4,Int.mul_emod β] at he
    rcases (show (T a g i : ℤ) % 4 = 1 ∨ (T a g i : ℤ) % 4 = 3 by omega) with hh|hh <;>
      rw [hh] at he <;> omega
  have it := hr 0
  have h₀ := h.tpos 0
  have h₁ := h.tpos 1
  have h₂ := h.tpos 2
  have lt₀ := h.tlt 0
  have lt₁ := h.tlt 1
  rcases (show α = 0 ∨ α = 2 by omega) with e|e
  · left
    rw [e] at it
    refine ⟨e,?_⟩
    have : 0 < β ∧ β < 4 := by
      constructor <;> by_contra! hc <;> nlinarith
    omega
  · right
    rw [e] at it
    refine ⟨e,?_⟩
    have : -4 < β ∧ β < 0 := by
      constructor <;> by_contra! hc <;> nlinarith
    omega


lemma W_dvd {i j : ℕ} (hij : i < j) : d i ∣ W b g j := by
  induction j, hij using Nat.le_induction with
  | base => rw [← h.weq i]; exact dvd_mul_left _ _
  | succ j _ ih => rw [← h.weq j]; exact dvd_mul_of_dvd_left ih _

/-- A positive slope forces each prime of each label to divide the slope.
Once it appears, this prime cannot occur in any later label. -/
theorem no_arithmetic (k : ℕ) (hk : 0 < k)
    (ha : ∀ i, T a g (i+1) = T a g i + k) : False := by
  have block (i n : ℕ) : T a g (i+n) = T a g i + n*k := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← Nat.add_assoc,ha,ih]
      ring
  have hit (i p : ℕ) (hp : Nat.Prime p) (hd : p ∣ d i) : p ∣ k := by
    by_contra he
    let : Fact (Nat.Prime p) := ⟨hp⟩
    have kk : (k : ZMod p) ≠ 0 := by simpa only [Ne,ZMod.natCast_eq_zero_iff] using he
    let n := (-(T a g (i+1) : ZMod p) / (k : ZMod p)).val
    let j := i+1+n
    have hW := hd.trans (h.W_dvd (show i < j by unfold j; omega))
    have ht : p ∣ T a g j := by
      rw [← ZMod.natCast_eq_zero_iff]
      unfold j
      rw [block]
      push_cast
      unfold n
      rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ kk, add_neg_cancel]
    have hd' := dvd_mul_of_dvd_left ht (d j)
    rw [h.teq j, ← Nat.dvd_add_iff_right hW, ha, ← Nat.dvd_add_iff_right ht] at hd'
    exact he hd'
  have hc : (T a g 0).Coprime (T a g (0+1)) := by
    simpa only [T,cost,one_mul] using (h.step 0).reduced
  have once (i j : ℕ) (hij : i < j) (p : ℕ) (hp : Nat.Prime p)
      (hi : p ∣ d i) (hj : p ∣ d j) : False := by
    have hW := hi.trans (h.W_dvd hij)
    have hT := dvd_mul_of_dvd_right hj (T a g j)
    rw [h.teq j, ← Nat.dvd_add_iff_right hW, ← Nat.zero_add (j+1),block] at hT
    have hk' := hit i p hp hi
    have ht₀ := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hk' (j+1))).mpr hT
    have ht₁ : p ∣ T a g (0+1) := by rw [ha]; exact dvd_add ht₀ hk'
    have ho := Nat.dvd_gcd ht₀ ht₁
    rw [hc.gcd_eq_one] at ho
    exact hp.ne_one (Nat.eq_one_of_dvd_one ho)
  have hp (i : ℕ) := Nat.minFac_prime (h.dlarge i).ne'
  let f : ℕ → Fin (k+1) := fun i => ⟨(d i).minFac,
      Nat.lt_succ_of_le (Nat.le_of_dvd hk (hit i _ (hp i) (Nat.minFac_dvd _)))⟩
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have heq : (d i).minFac = (d j).minFac := congrArg Fin.val he
  rcases lt_or_gt_of_ne hij with hij|hij
  · exact once i j hij _ (hp i) (Nat.minFac_dvd _) (by rw [heq]; exact Nat.minFac_dvd _)
  · exact once j i hij _ (hp j) (Nat.minFac_dvd _) (by rw [← heq]; exact Nat.minFac_dvd _)

theorem rigidity {α β : ℤ} (hr : Rec (T a g) α β) : α = 0 ∧ β = 3 := by
  rcases h.coefficients hr with h₀|⟨rfl,rfl⟩
  · exact h₀
  have he (n : ℕ) : (T a g (n+1) : ℤ) - T a g n = (T a g (0+1) : ℤ) - T a g 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (T a g (n+2) : ℤ) - T a g (n+1) = _
      linarith [hr n]
  have hl : T a g 0 < T a g (0+1) := by
    by_contra! hx
    have he' := h.parity 0
    have descend (n : ℕ) : T a g n + n ≤ T a g 0 := by
      induction n with
      | zero => simp
      | succ n ih => have := he n; omega
    have := descend (T a g 0 + 1)
    omega
  exact False.elim (h.no_arithmetic (T a g (0+1) - T a g 0) (by omega)
    (fun i => by have := he i; omega))

lemma period_mult {k : ℕ} (ep : ∀ i, gap a g (i+k) = gap a g i) :
    ∀ i, T a g (i+k) = cost g k * T a g i := by
  have hap (i : ℕ) := (h.periodic_iff k 0).mp (fun i _ => ep i) i (Nat.zero_le i)
  have hc (i : ℕ) : cost g (i+k) = cost g k * cost g i := by
    induction i with
    | zero => simp [cost]
    | succ i ih =>
      rw [show i.succ+k = i+k+1 by omega,cost,ih,cost,(hap i).2,mul_assoc]
  intro i
  rw [T,T,hc,(hap i).1,mul_assoc]

/-- A period of length twice m has total cancellation congruent to (-1)^m modulo 4. -/
theorem period_mod_four {m : ℕ} (ep : ∀ i, gap a g (i+2*m) = gap a g i) :
    cost g (2*m) % 4 = if m % 2 = 0 then 1 else 3 := by
  obtain ⟨i,hi⟩ := h.odd_index
  have hi' := Nat.odd_iff.mp hi
  have hs (k : ℕ) : T a g (i+2*k) % 4 =
      if k % 2 = 0 then T a g i % 4 else 4 - T a g i % 4 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have he : Odd (T a g (i+2*k)) := by rw [Nat.odd_iff,h.parity_shift]; omega
      have hm := h.odd_mod_four he
      rw [show i+2*k.succ = i+2*k+2 by omega]
      split_ifs at * <;> omega
  specialize hs m
  rw [h.period_mult ep i, Nat.mul_mod] at hs
  rcases (show T a g i % 4 = 1 ∨ T a g i % 4 = 3 by omega) with e|e <;>
    rw [e] at hs <;> split_ifs at * <;> omega

/-- Exactly the reciprocal gap law with product three remains at period two. -/
theorem two_iff :
    (∀ i, gap a g (i+2) = gap a g i) ↔ (∀ i, gap a g (i+1) * gap a g i = 3) := by
  constructor
  · intro ep
    have hr : Rec (T a g) 0 ↑(cost g 2) := by
      intro i
      rw [h.period_mult ep,Int.natCast_mul,zero_mul,zero_add]
    have he := h.rec_gap.mp hr
    rw [(h.rigidity hr).2] at he
    simpa only [Int.cast_zero,Int.cast_ofNat,zero_mul,zero_add] using he
  · intro hp i
    apply mul_right_cancel₀ (h.gap_pos (i+1)).ne'
    rw [hp (i+1),mul_comm,hp]

lemma two_mult (ep : ∀ i, gap a g (i+2) = gap a g i) (i : ℕ) :
    T a g (i+2) = 3 * T a g i := by
  have hr : Rec (T a g) 0 3 := h.rec_gap.mpr (by simpa using h.two_iff.mp ep)
  have hh := hr i
  rw [zero_mul,zero_add] at hh
  exact_mod_cast hh

theorem two_cost (ep : ∀ i, gap a g (i+2) = gap a g i) (i : ℕ) :
    g i * g (i+1) = 3 := by
  have he := h.two_mult ep i
  have ha := ((h.periodic_iff 2 0).mp (fun i _ => ep i) i (by omega)).1
  unfold T at he
  rw [cost,cost,ha] at he
  apply Nat.eq_of_mul_eq_mul_right (h.tpos i)
  unfold T
  nlinarith only [he]

theorem two_even (ep : ∀ i, gap a g (i+2) = gap a g i) (i : ℕ) (he : Even (a i)) :
    a i % 4 = 2 := by
  rw [Nat.even_iff] at he
  by_contra hn
  have ha := ((h.periodic_iff 2 0).mp (fun i _ => ep i) i (by omega)).1
  have hm : 4 ∣ T a g (i+1+1) := dvd_mul_of_dvd_right
    (show 4 ∣ a (i+2) by omega) (cost g (i+2))
  have hd := Nat.odd_iff.mp (h.step (i+1)).on'
  have hd' := Nat.odd_iff.mp (h.step (i+1+1)).on'
  have ee : 8 ∣ (d (i+1) + d (i+1+1)) * T a g (i+1+1) :=
    Nat.mul_dvd_mul (show 2 ∣ d (i+1) + d (i+1+1) by omega) hm
  have hr := h.parity (i+1)
  have ht : T a g (i+1) % 2 = 1 := by omega
  rw [← h.twoStep (i+1),h.two_mult ep] at ee
  have hd8 : (d (i+1))^2 % 8 = 1 := by
    rw [sq,Nat.mul_mod]
    rcases (show d (i+1) % 8 = 1 ∨ d (i+1) % 8 = 3 ∨ d (i+1) % 8 = 5 ∨
      d (i+1) % 8 = 7 by omega) with h₁|h₁|h₁|h₁ <;> rw [h₁]
  have hh := Nat.mod_eq_zero_of_dvd ee
  rw [Nat.add_mod,Nat.mul_mod (T a g (i+1)),hd8,mul_one,Nat.mod_mod] at hh
  omega

theorem two_eq (ep : ∀ i, gap a g (i+2) = gap a g i) (i : ℕ) :
    a i * (d i ^ 2 + 3) = (d i + d (i+1)) * g i * a (i+1) := by
  have hh := h.twoStep i
  rw [h.two_mult ep] at hh
  unfold T at hh
  rw [show cost g (i+1) = cost g i * g i by rfl] at hh
  apply Nat.eq_of_mul_eq_mul_left (h.cpos i)
  nlinarith only [hh]

theorem two_dvd (ep : ∀ i, gap a g (i+2) = gap a g i) (i : ℕ) :
    a i ∣ (d (i+1))^2 + 3 := by
  have ha := ((h.periodic_iff 2 0).mp (fun i _ => ep i) i (by omega)).1
  have hh := h.two_eq ep (i+1)
  rw [show i+1+1 = i+2 by rfl,ha] at hh
  have hc := Nat.Coprime.coprime_dvd_right (dvd_mul_left _ (g i)) (h.step i).reduced
  exact hc.dvd_of_dvd_mul_left (by rw [hh]; exact dvd_mul_left _ _)

end Trace
end OddAudit
#print axioms OddAudit.upstream
#print axioms OddAudit.Trace.periodic_iff
#print axioms OddAudit.Trace.even_period
#print axioms OddAudit.Trace.period_mod_four
#print axioms OddAudit.Trace.rigidity
#print axioms OddAudit.Trace.two_iff
#print axioms OddAudit.Trace.two_cost
#print axioms OddAudit.Trace.two_even
#print axioms OddAudit.Trace.two_dvd
