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

namespace GeminiUncancelledBarrier

open Finset

variable {a b d g : ℕ → ℕ}

lemma trace_apos (h : Trace a b d g) (i : ℕ) : 0 < a i := by
  have := h.two i; omega

lemma trace_b_ge_three (h : Trace a b d g) (i : ℕ) : 3 ≤ b i := by
  have h1 := h.two i
  have h2 := h.proper i
  omega

lemma trace_dlarge (h : Trace a b d g) (i : ℕ) : 1 < d i := by
  by_contra! hl
  have he := (h.step i).eq
  have hp := h.proper i
  have hu := Nat.mul_le_mul_left (a i) hl
  omega

/-- Consecutive reduced numerators on any surviving tail have opposite parity. -/
lemma parity_alt (h : Trace a b d g) (i : ℕ) : a i % 2 ≠ a (i + 1) % 2 := by
  have s := h.step i
  have hob : b i % 2 = 1 := Nat.odd_iff.mp s.ob
  have hod : d i % 2 = 1 := Nat.odd_iff.mp s.on'
  have hog : g i % 2 = 1 := Nat.odd_iff.mp s.odd.1
  have heq := congr_arg (· % 2) s.eq
  simp only [Nat.add_mod, Nat.mul_mod, hob, hod, hog, one_mul, mul_one, Nat.mod_mod] at heq
  omega

/-- A nondecreasing numerator tail must strictly increase at every step. -/
lemma strict_of_mono (h : Trace a b d g) (hmono : ∀ i, a i ≤ a (i + 1)) (i : ℕ) :
    a i + 1 ≤ a (i + 1) := by
  have hp := parity_alt h i
  have hm := hmono i
  omega

lemma add_le_of_mono (h : Trace a b d g) (hmono : ∀ i, a i ≤ a (i + 1)) (n k : ℕ) :
    a n + k ≤ a (n + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs := strict_of_mono h hmono (n + k)
    have heq : a (n + (k + 1)) = a (n + k + 1) := by rw [Nat.add_assoc]
    omega

/-- Strict numerator increase forces zero cancellation (`g i = 1`) at every step. -/
lemma uncancelled_of_mono (h : Trace a b d g) (hmono : ∀ i, a i ≤ a (i + 1)) (i : ℕ) :
    g i = 1 := by
  have hs := strict_of_mono h hmono i
  have hgap := (h.step i).gap
  have hog : g i % 2 = 1 := Nat.odd_iff.mp (h.step i).odd.1
  have ha := h.two i
  by_contra hne
  have hg3 : 3 ≤ g i := by omega
  have hmul : 3 * a (i + 1) ≤ g i * a (i + 1) := Nat.mul_le_mul_right _ hg3
  omega

/-- Every odd-greedy choice satisfies `d i ≤ b i` with no exceptions. -/
lemma choice_le_den (h : Trace a b d g) (i : ℕ) : d i ≤ b i := by
  have ha := h.two i
  have hb := trace_b_ge_three h i
  have heq := (h.step i).eq
  have hgap := (h.step i).gap
  have h1 : a i * d i ≤ b i + 2 * a i - 1 := by omega
  have h2 : b i + 2 * a i - 1 ≤ a i * b i := by
    have hsub : 1 ≤ b i + 2 * a i := by omega
    zify [hsub]
    have haZ : (2 : ℤ) ≤ a i := by exact_mod_cast ha
    have hbZ : (3 : ℤ) ≤ b i := by exact_mod_cast hb
    nlinarith
  exact Nat.le_of_mul_le_mul_left (h1.trans h2) (by omega)

lemma den_step_uncancelled (h : Trace a b d g) (hg : ∀ i, g i = 1) (i : ℕ) :
    b (i + 1) = b i * d i := by
  have heq := (h.step i).eq'
  rw [hg i, one_mul] at heq
  exact heq.symm

lemma den_dvd_of_le (h : Trace a b d g) (hg : ∀ i, g i = 1) {i j : ℕ} (hij : i ≤ j) :
    b i ∣ b j := by
  induction j, hij using Nat.le_induction with
  | base => exact dvd_rfl
  | succ j _ ih =>
    rw [den_step_uncancelled h hg j]
    exact dvd_mul_of_dvd_left ih (d j)

/-- Exact constant-free doubly-exponential denominator upper bound on uncancelled tails. -/
lemma den_le_pow_two_pow (h : Trace a b d g) (hg : ∀ i, g i = 1) (n : ℕ) :
    b n ≤ (b 0) ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [den_step_uncancelled h hg n, pow_succ, pow_mul _ _ 2, sq]
    have hd : d n ≤ b n := choice_le_den h n
    exact Nat.mul_le_mul ih (hd.trans ih)

/-- On an uncancelled tail, `b i` and `d i` are always coprime. -/
lemma coprime_den_choice (h : Trace a b d g) (hg : ∀ i, g i = 1) (i : ℕ) :
    Nat.Coprime (b i) (d i) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  let c := Nat.gcd (b i) (d i)
  have hcb : c ∣ b i := Nat.gcd_dvd_left _ _
  have hcd : c ∣ d i := Nat.gcd_dvd_right _ _
  have heq := (h.step i).eq
  rw [hg i, one_mul] at heq
  have hc_sum : c ∣ b i + a (i + 1) := heq ▸ dvd_mul_of_dvd_right hcd (a i)
  have hca : c ∣ a (i + 1) := (Nat.dvd_add_iff_right hcb).mpr hc_sum
  have hcb1 : c ∣ b (i + 1) := by
    rw [den_step_uncancelled h hg i]
    exact dvd_mul_of_dvd_left hcb (d i)
  have hce : Nat.gcd (a (i + 1)) (b (i + 1)) = 1 := (h.step i).ce.gcd_eq_one
  exact Nat.eq_one_of_dvd_one (hce ▸ Nat.dvd_gcd hca hcb1)

/-- `n + 1` canonical prime factors extracted from `b 0, d 0, ..., d (n-1)`. -/
def qPrime (b d : ℕ → ℕ) : ℕ → ℕ
  | 0 => (b 0).minFac
  | j + 1 => (d j).minFac

lemma qPrime_prime (h : Trace a b d g) (r : ℕ) : Nat.Prime (qPrime b d r) := by
  cases r with
  | zero =>
    have := trace_b_ge_three h 0
    exact Nat.minFac_prime (by omega)
  | succ j =>
    have := trace_dlarge h j
    exact Nat.minFac_prime (by omega)

lemma qPrime_odd (h : Trace a b d g) (r : ℕ) : Odd (qPrime b d r) := by
  cases r with
  | zero =>
    exact (h.step 0).ob.of_dvd_nat (Nat.minFac_dvd (b 0))
  | succ j =>
    exact (h.step j).on'.of_dvd_nat (Nat.minFac_dvd (d j))

lemma qPrime_dvd_den (h : Trace a b d g) (hg : ∀ i, g i = 1) {r n : ℕ} (hr : r ≤ n) :
    qPrime b d r ∣ b n := by
  cases r with
  | zero =>
    exact dvd_trans (Nat.minFac_dvd (b 0)) (den_dvd_of_le h hg (Nat.zero_le n))
  | succ j =>
    have h1 : qPrime b d (j + 1) ∣ d j := Nat.minFac_dvd (d j)
    have h2 : d j ∣ b (j + 1) := by
      rw [den_step_uncancelled h hg j]
      exact dvd_mul_left _ _
    exact dvd_trans h1 (dvd_trans h2 (den_dvd_of_le h hg hr))

lemma qPrime_coprime_of_lt (h : Trace a b d g) (hg : ∀ i, g i = 1) {r s : ℕ} (hrs : r < s) :
    Nat.Coprime (qPrime b d r) (qPrime b d s) := by
  cases s with
  | zero => omega
  | succ j =>
    have hrj : r ≤ j := by omega
    have hdvd_b : qPrime b d r ∣ b j := qPrime_dvd_den h hg hrj
    have hdvd_d : qPrime b d (j + 1) ∣ d j := Nat.minFac_dvd (d j)
    exact ((coprime_den_choice h hg j).coprime_dvd_left hdvd_b).coprime_dvd_right hdvd_d

lemma qPrime_prod_dvd_den (h : Trace a b d g) (hg : ∀ i, g i = 1) (n : ℕ) :
    (∏ r ∈ range (n + 1), qPrime b d r) ∣ b n := by
  have aux : ∀ k ≤ n + 1, (∏ r ∈ range k, qPrime b d r) ∣ b n := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [prod_range_succ]
      have hd1 := ih (by omega)
      have hd2 : qPrime b d k ∣ b n := qPrime_dvd_den h hg (by omega)
      have hcop : Nat.Coprime (∏ r ∈ range k, qPrime b d r) (qPrime b d k) :=
        Nat.Coprime.prod_left fun r hr =>
          qPrime_coprime_of_lt h hg (mem_range.mp hr)
      exact hcop.mul_dvd_of_dvd_of_dvd hd1 hd2
  exact aux (n + 1) le_rfl

/-- Odd Chinese Remainder Ladder: given pairwise coprime odd moduli `q 0, ..., q (k-1) > 1`,
there exists an odd residue `z₀` with `q_r ∣ z₀ + 2 * r` for all `r < k`. -/
lemma odd_crt_residue (q : ℕ → ℕ) (k : ℕ)
    (hodd : ∀ r < k, Odd (q r))
    (hgt : ∀ r < k, 1 < q r)
    (hcop : ∀ r s, r < s → s < k → Nat.Coprime (q r) (q s)) :
    ∃ z₀, z₀ % 2 = 1 ∧ (∀ r < k, q r ∣ z₀ + 2 * r) := by
  induction k with
  | zero =>
    exact ⟨1, rfl, fun r hr => by omega⟩
  | succ k ih =>
    obtain ⟨z₀, hz_odd, hz_dvd⟩ := ih
      (fun r hr => hodd r (by omega))
      (fun r hr => hgt r (by omega))
      (fun r s hrs hsk => hcop r s hrs (by omega))
    let P := ∏ r ∈ range k, q r
    have hqk_gt : 1 < q k := hgt k (by omega)
    have hqk_odd : Odd (q k) := hodd k (by omega)
    have hcop2 : Nat.Coprime 2 (q k) := Nat.coprime_two_left.mpr hqk_odd
    have hcopP : Nat.Coprime P (q k) :=
      Nat.Coprime.prod_left fun r hr => hcop r k (mem_range.mp hr) (by omega)
    have hcop2P : Nat.Coprime (2 * P) (q k) := hcop2.mul_left hcopP
    let target := (q k - (2 * k) % q k) % q k
    let c := Nat.chineseRemainder hcop2P z₀ target
    refine ⟨c.val, ?_, ?_⟩
    · have hmod2 : c.val ≡ z₀ [MOD 2] := c.prop.1.of_dvd (dvd_mul_right 2 P)
      change c.val % 2 = 1
      rw [hmod2, hz_odd]
    · intro r hr
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
      · have hqr_dvd_P : q r ∣ P := dvd_prod_of_mem q (mem_range.mpr hlt)
        have hmod_qr : c.val ≡ z₀ [MOD q r] :=
          c.prop.1.of_dvd (dvd_mul_of_dvd_right hqr_dvd_P 2)
        have hmod_add : (c.val + 2 * r) % q r = (z₀ + 2 * r) % q r := hmod_qr.add_right (2 * r)
        apply Nat.dvd_of_mod_eq_zero
        rw [hmod_add, Nat.mod_eq_zero_of_dvd (hz_dvd r hlt)]
      · rw [heq]
        have hmod_qk : c.val ≡ target [MOD q k] := c.prop.2
        have hmod_add : (c.val + 2 * k) % q k = (target + 2 * k) % q k := hmod_qk.add_right (2 * k)
        apply Nat.dvd_of_mod_eq_zero
        rw [hmod_add]
        dsimp [target]
        have hrem_lt : (2 * k) % q k < q k := Nat.mod_lt _ (by omega)
        by_cases hzero : (2 * k) % q k = 0
        · rw [hzero, Nat.sub_zero, Nat.mod_self, zero_add]
          exact hzero
        · have hlt2 : q k - (2 * k) % q k < q k := by omega
          rw [Nat.mod_eq_of_lt hlt2]
          have hsplit : q k - (2 * k) % q k + 2 * k = q k * (1 + (2 * k) / q k) := by
            have hdiv : q k * ((2 * k) / q k) + (2 * k) % q k = 2 * k := Nat.div_add_mod (2 * k) (q k)
            have hmul : q k * (1 + (2 * k) / q k) = q k + q k * ((2 * k) / q k) := by ring
            omega
          rw [hsplit, Nat.mul_mod_right]

/-- Shift the CRT residue into `(A₀, A₀ + 2 * P]`. -/
lemma odd_crt_ladder (q : ℕ → ℕ) (k A₀ : ℕ)
    (hodd : ∀ r < k, Odd (q r))
    (hgt : ∀ r < k, 1 < q r)
    (hcop : ∀ r s, r < s → s < k → Nat.Coprime (q r) (q s)) :
    let P := ∏ r ∈ range k, q r
    ∃ z, z % 2 = 1 ∧ A₀ < z ∧ z ≤ A₀ + 2 * P ∧ (∀ r < k, q r ∣ z + 2 * r) := by
  intro P
  have hPpos : 0 < P := prod_pos fun r hr => by have := hgt r (mem_range.mp hr); omega
  have h2P : 0 < 2 * P := by omega
  obtain ⟨z₀, hz_odd, hz_dvd⟩ := odd_crt_residue q k hodd hgt hcop
  let rem := z₀ % (2 * P)
  have hrem_lt : rem < 2 * P := Nat.mod_lt _ h2P
  let qdiv := A₀ / (2 * P)
  let cand := qdiv * (2 * P) + rem
  let z := if A₀ < cand then cand else (qdiv + 1) * (2 * P) + rem
  have hz_form : ∃ m, z = m * (2 * P) + rem := by
    dsimp [z, cand]
    split_ifs
    · exact ⟨qdiv, rfl⟩
    · exact ⟨qdiv + 1, rfl⟩
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · obtain ⟨m, hm⟩ := hz_form
    have hrem_odd : rem % 2 = 1 := by
      dsimp [rem]
      rw [Nat.mod_mod_of_dvd z₀ (dvd_mul_right 2 P), hz_odd]
    rw [hm, show m * (2 * P) + rem = rem + 2 * (m * P) by ring,
      Nat.add_mul_mod_self_left, hrem_odd]
  · have hA : qdiv * (2 * P) + A₀ % (2 * P) = A₀ := by
      have hdiv := Nat.div_add_mod A₀ (2 * P)
      dsimp [qdiv]
      linarith
    have hAm : A₀ % (2 * P) < 2 * P := Nat.mod_lt _ h2P
    have hq1 : (qdiv + 1) * (2 * P) = qdiv * (2 * P) + 2 * P := by ring
    dsimp [z, cand]
    split_ifs with hlt
    · exact hlt
    · omega
  · have hA : qdiv * (2 * P) + A₀ % (2 * P) = A₀ := by
      have hdiv := Nat.div_add_mod A₀ (2 * P)
      dsimp [qdiv]
      linarith
    have hq1 : (qdiv + 1) * (2 * P) = qdiv * (2 * P) + 2 * P := by ring
    dsimp [z, cand]
    split_ifs with hlt <;> omega
  · intro r hr
    obtain ⟨m, hm⟩ := hz_form
    have hqr_P : q r ∣ P := dvd_prod_of_mem q (mem_range.mpr hr)
    have hqr_2P : q r ∣ 2 * P := dvd_mul_of_dvd_right hqr_P 2
    obtain ⟨u, hu⟩ := hqr_2P
    have hrem_mod : rem % q r = z₀ % q r := Nat.mod_mod_of_dvd z₀ ⟨u, hu⟩
    apply Nat.dvd_of_mod_eq_zero
    have hrew : z + 2 * r = q r * (m * u) + (rem + 2 * r) := by
      rw [hm, hu]; ring
    rw [hrew, Nat.mul_add_mod]
    have hmod_add : (rem + 2 * r) % q r = (z₀ + 2 * r) % q r := by
      rw [Nat.add_mod, hrem_mod, ← Nat.add_mod]
    rw [hmod_add, Nat.mod_eq_zero_of_dvd (hz_dvd r hr)]


/-- Local propagation of denominator divisibility across a finite uncancelled window `[n, n + T]`,
making NO assumption on `g` outside `[n, n + T)` and NO monotonicity assumption on `a`. -/
lemma den_dvd_on_window (h : Trace a b d g) {n T : ℕ}
    (hg : ∀ j < T, g (n + j) = 1) {j : ℕ} (hj : j ≤ T) :
    b n ∣ b (n + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hjlt : j < T := Nat.lt_of_succ_le hj
    have hdvd : b n ∣ b (n + j) := ih (le_of_lt hjlt)
    have heq := (h.step (n + j)).eq'
    rw [hg j hjlt, one_mul] at heq
    have hstep : b (n + (j + 1)) = b (n + j) * d (n + j) := by
      simpa [Nat.add_assoc] using heq.symm
    rw [hstep]
    exact dvd_mul_of_dvd_left hdvd _

/-- **Finite Uncancelled-Window CRT Barrier (No Monotonicity, Arbitrary Drops & Later Cancellations Allowed)**:
On ANY finite uncancelled window `[n, n + T]` (`∀ j < T, g (n + j) = 1`), if `q 0, ..., q k` are
`k + 1` pairwise coprime odd divisors `> 1` of `b n` and every single-step upward rise on `[n, n + T)`
is at most `k + 1`, then `a` can NEVER reach `a n + 2 * (∏ r ∈ range (k + 1), q r) + 2 * k + 2`
anywhere on `[n, n + T]`! -/
theorem finite_uncancelled_crt_barrier (h : Trace a b d g)
    {n T k : ℕ} (hg : ∀ j < T, g (n + j) = 1)
    (q : ℕ → ℕ)
    (hodd : ∀ r < k + 1, Odd (q r))
    (hgt : ∀ r < k + 1, 1 < q r)
    (hcop : ∀ r s, r < s → s < k + 1 → Nat.Coprime (q r) (q s))
    (hdvd_bn : ∀ r < k + 1, q r ∣ b n)
    (hrise : ∀ j < T, a (n + j + 1) - a (n + j) ≤ k + 1) :
    let P := ∏ r ∈ range (k + 1), q r
    ∀ j ≤ T, a (n + j) < a n + 2 * P + 2 * k + 2 := by
  intro P j hjT
  obtain ⟨z, hz_odd, hAz, hz_hi, hz_dvd⟩ :=
    odd_crt_ladder q (k + 1) (a n) hodd hgt hcop
  change z ≤ a n + 2 * P at hz_hi
  have hforbid : ∀ u ≤ T, a (n + u) % 2 = 1 → z ≤ a (n + u) → z + 2 * k + 2 ≤ a (n + u) := by
    intro u huT hu_odd hzu
    by_contra! hlt
    let r := (a (n + u) - z) / 2
    have hr_lt : r < k + 1 := by omega
    have hau_eq : a (n + u) = z + 2 * r := by omega
    have hq_a : q r ∣ a (n + u) := hau_eq ▸ hz_dvd r hr_lt
    have hq_b : q r ∣ b (n + u) :=
      dvd_trans (hdvd_bn r hr_lt) (den_dvd_on_window h hg huT)
    have hq_one : q r ∣ 1 :=
      (h.step (n + u)).ab.gcd_eq_one ▸ Nat.dvd_gcd hq_a hq_b
    have hgt1 := hgt r hr_lt
    have hle1 := Nat.le_of_dvd Nat.one_pos hq_one
    omega
  by_contra! hreach
  have hreach_z : z + 2 * k + 2 ≤ a (n + j) := by omega
  have hj_pos : 0 < j := by
    by_contra hj0
    have : j = 0 := by omega
    subst this
    simp at hreach_z
    omega
  let S := (range j).filter (fun s => a (n + s) < z)
  have h0_mem : 0 ∈ S := by
    simp [S, hj_pos, hAz]
  have hS_ne : S.Nonempty := ⟨0, h0_mem⟩
  let s := S.max' hS_ne
  have hs_mem : s ∈ S := Finset.max'_mem S hS_ne
  have hs_lt_j : s < j := (Finset.mem_filter.mp hs_mem).1 |> Finset.mem_range.mp
  have has_lt_z : a (n + s) < z := (Finset.mem_filter.mp hs_mem).2
  have hafter_ge_z : ∀ u, s < u → u ≤ j → z ≤ a (n + u) := by
    intro u hsu huj
    rcases Nat.eq_or_lt_of_le huj with rfl | hult
    · omega
    · by_contra! hlt
      have hu_mem : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hult, hlt⟩
      have hle_s : u ≤ s := Finset.le_max' S u hu_mem
      omega
  have hs1_le_j : s + 1 ≤ j := hs_lt_j
  have hs1_ge_z : z ≤ a (n + (s + 1)) := hafter_ge_z (s + 1) (by omega) hs1_le_j
  have hrise_s : a (n + s + 1) - a (n + s) ≤ k + 1 := hrise s (lt_of_lt_of_le hs_lt_j hjT)
  have heq_s1 : a (n + (s + 1)) = a (n + s + 1) := by rw [Nat.add_assoc]
  by_cases hodd1 : a (n + (s + 1)) % 2 = 1
  · have hbig1 := hforbid (s + 1) (le_trans hs1_le_j hjT) hodd1 hs1_ge_z
    omega
  · rcases Nat.eq_or_lt_of_le hs1_le_j with heq_j | hs1_lt_j
    · have : a (n + (s + 1)) = a (n + j) := by rw [heq_j]
      omega
    · have hs2_le_j : s + 2 ≤ j := hs1_lt_j
      have hs2_ge_z : z ≤ a (n + (s + 2)) := hafter_ge_z (s + 2) (by omega) hs2_le_j
      have hp0 : a (n + s) % 2 ≠ a (n + s + 1) % 2 := parity_alt h (n + s)
      have hp1 : a (n + s + 1) % 2 ≠ a (n + s + 2) % 2 := parity_alt h (n + s + 1)
      have heq_s2 : a (n + (s + 2)) = a (n + s + 2) := by rw [Nat.add_assoc]
      have hodd2 : a (n + (s + 2)) % 2 = 1 := by omega
      have hbig2 := hforbid (s + 2) (le_trans hs2_le_j hjT) hodd2 hs2_ge_z
      have hrise_s1 : a (n + (s + 1) + 1) - a (n + (s + 1)) ≤ k + 1 :=
        hrise (s + 1) (lt_of_lt_of_le hs1_lt_j hjT)
      have heq_s2b : a (n + (s + 1) + 1) = a (n + s + 2) := by
        have : n + (s + 1) + 1 = n + s + 2 := by omega
        rw [this]
      omega

/-- **Non-Monotone Uncancelled One-Step Jump Theorem**:
On ANY eventually uncancelled trace (`∀ i, g i = 1`, allowing arbitrary drops `a (i + 1) < a i`!),
if `a` is unbounded, then for every `n` there exists an index `k ≥ n` with
`a k < 4 * (b 0) ^ (2 ^ n)` and single-step upward jump `n + 2 ≤ a (k + 1) - a k`. -/
theorem uncancelled_unbounded_one_step_jump (h : Trace a b d g)
    (hg : ∀ i, g i = 1) (hunb : ∀ H, ∃ N, H ≤ a N) (n : ℕ) :
    ∃ k ≥ n, a k < 4 * (b 0) ^ (2 ^ n) ∧ n + 2 ≤ a (k + 1) - a k := by
  let P := ∏ r ∈ range (n + 1), qPrime b d r
  have hP_le : P ≤ b n :=
    Nat.le_of_dvd (by have := trace_b_ge_three h n; omega) (qPrime_prod_dvd_den h hg n)
  have hbn_le : b n ≤ (b 0) ^ (2 ^ n) := den_le_pow_two_pow h hg n
  have han_lt : a n < b n := h.proper n
  let target := a n + 2 * P + 2 * n + 2
  have hbig_after : ∃ T, target ≤ a (n + T) := by
    let Bmax := Finset.sup (range (n + 1)) a
    obtain ⟨N, hN⟩ := hunb (max target (Bmax + 1))
    have hN_ge_n : n ≤ N := by
      by_contra! hlt
      have hle : a N ≤ Bmax := Finset.le_sup (f := a) (Finset.mem_range.mpr (Nat.lt_succ_of_lt hlt))
      have : Bmax + 1 ≤ a N := le_trans (le_max_right _ _) hN
      omega
    exact ⟨N - n, by rw [Nat.add_sub_of_le hN_ge_n]; exact le_trans (le_max_left _ _) hN⟩
  obtain ⟨T, hT⟩ := hbig_after
  by_contra! hsmall
  let hex : ∃ t, target ≤ a (n + t) := ⟨T, hT⟩
  classical
  let T₀ := Nat.find hex
  have hT₀ : target ≤ a (n + T₀) := Nat.find_spec hex
  have hlt_before : ∀ j < T₀, a (n + j) < 4 * (b 0) ^ (2 ^ n) := by
    intro j hj
    have hnot : a (n + j) < target := lt_of_not_ge (Nat.find_min hex hj)
    have hb3 : 3 ≤ b 0 := trace_b_ge_three h 0
    have hn_lt : 2 * n + 2 ≤ (b 0) ^ (2 ^ n) := by
      have h2n : n + 1 ≤ 2 ^ n := Nat.succ_le_of_lt n.lt_two_pow_self
      have h3 : 2 ^ n + 1 ≤ 3 ^ (2 ^ n) := by
        have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        generalize 2 ^ n = u0 at hpos ⊢
        induction u0 with
        | zero => omega
        | succ u ih =>
          by_cases hu : u = 0
          · subst hu; norm_num
          · have ih' := ih (by omega)
            calc (u + 1) + 1 ≤ 3 * (u + 1) := by omega
              _ ≤ 3 * 3 ^ u := Nat.mul_le_mul_left 3 ih'
              _ = 3 ^ (u + 1) := by rw [pow_succ']
      have hpow : 3 ^ (2 ^ n) ≤ (b 0) ^ (2 ^ n) := Nat.pow_le_pow_left hb3 _
      -- check `n = 0`: `2*0 + 2 = 2 ≤ 3^1 = 3`; `n ≥ 1`: `2*n + 2 ≤ 2*(2^n)` <= `3^(2^n)`!
      by_cases hn0 : n = 0
      · subst hn0; norm_num at hpow ⊢; omega
      · have h3_strong : 2 * (2 ^ n) ≤ 3 ^ (2 ^ n) := by
          have h2ge2 : 2 ≤ 2 ^ n := by
            have : 1 ≤ n := by omega
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) this
          generalize 2 ^ n = v at h2ge2 ⊢
          induction v with
          | zero => omega
          | succ u ih =>
            by_cases hu2 : u < 2
            · have : u = 1 := by omega
              subst this; norm_num
            · have ih' := ih (by omega)
              calc 2 * (u + 1) ≤ 3 * (2 * u) := by omega
                _ ≤ 3 * 3 ^ u := Nat.mul_le_mul_left 3 ih'
                _ = 3 ^ (u + 1) := by rw [pow_succ']
        omega
    dsimp [target] at hnot
    omega
  have hrise₀ : ∀ j < T₀, a (n + j + 1) - a (n + j) ≤ n + 1 := by
    intro j hj
    have hsmall_j := hsmall (n + j) (Nat.le_add_right n j) (hlt_before j hj)
    omega
  have hbar₀ := finite_uncancelled_crt_barrier h
    (n := n) (T := T₀) (k := n)
    (fun j _ => hg (n + j))
    (qPrime b d)
    (fun r _ => qPrime_odd h r)
    (fun r _ => (qPrime_prime h r).one_lt)
    (fun r s hrs _ => qPrime_coprime_of_lt h hg hrs)
    (fun r hr => qPrime_dvd_den h hg (Nat.le_of_lt_succ hr))
    hrise₀
    T₀ le_rfl
  dsimp [target] at hT₀
  change a (n + T₀) < a n + 2 * P + 2 * n + 2 at hbar₀
  omega

lemma double_log_bound {B u n : ℕ} (_hB : 3 ≤ B) (hu : u < 4 * B ^ (2 ^ n)) :
    Nat.log 2 (Nat.log 2 u) < n + (Nat.log 2 B + 3) := by
  let L := Nat.log 2 B + 3
  have hBlt : B < 2 ^ (Nat.log 2 B + 1) := Nat.lt_pow_succ_log_self (by decide) B
  have hpow1 : B ^ (2 ^ n) ≤ (2 ^ (Nat.log 2 B + 1)) ^ (2 ^ n) :=
    Nat.pow_le_pow_left (le_of_lt hBlt) _
  have hu_lt1 : u < 2 ^ (2 + (Nat.log 2 B + 1) * 2 ^ n) := by
    calc u < 4 * B ^ (2 ^ n) := hu
      _ ≤ 2 ^ 2 * (2 ^ (Nat.log 2 B + 1)) ^ (2 ^ n) := Nat.mul_le_mul_left 4 hpow1
      _ = 2 ^ (2 + (Nat.log 2 B + 1) * 2 ^ n) := by rw [← pow_mul, ← pow_add]
  have hexp_le : 2 + (Nat.log 2 B + 1) * 2 ^ n < 2 ^ (n + L) := by
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have h2 : 2 + (Nat.log 2 B + 1) * 2 ^ n ≤ L * 2 ^ n := by
      dsimp [L]; nlinarith
    have hL : L < 2 ^ L := L.lt_two_pow_self
    have h3 : L * 2 ^ n < 2 ^ L * 2 ^ n :=
      (Nat.mul_lt_mul_right (by positivity)).mpr hL
    rw [Nat.add_comm n L, pow_add]
    exact lt_of_le_of_lt h2 h3
  have hu_lt2 : u < 2 ^ (2 ^ (n + L)) :=
    lt_trans hu_lt1 (Nat.pow_lt_pow_right (by decide) hexp_le)
  by_cases hu0 : u = 0
  · subst hu0; simp
  · have hlog1 : Nat.log 2 u < 2 ^ (n + L) :=
      (Nat.log_lt_iff_lt_pow (by decide) hu0).mpr hu_lt2
    by_cases hlog0 : Nat.log 2 u = 0
    · rw [hlog0]; simp
    · exact (Nat.log_lt_iff_lt_pow (by decide) hlog0).mpr hlog1


/-- **Main Non-Monotone Theorem (`bounded_of_uncancelled_subloglog`)**:
Even WITHOUT any monotonicity hypothesis (allowing arbitrary drops `A(i+1) < A(i)`!),
if from some index `s ≥ 6` onward no prime cancels out of the denominator (`Nat.Coprime (B x s i) ...`,
i.e., `B x s (i + 1) = B x s i * pick {n | Odd n} (rem {n | Odd n} x (s + i))`) and single-step upward
rises satisfy `q * (A(i+1) - A(i)) ≤ p * log₂ log₂ A(i) + C` for any `p < q`,
then the reduced odd-greedy numerators are BOUNDED (`∃ M, ∀ i, A x s i ≤ M`)! -/
theorem bounded_of_trace_uncancelled_subloglog
    (h : Trace a b d g) (hg : ∀ i, g i = 1)
    {p q C : ℕ} (hpq : p < q)
    (hjump : ∀ i, q * (a (i + 1) - a i) ≤ p * Nat.log 2 (Nat.log 2 (a i)) + C) :
    ∃ M, ∀ i, a i ≤ M := by
  by_contra! hunb
  have hunb' : ∀ H, ∃ N, H ≤ a N := by
    intro H
    obtain ⟨N, hN⟩ := hunb H
    exact ⟨N, le_of_lt hN⟩
  let L := Nat.log 2 (b 0) + 3
  let n := p * L + C + 1
  obtain ⟨k, _, hak_lt, hk_jump⟩ := uncancelled_unbounded_one_step_jump h hg hunb' n
  have hlog := double_log_bound (trace_b_ge_three h 0) hak_lt
  have h1 : q * (n + 2) ≤ q * (a (k + 1) - a k) := Nat.mul_le_mul_left q hk_jump
  have h2 := hjump k
  have h3 : p * Nat.log 2 (Nat.log 2 (a k)) + C ≤ p * (n + L) + C :=
    Nat.add_le_add_right (Nat.mul_le_mul_left p (le_of_lt hlog)) C
  have h4 : q * (n + 2) ≤ p * (n + L) + C := (h1.trans h2).trans h3
  have hp1 : p + 1 ≤ q := hpq
  have hn_def : p * L + C + 1 = n := rfl
  have h5 : (p + 1) * (n + 2) ≤ q * (n + 2) := Nat.mul_le_mul_right _ hp1
  have h6 : p * (n + L) + C + 1 ≤ (p + 1) * (n + 2) := by
    calc p * (n + L) + C + 1 = p * n + (p * L + C + 1) := by ring
      _ = p * n + n := by rw [hn_def]
      _ ≤ p * n + 2 * p + n + 2 := by omega
      _ = (p + 1) * (n + 2) := by ring
  omega

/-- Fundamental determinant identity of an odd-greedy step:
`g_i * (a_i * b_{i+1} - b_i * a_{i+1}) = b_i^2`, written subtraction-free as
`g_i * (a_i * b_{i+1}) = b_i^2 + g_i * (b_i * a_{i+1})`. -/
lemma step_det_identity (h : Trace a b d g) (i : ℕ) :
    g i * (a i * b (i + 1)) = (b i) ^ 2 + g i * (b i * a (i + 1)) := by
  have heq := (h.step i).eq
  have heq' := (h.step i).eq'
  calc g i * (a i * b (i + 1)) = a i * (g i * b (i + 1)) := by ring
    _ = a i * (b i * d i) := by rw [heq']
    _ = b i * (a i * d i) := by ring
    _ = b i * (b i + g i * a (i + 1)) := by rw [heq]
    _ = (b i) ^ 2 + g i * (b i * a (i + 1)) := by ring

/-- Zero cancellation (`g i = 1`) is characterized purely by the reduced remainders `(a, b)` via
`a_i * b_{i+1} = b_i^2 + b_i * a_{i+1}`. -/
lemma uncancelled_iff_det (h : Trace a b d g) (i : ℕ) :
    g i = 1 ↔ a i * b (i + 1) = (b i) ^ 2 + b i * a (i + 1) := by
  have hid := step_det_identity h i
  have hb : 3 ≤ b i := trace_b_ge_three h i
  constructor
  · intro hg1
    rw [hg1, one_mul, one_mul] at hid
    exact hid
  · intro hdet
    have hpos : 0 < (b i) ^ 2 := by positivity
    have hsub : g i * (b i) ^ 2 = (b i) ^ 2 := by
      have h1 : g i * (a i * b (i + 1)) = g i * ((b i) ^ 2 + b i * a (i + 1)) := by rw [hdet]
      linarith
    nlinarith

/-- **Upstream Non-Monotone Sub-LogLog Boundedness Theorem**:
Stated directly on the upstream reduced numerators `A x s` and denominators `B x s` of
`Erdos282.erdos_282` (with NO existential choice/cancellation witnesses and NO monotonicity assumption!). -/
theorem upstream_bounded_of_uncancelled_subloglog
    {x : ℚ} (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den)
    {s p q C : ℕ} (hs : 6 ≤ s) (hpq : p < q)
    (hnoterm : ¬ (greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0))
    (hunc : ∀ i, A x s i * B x s (i + 1) = (B x s i) ^ 2 + B x s i * A x s (i + 1))
    (hjump : ∀ i, q * (A x s (i + 1) - A x s i) ≤ p * Nat.log 2 (Nat.log 2 (A x s i)) + C) :
    ∃ M, ∀ i, A x s i ≤ M := by
  obtain ⟨d, g, h⟩ := upstream hx ho hnoterm hs
  have hg : ∀ i, g i = 1 := fun i => (uncancelled_iff_det h i).mpr (hunc i)
  exact bounded_of_trace_uncancelled_subloglog h hg hpq hjump

/-- Every nontrivial cancellation `g i > 1` strictly contracts the numerator by `3 * a_{i+1} < 2 * a_i`. -/
lemma contraction_of_cancel (h : Trace a b d g) {i : ℕ} (hgi : 1 < g i) :
    3 * a (i + 1) < 2 * a i := by
  have hog : g i % 2 = 1 := Nat.odd_iff.mp (h.step i).odd.1
  have hg3 : 3 ≤ g i := by omega
  have hgap := (h.step i).gap
  have hmul : 3 * a (i + 1) ≤ g i * a (i + 1) := Nat.mul_le_mul_right _ hg3
  omega

/-- **Complementary Bounded-Run Theorem (`bounded_of_bounded_uncancelled_runs`)**:
At the opposite extreme from `hg : ∀ i, g i = 1`, if uncancelled runs have bounded length `< R`
(`∀ n, ∃ j < R, 1 < g (n + j)`) and single-step rises are at most `K` (`∀ i, a (i + 1) ≤ a i + K`),
then EVERY numerator `a i` is explicitly bounded by `max (a 0) (2 * K * R) + K * R`! -/
theorem bounded_of_bounded_uncancelled_runs (h : Trace a b d g)
    {R K : ℕ} (hR : ∀ n, ∃ j < R, 1 < g (n + j))
    (hrise : ∀ i, a (i + 1) ≤ a i + K) :
    ∀ i, a i ≤ max (a 0) (2 * K * R) + K * R := by
  let Base := max (a 0) (2 * K * R)
  have hstep_le : ∀ n m, a (n + m) ≤ a n + K * m := by
    intro n m
    induction m with
    | zero => simp
    | succ m ih =>
      have hr := hrise (n + m)
      have heq : a (n + (m + 1)) = a (n + m + 1) := by rw [Nat.add_assoc]
      have hmul : K * (m + 1) = K * m + K := by ring
      omega
  -- Strong induction: every index `i` sits inside a short uncancelled excursion starting at `≤ Base`
  suffices hstrong : ∀ i, (∃ u ≤ i, i ≤ u + R ∧ a u ≤ Base) by
    intro i
    obtain ⟨u, hui, hi_le, hau⟩ := hstrong i
    have hdiff : i - u ≤ R := by omega
    have h1 := hstep_le u (i - u)
    rw [Nat.add_sub_of_le hui] at h1
    have h2 : K * (i - u) ≤ K * R := Nat.mul_le_mul_left K hdiff
    omega
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi0 : i = 0
    · subst hi0
      exact ⟨0, le_rfl, by omega, le_max_left _ _⟩
    · -- Look back from existing anchor at `i - 1`
      obtain ⟨u, hu_le, hi1_le, hau⟩ := ih (i - 1) (by omega)
      by_cases hfit : i ≤ u + R
      · exact ⟨u, by omega, hfit, hau⟩
      · -- Then `i = u + R + 1` (since `i - 1 ≤ u + R` and `¬ i ≤ u + R`), so `u + R < i`!
        obtain ⟨j, hjR, hgj⟩ := hR u
        have hcontr := contraction_of_cancel h hgj
        -- At `u + j + 1 ≤ u + R < i`, `a (u + j + 1) ≤ Base`!
        have huj_le : a (u + j) ≤ a u + K * j := hstep_le u j
        have hKj : K * j ≤ K * R := Nat.mul_le_mul_left K (le_of_lt hjR)
        have hBase_ge : 2 * K * R ≤ Base := le_max_right _ _
        have h2KR : 2 * K * R = 2 * (K * R) := by ring
        have hreset : a (u + j + 1) ≤ Base := by omega
        have huj1_lt_i : u + j + 1 < i := by omega
        -- Apply induction hypothesis? Even simpler: if `i ≤ (u + j + 1) + R`, `(u + j + 1)` ITSELF is the new anchor!
        exact ⟨u + j + 1, le_of_lt huj1_lt_i, by omega, hreset⟩


#check @finite_uncancelled_crt_barrier
#check @upstream_bounded_of_uncancelled_subloglog
#check @bounded_of_bounded_uncancelled_runs
#check @bounded_of_trace_uncancelled_subloglog
#print axioms finite_uncancelled_crt_barrier
#print axioms bounded_of_trace_uncancelled_subloglog
#print axioms upstream_bounded_of_uncancelled_subloglog
#print axioms bounded_of_bounded_uncancelled_runs

end GeminiUncancelledBarrier
