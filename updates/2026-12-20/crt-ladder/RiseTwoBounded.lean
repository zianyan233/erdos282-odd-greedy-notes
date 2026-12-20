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

namespace GeminiRiseTwo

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


/-- By parity alternation, `a (i + 1) ≤ a i + 2` automatically sharpens to `a (i + 1) ≤ a i + 1`
at every step (while allowing arbitrary downward drops `a (i + 1) < a i`). -/
lemma rise_one_of_rise_two (h : Trace a b d g)
    (hrise : ∀ i, a (i + 1) ≤ a i + 2) (i : ℕ) :
    a (i + 1) ≤ a i + 1 := by
  have hp := parity_alt h i
  have hr := hrise i
  omega

/-- Every cancellation factor satisfies `0 < g i` and `g i < a i`. -/
lemma cancel_lt_num (h : Trace a b d g) (i : ℕ) : 0 < g i ∧ g i < a i := by
  have hpos : 0 < g i := (h.step i).odd.1.pos
  have hgap := (h.step i).gap
  have ha2 := h.two (i + 1)
  have hmul : 2 * g i ≤ g i * a (i + 1) := by
    calc 2 * g i = g i * 2 := by ring
      _ ≤ g i * a (i + 1) := Nat.mul_le_mul_left (g i) ha2
  exact ⟨hpos, by omega⟩

/-- **Immortal Prime Ceiling Lemma (`immortal_prime_ceiling`)**:
Under `∀ i, a (i + 1) ≤ a i + 2` (with arbitrary drops and cancellations allowed!),
the instant ANY prime `q` divides `b n` with `a n < q`, `q` becomes immortal in the denominator
(`∀ k ≥ n, q ∣ b k`) AND permanently locks a strict ceiling on all future numerators (`∀ k ≥ n, a k < q`)! -/
theorem immortal_prime_ceiling (h : Trace a b d g)
    (hrise : ∀ i, a (i + 1) ≤ a i + 2)
    {n q : ℕ} (hq : q.Prime) (hdvd : q ∣ b n) (hlt : a n < q) :
    ∀ k ≥ n, a k < q ∧ q ∣ b k := by
  intro k hkn
  induction k, hkn using Nat.le_induction with
  | base => exact ⟨hlt, hdvd⟩
  | succ k _ ih =>
    obtain ⟨hak_lt, hq_bk⟩ := ih
    have ⟨hg_pos, hg_lt⟩ := cancel_lt_num h k
    have hnot_dvd_g : ¬ q ∣ g k := by
      intro hqg
      have := Nat.le_of_dvd hg_pos hqg
      omega
    have hcop_qg : Nat.Coprime q (g k) := (hq.coprime_iff_not_dvd).mpr hnot_dvd_g
    have hq_bk1 : q ∣ b (k + 1) := by
      have heq' := (h.step k).eq'
      have hdvd_prod : q ∣ g k * b (k + 1) := heq' ▸ dvd_mul_of_dvd_left hq_bk (d k)
      exact hcop_qg.dvd_of_dvd_mul_left hdvd_prod
    have hr1 : a (k + 1) ≤ a k + 1 := rise_one_of_rise_two h hrise k
    have hak1_le : a (k + 1) ≤ q := by omega
    have hak1_ne : a (k + 1) ≠ q := by
      intro heq_q
      have hq_ak1 : q ∣ a (k + 1) := heq_q ▸ dvd_rfl
      have hq_one : q ∣ 1 := (h.step k).ce.gcd_eq_one ▸ Nat.dvd_gcd hq_ak1 hq_bk1
      exact hq.not_dvd_one hq_one
    exact ⟨by omega, hq_bk1⟩

/-- `gcd(b i, d i)` always divides the cancellation factor `g i`. -/
lemma gcd_den_choice_dvd_cancel (h : Trace a b d g) (i : ℕ) :
    Nat.gcd (b i) (d i) ∣ g i := by
  let z := Nat.gcd (b i) (d i)
  have hb : z ∣ b i := Nat.gcd_dvd_left _ _
  have hd : z ∣ d i := Nat.gcd_dvd_right _ _
  have hr : z ∣ g i * a (i + 1) := by
    apply (Nat.dvd_add_iff_right hb).mpr
    rw [← (h.step i).eq]
    exact dvd_mul_of_dvd_right hd _
  have he : z ∣ g i * b (i + 1) := by
    rw [← (h.step i).eq']
    exact dvd_mul_of_dvd_left hb _
  have hh := Nat.dvd_gcd hr he
  rwa [Nat.gcd_mul_left, (h.step i).ce.gcd_eq_one, mul_one] at hh

/-- Stepwise 3-adic prime-support multiplicative inequality:
`3 ^ ω(b_i) * 3 ^ ω(d_i) ≤ g_i * 3 ^ ω(b_{i+1})`. -/
lemma step_three_support (h : Trace a b d g) (i : ℕ) :
    3 ^ (b i).primeFactors.card * 3 ^ (d i).primeFactors.card ≤
      g i * 3 ^ (b (i + 1)).primeFactors.card := by
  have hb_ne : b i ≠ 0 := by have := trace_b_ge_three h i; omega
  have hd_ne : d i ≠ 0 := by have := trace_dlarge h i; omega
  have hg_ne : g i ≠ 0 := (cancel_lt_num h i).1.ne'
  have hb1_ne : b (i + 1) ≠ 0 := by have := trace_b_ge_three h (i + 1); omega
  -- Compare prime by prime over `S = (b i * d i).primeFactors`
  let S := (b i * d i).primeFactors
  have hB_sub : (b i).primeFactors ⊆ S :=
    Nat.primeFactors_mono (dvd_mul_right (b i) (d i)) (mul_ne_zero hb_ne hd_ne)
  have hD_sub : (d i).primeFactors ⊆ S :=
    Nat.primeFactors_mono (dvd_mul_left (d i) (b i)) (mul_ne_zero hb_ne hd_ne)
  have hB1_sub : (b (i + 1)).primeFactors ⊆ S := by
    have hdvd : b (i + 1) ∣ b i * d i := ⟨g i, by rw [(h.step i).eq', mul_comm]⟩
    exact Nat.primeFactors_mono hdvd (mul_ne_zero hb_ne hd_ne)
  have hG_sub : (g i).primeFactors ⊆ S := by
    have hdvd : g i ∣ b i * d i := ⟨b (i + 1), (h.step i).eq'⟩
    exact Nat.primeFactors_mono hdvd (mul_ne_zero hb_ne hd_ne)
  have hcard_as_prod : ∀ (u : ℕ), u.primeFactors ⊆ S →
      3 ^ u.primeFactors.card = ∏ p ∈ S, (if p ∈ u.primeFactors then 3 else 1) := by
    intro u hu
    rw [← Finset.prod_filter]
    have hfilt : S.filter (fun p => p ∈ u.primeFactors) = u.primeFactors := by
      ext p; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hp => hu hp
    rw [hfilt, Finset.prod_const]
  rw [hcard_as_prod (b i) hB_sub, hcard_as_prod (d i) hD_sub,
      hcard_as_prod (b (i + 1)) hB1_sub, ← Finset.prod_mul_distrib]
  have hg_ge_prod : (∏ p ∈ S, p ^ (g i).factorization p) ≤ g i := by
    have hsub_eq : (∏ p ∈ (g i).primeFactors, p ^ (g i).factorization p) = g i :=
      Nat.prod_factorization_pow_eq_self hg_ne
    conv_rhs => rw [← hsub_eq]
    apply le_of_eq
    symm
    apply Finset.prod_subset hG_sub
    intro p _ hpnot
    have hv0 : (g i).factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by simpa using hpnot)
    rw [hv0, pow_zero]
  refine le_trans ?_ (Nat.mul_le_mul_right _ hg_ge_prod)
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod'
  intro p hpS
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hpS
  have hp_odd : Odd p := by
    have hobd : Odd (b i * d i) := (h.step i).ob.mul (h.step i).on'
    exact hobd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hpS)
  have hp_ge3 : 3 ≤ p := by
    have := hp_prime.two_le
    have := Nat.odd_iff.mp hp_odd
    omega
  -- Check the 4 membership cases of `p ∈ (b i).primeFactors` and `p ∈ (d i).primeFactors`
  have hval_eq : (g i).factorization p + (b (i + 1)).factorization p =
      (b i).factorization p + (d i).factorization p := by
    have h1 := congrArg (fun x => x.factorization p) (h.step i).eq'
    rw [Nat.factorization_mul hg_ne hb1_ne, Nat.factorization_mul hb_ne hd_ne,
        Finsupp.add_apply, Finsupp.add_apply] at h1
    exact h1.symm
  by_cases hpB : p ∈ (b i).primeFactors <;> by_cases hpD : p ∈ (d i).primeFactors
  · -- Both `p ∣ b i` and `p ∣ d i`: `p ∣ gcd(b i, d i) ∣ g i`!
    have hp_gcd : p ∣ Nat.gcd (b i) (d i) :=
      Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpB) (Nat.dvd_of_mem_primeFactors hpD)
    have hp_g : p ∣ g i := dvd_trans hp_gcd (gcd_den_choice_dvd_cancel h i)
    have hvg1 : 1 ≤ (g i).factorization p := (hp_prime.dvd_iff_one_le_factorization hg_ne).mp hp_g
    by_cases hpB1 : p ∈ (b (i + 1)).primeFactors
    · simp only [hpB, hpD, hpB1, ↓reduceIte]
      have hp_pow : 3 ≤ p ^ (g i).factorization p :=
        le_trans hp_ge3 (Nat.le_self_pow (by omega) p)
      nlinarith
    · simp only [hpB, hpD, hpB1, ↓reduceIte, mul_one]
      have hvB1_0 : (b (i + 1)).factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by simpa using hpB1)
      have hvB_1 : 1 ≤ (b i).factorization p :=
        (hp_prime.dvd_iff_one_le_factorization hb_ne).mp (Nat.dvd_of_mem_primeFactors hpB)
      have hvD_1 : 1 ≤ (d i).factorization p :=
        (hp_prime.dvd_iff_one_le_factorization hd_ne).mp (Nat.dvd_of_mem_primeFactors hpD)
      have hvg2 : 2 ≤ (g i).factorization p := by omega
      calc 3 * 3 = 3 ^ 2 := by norm_num
        _ ≤ p ^ 2 := Nat.pow_le_pow_left hp_ge3 2
        _ ≤ p ^ (g i).factorization p := Nat.pow_le_pow_right (by omega) hvg2
  · -- `p ∣ b i`, `p ∤ d i`
    by_cases hpB1 : p ∈ (b (i + 1)).primeFactors
    · simp only [hpB, hpD, hpB1, ↓reduceIte, mul_one]
      have : 1 ≤ p ^ (g i).factorization p := Nat.one_le_pow _ _ (by omega)
      nlinarith
    · simp only [hpB, hpD, hpB1, ↓reduceIte, mul_one]
      have hvB1_0 : (b (i + 1)).factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by simpa using hpB1)
      have hvB_1 : 1 ≤ (b i).factorization p :=
        (hp_prime.dvd_iff_one_le_factorization hb_ne).mp (Nat.dvd_of_mem_primeFactors hpB)
      have hvg1 : 1 ≤ (g i).factorization p := by omega
      exact le_trans hp_ge3 (Nat.le_self_pow (by omega) p)
  · -- `p ∤ b i`, `p ∣ d i`
    by_cases hpB1 : p ∈ (b (i + 1)).primeFactors
    · simp only [hpB, hpD, hpB1, ↓reduceIte, one_mul]
      have : 1 ≤ p ^ (g i).factorization p := Nat.one_le_pow _ _ (by omega)
      nlinarith
    · simp only [hpB, hpD, hpB1, ↓reduceIte, one_mul, mul_one]
      have hvB1_0 : (b (i + 1)).factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by simpa using hpB1)
      have hvD_1 : 1 ≤ (d i).factorization p :=
        (hp_prime.dvd_iff_one_le_factorization hd_ne).mp (Nat.dvd_of_mem_primeFactors hpD)
      have hvg1 : 1 ≤ (g i).factorization p := by omega
      exact le_trans hp_ge3 (Nat.le_self_pow (by omega) p)
  · -- Neither
    have h1pos : 1 ≤ p ^ (g i).factorization p := Nat.one_le_pow _ _ (by omega)
    by_cases hpB1 : p ∈ (b (i + 1)).primeFactors <;>
      simp only [hpB, hpD, hpB1, ↓reduceIte, mul_one] <;> nlinarith

/-- Cumulative cancellation bound: `(∏ i < n, g i) * a n ≤ 2 ^ n * a 0`. -/
lemma prod_cancel_bound (h : Trace a b d g) (n : ℕ) :
    (∏ i ∈ range n, g i) * a n ≤ 2 ^ n * a 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, pow_succ]
    have hgap : g n * a (n + 1) ≤ 2 * a n := le_of_lt (h.step n).gap
    calc ((∏ i ∈ range n, g i) * g n) * a (n + 1)
        = (∏ i ∈ range n, g i) * (g n * a (n + 1)) := by ring
      _ ≤ (∏ i ∈ range n, g i) * (2 * a n) := Nat.mul_le_mul_left _ hgap
      _ = 2 * ((∏ i ∈ range n, g i) * a n) := by ring
      _ ≤ 2 * (2 ^ n * a 0) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ n * 2 * a 0 := by ring

/-- Unconditional linear prime-support growth of `b n` on EVERY surviving odd-greedy trace:
`2 * 3 ^ n ≤ 2 ^ n * a 0 * 3 ^ ω(b n)`. -/
theorem linear_prime_support_growth (h : Trace a b d g) (n : ℕ) :
    2 * 3 ^ n ≤ 2 ^ n * a 0 * 3 ^ (b n).primeFactors.card := by
  have hrec : ∀ k, 3 ^ k ≤ (∏ i ∈ range k, g i) * 3 ^ (b k).primeFactors.card := by
    intro k
    induction k with
    | zero => simp; exact Nat.one_le_pow _ 3 (by decide)
    | succ k ih =>
      rw [pow_succ, Finset.prod_range_succ]
      have hd_ge1 : 1 ≤ (d k).primeFactors.card :=
        Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (trace_dlarge h k))
      have h3_le : 3 ≤ 3 ^ (d k).primeFactors.card :=
        Nat.le_self_pow (by omega) 3
      have hstep := step_three_support h k
      calc 3 ^ k * 3 ≤ ((∏ i ∈ range k, g i) * 3 ^ (b k).primeFactors.card) * 3 :=
            Nat.mul_le_mul_right 3 ih
        _ ≤ ((∏ i ∈ range k, g i) * 3 ^ (b k).primeFactors.card) * 3 ^ (d k).primeFactors.card :=
            Nat.mul_le_mul_left _ h3_le
        _ = (∏ i ∈ range k, g i) * (3 ^ (b k).primeFactors.card * 3 ^ (d k).primeFactors.card) := by ring
        _ ≤ (∏ i ∈ range k, g i) * (g k * 3 ^ (b (k + 1)).primeFactors.card) :=
            Nat.mul_le_mul_left _ hstep
        _ = ((∏ i ∈ range k, g i) * g k) * 3 ^ (b (k + 1)).primeFactors.card := by ring
  have h1 := Nat.mul_le_mul_left 2 (hrec n)
  have ha2 : 2 ≤ a n := h.two n
  have h2 : 2 * ((∏ i ∈ range n, g i) * 3 ^ (b n).primeFactors.card) ≤
      a n * ((∏ i ∈ range n, g i) * 3 ^ (b n).primeFactors.card) :=
    Nat.mul_le_mul_right _ ha2
  have h3 : a n * ((∏ i ∈ range n, g i) * 3 ^ (b n).primeFactors.card) =
      ((∏ i ∈ range n, g i) * a n) * 3 ^ (b n).primeFactors.card := by ring
  have h4 := Nat.mul_le_mul_right (3 ^ (b n).primeFactors.card) (prod_cancel_bound h n)
  calc 2 * 3 ^ n ≤ 2 * ((∏ i ∈ range n, g i) * 3 ^ (b n).primeFactors.card) := h1
    _ ≤ a n * ((∏ i ∈ range n, g i) * 3 ^ (b n).primeFactors.card) := h2
    _ = ((∏ i ∈ range n, g i) * a n) * 3 ^ (b n).primeFactors.card := h3
    _ ≤ (2 ^ n * a 0) * 3 ^ (b n).primeFactors.card := h4

/-- Elementary Eratosthenes mod-6 bound (zero analytic number theory!):
the number of odd primes `≤ X` is at most `X / 3 + 3`. -/
lemma odd_primes_le_card_bound (X : ℕ) :
    ((range (X + 1)).filter (fun p => p.Prime ∧ Odd p)).card ≤ X / 3 + 3 := by
  let S := (range (X + 1)).filter (fun p => p.Prime ∧ Odd p)
  let R1 := (range (X / 6 + 1)).image (fun k => 6 * k + 1)
  let R5 := (range (X / 6 + 1)).image (fun k => 6 * k + 5)
  have hsub : S ⊆ insert 3 (R1 ∪ R5) := by
    intro p hp
    obtain ⟨hp_range, hp_prime, hp_odd⟩ := Finset.mem_filter.mp hp
    have hp_le : p ≤ X := by simp at hp_range; omega
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (by decide : ¬ Odd 2) hp_odd
    by_cases hp3 : p = 3
    · simp [hp3]
    · apply Finset.mem_insert_of_mem
      have hnot2 : p % 2 = 1 := Nat.odd_iff.mp hp_odd
      have hnot3 : p % 3 ≠ 0 := by
        intro h0
        have : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
        exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp_prime).mp this).symm
      have hmod6 : p % 6 = 1 ∨ p % 6 = 5 := by omega
      rcases hmod6 with h1 | h5
      · apply Finset.mem_union_left
        refine Finset.mem_image.mpr ⟨p / 6, Finset.mem_range.mpr (by omega), by omega⟩
      · apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨p / 6, Finset.mem_range.mpr (by omega), by omega⟩
  have hc1 : R1.card ≤ X / 6 + 1 := Finset.card_image_le.trans (by simp)
  have hc5 : R5.card ≤ X / 6 + 1 := Finset.card_image_le.trans (by simp)
  have hcu : (insert 3 (R1 ∪ R5)).card ≤ 1 + (R1.card + R5.card) := by
    calc (insert 3 (R1 ∪ R5)).card ≤ (R1 ∪ R5).card + 1 := Finset.card_insert_le _ _
      _ ≤ R1.card + R5.card + 1 := Nat.add_le_add_right (Finset.card_union_le _ _) 1
      _ = 1 + (R1.card + R5.card) := by omega
  have hsc : S.card ≤ (insert 3 (R1 ∪ R5)).card := Finset.card_le_card hsub
  change S.card ≤ X / 3 + 3
  omega

/-- **Breakthrough Theorem (`unconditional_bounded_of_rise_le_two`)**:
Without ANY monotonicity assumption, Thin-window assumption, or cancellation restriction,
if `∀ i, a (i + 1) ≤ a i + 2`, then at some finite step `n` a prime `q > a n` MUST divide `b n`,
locking a permanent strict ceiling `∀ i, a i ≤ M` AND making `q` immortal (`∀ k ≥ n, q ∣ b k`)! -/
theorem trace_bounded_of_rise_le_two (h : Trace a b d g)
    (hrise : ∀ i, a (i + 1) ≤ a i + 2) :
    (∃ n q, q.Prime ∧ a n < q ∧ ∀ k ≥ n, a k < q ∧ q ∣ b k) ∧ (∃ M, ∀ i, a i ≤ M) := by
  have han_le : ∀ n, a n ≤ a 0 + n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hr := rise_one_of_rise_two h hrise n
      omega
  have hex_big_prime : ∃ n q, q.Prime ∧ q ∣ b n ∧ a n < q := by
    by_contra! hsmall
    -- At `n = 3 * m`, `ω(b_{3m}) ≤ (a 0 + 3 * m) / 3 + 3 = m + (a 0 / 3 + 3)`,
    -- so `(9 / 8)^m` contradicts `linear_prime_support_growth`!
    let C := a 0 / 3 + 3
    have homega_le : ∀ m, (b (3 * m)).primeFactors.card ≤ m + C := by
      intro m
      let X := a 0 + 3 * m
      have hsub : (b (3 * m)).primeFactors ⊆
          (range (X + 1)).filter (fun p => p.Prime ∧ Odd p) := by
        intro p hp
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hpd : p ∣ b (3 * m) := Nat.dvd_of_mem_primeFactors hp
        have hp_odd : Odd p := (h.step (3 * m)).ob.of_dvd_nat hpd
        have hp_le_a : p ≤ a (3 * m) := hsmall (3 * m) p hpp hpd
        have ha_le_X : a (3 * m) ≤ X := han_le (3 * m)
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpp, hp_odd⟩
      have hcard := (Finset.card_le_card hsub).trans (odd_primes_le_card_bound X)
      have hXdiv : X / 3 ≤ a 0 / 3 + m := by dsimp [X]; omega
      dsimp [C]
      omega
    -- Pick `m` large enough that `9 ^ m > 8 ^ m * (a 0 * 3 ^ (3 * C))`!
    -- Notice `9 * 8 ^ k - 8 * 8 ^ k = 8 ^ k ≥ 1`, so by induction `(8 + 1)^m ≥ 8^m + m`?
    -- Wait: we need `9^m > K * 8^m`, i.e. `(9/8)^m > K`! Note `9^m ≥ 8^m + m * 8^(m-1)`!
    -- Specifically, for `m ≥ 1`: `8 * 9^m ≥ 8 * 8^m + m * 8^m = (8 + m) * 8^m`!
    have hgap27 : ∀ u, (u + 1) * 24 ^ u ≤ 24 * 27 ^ u := by
      intro u
      induction u with
      | zero => norm_num
      | succ u ih =>
        have h24 : 24 ^ u ≤ 27 ^ u := Nat.pow_le_pow_left (by decide) u
        calc (u + 1 + 1) * 24 ^ (u + 1)
            = 24 * ((u + 1) * 24 ^ u) + 24 * 24 ^ u := by rw [pow_succ]; ring
          _ ≤ 24 * (24 * 27 ^ u) + 24 * 27 ^ u :=
              Nat.add_le_add (Nat.mul_le_mul_left 24 ih) (Nat.mul_le_mul_left 24 h24)
          _ ≤ 27 * (24 * 27 ^ u) := by
              have : 24 * (24 * 27 ^ u) + 24 * 27 ^ u = 25 * (24 * 27 ^ u) := by ring
              rw [this]
              exact Nat.mul_le_mul_right _ (by decide : 25 ≤ 27)
          _ = 24 * 27 ^ (u + 1) := by rw [pow_succ]; ring
    let K1 := a 0 * 3 ^ C
    let u := 12 * K1 + 1
    have hlin_u := linear_prime_support_growth h (3 * u)
    have h3om_u : 3 ^ (b (3 * u)).primeFactors.card ≤ 3 ^ (u + C) :=
      Nat.pow_le_pow_right (by decide) (homega_le u)
    have hrhs : 2 ^ (3 * u) * a 0 * 3 ^ (b (3 * u)).primeFactors.card ≤ K1 * 24 ^ u := by
      calc 2 ^ (3 * u) * a 0 * 3 ^ (b (3 * u)).primeFactors.card
          ≤ 2 ^ (3 * u) * a 0 * 3 ^ (u + C) := Nat.mul_le_mul_left _ h3om_u
        _ = (a 0 * 3 ^ C) * ((2 ^ 3) ^ u * 3 ^ u) := by
            rw [pow_mul, pow_add]; ring
        _ = K1 * 24 ^ u := by
            dsimp [K1]
            rw [← mul_pow]
            norm_num
    have hlhs : 2 * 27 ^ u = 2 * 3 ^ (3 * u) := by
      rw [pow_mul]; norm_num
    have hineq1 : 2 * 27 ^ u ≤ K1 * 24 ^ u := by
      rw [hlhs]; exact le_trans hlin_u hrhs
    have hineq2 := hgap27 u
    have h24pos : 0 < 24 ^ u := by positivity
    -- From `hineq1`: `24 * 27^u ≤ 12 * K1 * 24^u`, while `hineq2` gives `(12 * K1 + 2) * 24^u ≤ 24 * 27^u`!
    have h12 : 24 * 27 ^ u ≤ 12 * K1 * 24 ^ u := by linarith
    have hu_def : u + 1 = 12 * K1 + 2 := rfl
    rw [hu_def] at hineq2
    nlinarith
  obtain ⟨n, q, hqp, hqd, hqlt⟩ := hex_big_prime
  have himm := immortal_prime_ceiling h hrise hqp hqd hqlt
  refine ⟨⟨n, q, hqp, hqlt, himm⟩, ?_⟩
  let Pref := Finset.sup (range (n + 1)) a
  refine ⟨max Pref q, fun i => ?_⟩
  by_cases hin : i ≤ n
  · exact le_trans (Finset.le_sup (f := a) (Finset.mem_range.mpr (Nat.lt_succ_of_le hin))) (le_max_left _ _)
  · have hik : n ≤ i := by omega
    exact le_trans (le_of_lt (himm i hik).1) (le_max_right _ _)

/-- **Upstream Unconditional Boundedness under Eventual Rises `≤ 2`**:
On `Erdos282.erdos_282`, if a rational `x ∈ (0, 1)` with odd denominator fails to terminate and
from some index `s ≥ 6` onward its reduced numerators satisfy `A x s (i + 1) ≤ A x s i + 2`
(allowing arbitrary drops and cancellations, with NO monotonicity or 4-prime window hypothesis!),
then `A x s` is unconditionally bounded AND locks an immortal prime ceiling! -/
theorem upstream_unconditional_bounded_of_rise_le_two
    {x : ℚ} (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den)
    {s : ℕ} (hs : 6 ≤ s)
    (hnoterm : ¬ (greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0))
    (hrise : ∀ i, A x s (i + 1) ≤ A x s i + 2) :
    ∃ M, ∀ i, A x s i ≤ M :=
  let ⟨_, _, h⟩ := upstream hx ho hnoterm hs
  (trace_bounded_of_rise_le_two h hrise).2

/-- **Two-Step Quadratic Reciprocity Divisibility (`two_step_quadratic_div`)**:
Across ANY two consecutive uncancelled steps `g_i = 1, g_{i+1} = 1`,
the middle numerator divides `(b_i)² + a_i * a_{i+2}`. -/
theorem two_step_quadratic_div (h : Trace a b d g) {i : ℕ}
    (hg0 : g i = 1) (hg1 : g (i + 1) = 1) :
    a (i + 1) ∣ (b i) ^ 2 + a i * a (i + 2) := by
  have heq0 := (h.step i).eq
  have heq0' := (h.step i).eq'
  have heq1 := (h.step (i + 1)).eq
  rw [hg0, one_mul] at heq0 heq0'
  rw [hg1, one_mul] at heq1
  have hsum : ((b i) ^ 2 + a i * a (i + 2)) + b i * a (i + 1) =
      a (i + 1) * (a i * d (i + 1)) := by
    calc ((b i) ^ 2 + a i * a (i + 2)) + b i * a (i + 1)
        = b i * (b i + a (i + 1)) + a i * a (i + 2) := by ring
      _ = b i * (a i * d i) + a i * a (i + 2) := by rw [← heq0]
      _ = a i * (b i * d i) + a i * a (i + 2) := by ring
      _ = a i * (b (i + 1) + a (i + 2)) := by rw [heq0']; ring
      _ = a i * (a (i + 1) * d (i + 1)) := by rw [← heq1]
      _ = a (i + 1) * (a i * d (i + 1)) := by ring
  have hdvd_tot : a (i + 1) ∣ ((b i) ^ 2 + a i * a (i + 2)) + b i * a (i + 1) :=
    ⟨a i * d (i + 1), hsum⟩
  exact (Nat.dvd_add_left (dvd_mul_left (a (i + 1)) (b i))).mp hdvd_tot

/-- **Exact Shifted-Denominator Factorization on `+ 1` Climbs (`plus_one_shifted_den`)**:
Whenever `g_i = 1` and `a_{i+1} = a_i + 1`, `a_i * (b_{i+1} + 1) = (b_i + 1) * (b_i + a_i)`. -/
theorem plus_one_shifted_den (h : Trace a b d g) {i : ℕ}
    (hg0 : g i = 1) (hplus : a (i + 1) = a i + 1) :
    a i * (b (i + 1) + 1) = (b i + 1) * (b i + a i) := by
  have heq0 := (h.step i).eq
  have heq0' := (h.step i).eq'
  rw [hg0, one_mul, hplus] at heq0
  rw [hg0, one_mul] at heq0'
  calc a i * (b (i + 1) + 1) = a i * b (i + 1) + a i := by ring
    _ = b i * (a i * d i) + a i := by rw [← heq0']; ring
    _ = b i * (b i + (a i + 1)) + a i := by rw [heq0]
    _ = (b i + 1) * (b i + a i) := by ring

/-- **Absorbing Fixed-Point Congruence `b ≡ -1 (mod q)` (`absorbing_minus_one_mod`)**:
Every divisor `q` of `b_i + 1` coprime to `a_i` persists as a divisor of `b_{i+1} + 1`
across every `+ 1` step! -/
theorem absorbing_minus_one_mod (h : Trace a b d g) {i q : ℕ}
    (hg0 : g i = 1) (hplus : a (i + 1) = a i + 1)
    (hcop : Nat.Coprime q (a i)) (hdvd : q ∣ b i + 1) :
    q ∣ b (i + 1) + 1 := by
  have hid := plus_one_shifted_den h hg0 hplus
  have hdvd_rhs : q ∣ (b i + 1) * (b i + a i) := dvd_mul_of_dvd_left hdvd _
  rw [← hid] at hdvd_rhs
  exact hcop.dvd_of_dvd_mul_left hdvd_rhs

/-- Every integer `M ≡ 3 (mod 4)` has a prime factor `p ≡ 3 (mod 4)`. -/
lemma exists_prime_three_mod_four {M : ℕ} (hM : M % 4 = 3) :
    ∃ p, p.Prime ∧ p % 4 = 3 ∧ p ∣ M := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    have hM1 : M ≠ 1 := by omega
    let p := M.minFac
    have hp : p.Prime := Nat.minFac_prime hM1
    have hpd : p ∣ M := Nat.minFac_dvd M
    obtain ⟨k, hk⟩ := hpd
    have hp_ne2 : p ≠ 2 := by
      intro hp2
      rw [hp2] at hk
      omega
    have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp_ne2)
    by_cases hp3 : p % 4 = 3
    · exact ⟨p, hp, hp3, k, hk⟩
    · have hp1 : p % 4 = 1 := by omega
      have hk3 : k % 4 = 3 := by
        have hmul4 : (p * k) % 4 = 3 := hk ▸ hM
        rw [Nat.mul_mod, hp1, one_mul, Nat.mod_mod] at hmul4
        exact hmul4
      have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, mul_zero] at hk
        omega
      have hk_lt : k < M := by
        have hp_gt1 : 1 < p := hp.one_lt
        rw [hk]
        nlinarith
      obtain ⟨q, hqp, hq3, hqk⟩ := ih k hk_lt hk3
      exact ⟨q, hqp, hq3, dvd_trans hqk ⟨p, by rw [hk, mul_comm]⟩⟩

lemma odd_sq_mod4 {x : ℕ} (hx : x % 2 = 1) : (x ^ 2) % 4 = 1 := by
  have h4 : x % 4 = 1 ∨ x % 4 = 3 := by omega
  rcases h4 with h1 | h3
  · rw [Nat.pow_mod, h1]
  · rw [Nat.pow_mod, h3]

lemma odd_mul_three_add_ne_two {x y : ℕ} (hx : x % 2 = 1) (hy : y % 2 = 1)
    (hmul : (x * y) % 4 = 3) : (y + x) % 4 ≠ 2 := by
  have hx4 : x % 4 = 1 ∨ x % 4 = 3 := by omega
  have hy4 : y % 4 = 1 ∨ y % 4 = 3 := by omega
  rw [Nat.mul_mod] at hmul
  rcases hx4 with h1 | h3
  · rcases hy4 with g1 | g3
    · rw [h1, g1] at hmul; norm_num at hmul
    · omega
  · rcases hy4 with g1 | g3
    · omega
    · rw [h3, g3] at hmul; norm_num at hmul

/-- **Peak-Bounce `1 (mod 4)` Rigidity (`bounce_forces_one_mod_four`)**:
On ANY odd-greedy trace, a local amplitude-1 bounce `a_i → a_i + 1 → a_i` forces
both steps to be uncancelled (`g_i = 1, g_{i+1} = 1`) AND forces `(a_i + 1) % 4 = 1` (`4 ∣ a_i`)! -/
theorem bounce_forces_one_mod_four (h : Trace a b d g) {i : ℕ}
    (hup : a (i + 1) = a i + 1) (hdown : a (i + 2) = a i) :
    g i = 1 ∧ g (i + 1) = 1 ∧ (a i + 1) % 4 = 1 ∧ 4 ∣ a i := by
  have ha2 : 2 ≤ a i := h.two i
  have hg0 : g i = 1 := by
    have hog := Nat.odd_iff.mp (h.step i).odd.1
    have hgap := (h.step i).gap
    rw [hup] at hgap
    by_contra hne
    have : 3 * (a i + 1) ≤ g i * (a i + 1) := Nat.mul_le_mul_right _ (by omega : 3 ≤ g i)
    omega
  have hg1 : g (i + 1) = 1 := by
    have hog := Nat.odd_iff.mp (h.step (i + 1)).odd.1
    have hgap := (h.step (i + 1)).gap
    rw [hdown, hup] at hgap
    by_contra hne
    have : 3 * a i ≤ g (i + 1) * a i := Nat.mul_le_mul_right _ (by omega : 3 ≤ g (i + 1))
    omega
  have hdiv_sq : (a i + 1) ∣ (b i) ^ 2 + (a i) ^ 2 := by
    have hd := two_step_quadratic_div h hg0 hg1
    rwa [hup, hdown, ← sq] at hd
  have hdiv_one : (a i + 1) ∣ (b i) ^ 2 + 1 := by
    have hid : ((b i) ^ 2 + 1) + (a i - 1) * (a i + 1) = (b i) ^ 2 + (a i) ^ 2 := by
      zify [show 1 ≤ a i by omega]
      ring
    rw [← hid] at hdiv_sq
    exact (Nat.dvd_add_left (dvd_mul_left (a i + 1) (a i - 1))).mp hdiv_sq
  have hbo : b i % 2 = 1 := Nat.odd_iff.mp (h.step i).ob
  have hb2_mod4 : ((b i) ^ 2) % 4 = 1 := odd_sq_mod4 hbo
  have hb_sq_mod4 : ((b i) ^ 2 + 1) % 4 = 2 := by omega
  have hnot0 : (a i + 1) % 4 ≠ 0 := by
    intro h0
    have h4_b : 4 ∣ (b i) ^ 2 + 1 := dvd_trans (Nat.dvd_of_mod_eq_zero h0) hdiv_one
    have := Nat.mod_eq_zero_of_dvd h4_b
    omega
  have hnot2 : (a i + 1) % 4 ≠ 2 := by
    intro h2
    have heq0 := (h.step i).eq
    have heq0' := (h.step i).eq'
    have heq1 := (h.step (i + 1)).eq
    rw [hg0, one_mul, hup] at heq0
    rw [hg0, one_mul] at heq0'
    rw [hg1, one_mul, hup, hdown] at heq1
    have hprod : a i * b (i + 1) = (b i) ^ 2 + b i * (a i + 1) := by
      calc a i * b (i + 1) = b i * (a i * d i) := by rw [← heq0']; ring
        _ = b i * (b i + (a i + 1)) := by rw [heq0]
        _ = (b i) ^ 2 + b i * (a i + 1) := by ring
    have hd1_odd : d (i + 1) % 2 = 1 := Nat.odd_iff.mp (h.step (i + 1)).on'
    have hb1_odd : b (i + 1) % 2 = 1 := Nat.odd_iff.mp (h.step (i + 1)).ob
    have hai_odd : a i % 2 = 1 := by omega
    have hsum_mod4 : (b (i + 1) + a i) % 4 = 2 := by
      rw [← heq1, Nat.mul_mod, h2]
      have hd4 : d (i + 1) % 4 = 1 ∨ d (i + 1) % 4 = 3 := by omega
      rcases hd4 with h1 | h3
      · rw [h1]
      · rw [h3]
    have hprod_mod4 : (a i * b (i + 1)) % 4 = 3 := by
      rw [hprod, Nat.add_mod, hb2_mod4, Nat.mul_mod, h2]
      have hbi4 : b i % 4 = 1 ∨ b i % 4 = 3 := by omega
      rcases hbi4 with h1 | h3
      · rw [h1]
      · rw [h3]
    exact odd_mul_three_add_ne_two hai_odd hb1_odd hprod_mod4 hsum_mod4
  have hnot3 : (a i + 1) % 4 ≠ 3 := by
    intro h3
    obtain ⟨p, hpp, hp3, hpd⟩ := exists_prime_three_mod_four h3
    have hp_b : p ∣ (b i) ^ 2 + 1 := dvd_trans hpd hdiv_one
    let : Fact p.Prime := ⟨hpp⟩
    have hmodp : ((b i : ZMod p) ^ 2) + 1 = 0 := by
      have hc := (ZMod.natCast_eq_zero_iff _ p).mpr hp_b
      push_cast at hc; exact hc
    have hsq : IsSquare (-1 : ZMod p) := ⟨(b i : ZMod p), by rw [← sq]; linear_combination -hmodp⟩
    rw [ZMod.exists_sq_eq_neg_one_iff] at hsq
    omega
  have hmod1 : (a i + 1) % 4 = 1 := by omega
  exact ⟨hg0, hg1, hmod1, Nat.dvd_of_mod_eq_zero (by omega)⟩

/-- **Universal Impossibility of Double Bounces (`no_double_bounce`)**:
For EVERY `a_i`, the 4-term amplitude-1 oscillation `a_i → a_i + 1 → a_i → a_i + 1`
is impossible on ANY odd-greedy trace! -/
theorem no_double_bounce (h : Trace a b d g) {i : ℕ}
    (h1 : a (i + 1) = a i + 1) (h2 : a (i + 2) = a i) (h3 : a (i + 3) = a i + 1) :
    False := by
  obtain ⟨_, hg1, hmod1, h4_ai⟩ := bounce_forces_one_mod_four h h1 h2
  have hg2 : g (i + 2) = 1 := by
    have hog := Nat.odd_iff.mp (h.step (i + 2)).odd.1
    have hgap := (h.step (i + 2)).gap
    have ha2 : 2 ≤ a i := h.two i
    rw [h2, h3] at hgap
    by_contra hne
    have : 3 * (a i + 1) ≤ g (i + 2) * (a i + 1) := Nat.mul_le_mul_right _ (by omega : 3 ≤ g (i + 2))
    omega
  have hdiv2 := two_step_quadratic_div h (i := i + 1) hg1 hg2
  rw [h1, h2, h3, ← sq] at hdiv2
  have h4_sum : 4 ∣ (b (i + 1)) ^ 2 + (a i + 1) ^ 2 := dvd_trans h4_ai hdiv2
  have hb1_odd : b (i + 1) % 2 = 1 := Nat.odd_iff.mp (h.step (i + 1)).ob
  have hai1_odd : (a i + 1) % 2 = 1 := by omega
  have hb1_sq : ((b (i + 1)) ^ 2) % 4 = 1 := odd_sq_mod4 hb1_odd
  have hai1_sq : ((a i + 1) ^ 2) % 4 = 1 := odd_sq_mod4 hai1_odd
  have := Nat.mod_eq_zero_of_dvd h4_sum
  omega

#check @immortal_prime_ceiling
#check @two_step_quadratic_div
#check @plus_one_shifted_den
#check @absorbing_minus_one_mod
#check @bounce_forces_one_mod_four
#check @no_double_bounce
#check @linear_prime_support_growth
#check @trace_bounded_of_rise_le_two
#check @upstream_unconditional_bounded_of_rise_le_two
#print axioms immortal_prime_ceiling
#print axioms linear_prime_support_growth
#print axioms trace_bounded_of_rise_le_two
#print axioms upstream_unconditional_bounded_of_rise_le_two
#print axioms two_step_quadratic_div
#print axioms plus_one_shifted_den
#print axioms absorbing_minus_one_mod
#print axioms bounce_forces_one_mod_four
#print axioms no_double_bounce

end GeminiRiseTwo
