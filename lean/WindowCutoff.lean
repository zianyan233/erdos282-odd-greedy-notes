import FormalConjectures.ErdosProblems.«282»

/-!
# Erdős Problem 282 — partial results for the odd greedy algorithm
Upstream FormalConjectures/ErdosProblems/282.lean:67 (declaration Erdos282.erdos_282)
Credit @zianyan233

The original universal statement remains open here. We use the upstream
remainder function, including the deletion of the denominator at every step.

* `window_cutoff` identifies the exact bound for a uniform termination test.
* `frequent` forces a numerator of at least 16 in every block of 18
  remainders of a putative infinite run, starting at index 6 or later.
* `arbitrarily_long_at_sixteen` proves that no finite block length suffices
  to force 17 by this method. Each length has its own starting fraction.
* `bounded_of_limits` and `bounded_of_unit_rises` constrain unbounded
  trajectories by prime-power divisibility and growth.
* `terminates_of_window` and `terminates_of_monotone_tail` prove the
  requested conclusion under explicit additional hypotheses.
-/

open Filter Erdos282

namespace OMA.OddGreedy

/-- Each pair stores a modulus and possible residues of the current denominator.
Forgetting the correlations between the moduli can introduce spurious paths.
The proof only uses preservation of every actual path. -/
abbrev Box := List (ℕ × List ℕ)

def start : Box :=
  [16, 9, 25, 7, 11, 13].map fun m => (m, List.range m)

/-- For a/b → c/e with cancellation g, b + gc = an for odd n and
a*g*e = b*(b + g*c). We check the first identity modulo gcd(m,2a) and the
second modulo m. If g is one of the three specified primes then g divides e. -/
def advance (a c g : ℕ) (w : ℕ × List ℕ) : ℕ × List ℕ :=
  let m := w.1
  let d := m.gcd (2*a)
  let src := w.2.filter fun x => (x + g*c) % d == a % d
  let vals := src.map fun x => x*(x+g*c) % m
  (m, (List.range m).filter fun y =>
    vals.contains (a*g*y % m) &&
    ((2*c).gcd m).gcd y == 1 &&
    (!(m == g && (g == 7 || g == 11 || g == 13)) || y == 0))

def options (a : ℕ) : List (ℕ × ℕ) :=
  ((List.range 16).flatMap (fun c => (List.range 14).map (fun g => (c,g)))).filter fun v =>
    let c := v.1
    let g := v.2
    2 ≤ c && g*c < 2*a && g%2 == 1 && (a+c)%2 == 1 && a.gcd (g*c) == 1

/-- Explicit table for faster kernel reduction. The lemma `options_eq_choices`
checks it against the defining inequalities and gcd conditions. -/
def choices : ℕ → List (ℕ × ℕ)
  | 2 => [(3, 1)]
  | 3 => [(2, 1), (4, 1)]
  | 4 => [(3, 1), (5, 1), (7, 1)]
  | 5 => [(2, 1), (2, 3), (4, 1), (6, 1), (8, 1)]
  | 6 => [(5, 1), (7, 1), (11, 1)]
  | 7 => [(2, 1), (2, 3), (2, 5), (4, 1), (4, 3), (6, 1), (8, 1), (10, 1), (12, 1)]
  | 8 => [(3, 1), (3, 3), (3, 5), (5, 1), (5, 3), (7, 1), (9, 1), (11, 1), (13, 1), (15, 1)]
  | 9 => [(2, 1), (2, 5), (2, 7), (4, 1), (8, 1), (10, 1), (14, 1)]
  | 10 => [(3, 1), (3, 3), (7, 1), (9, 1), (11, 1), (13, 1)]
  | 11 => [(2, 1), (2, 3), (2, 5), (2, 7), (2, 9), (4, 1), (4, 3), (4, 5), (6, 1), (6, 3), (8, 1), (10, 1), (12, 1), (14, 1)]
  | 12 => [(5, 1), (7, 1), (11, 1), (13, 1)]
  | 13 => [(2, 1), (2, 3), (2, 5), (2, 7), (2, 9), (2, 11), (4, 1), (4, 3), (4, 5), (6, 1), (6, 3), (8, 1), (8, 3), (10, 1), (12, 1), (14, 1)]
  | 14 => [(3, 1), (3, 3), (3, 5), (3, 9), (5, 1), (5, 3), (5, 5), (9, 1), (9, 3), (11, 1), (13, 1), (15, 1)]
  | 15 => [(2, 1), (2, 7), (2, 11), (2, 13), (4, 1), (4, 7), (8, 1), (14, 1)]
  | _ => []

def canStart (a c g : ℕ) (w : ℕ × List ℕ) : Bool :=
  let d := w.1.gcd (2*a)
  d == 1 || w.2.any fun x => (x+g*c)%d == a%d

/-- The test returns true when it has ruled out every possible length-k path
of positive steps with subsequent reduced numerators in the interval [2,15]. -/
def blocked : ℕ → ℕ → Box → Bool
  | 0, _, _ => false
  | k+1, a, W => (choices a).all fun v =>
    let U := W.map (advance a v.1 v.2)
    !(W.all (canStart a v.1 v.2)) || U.any (fun w => w.2.isEmpty) || blocked k v.1 U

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

lemma Step.prime (h : Step a b c e n g) (hg : g.Prime) : g ∣ e := by
  have h₁ : g ∣ b ↔ g ∣ n := by
    constructor
    · intro hb
      apply (Nat.coprime_mul_iff_right.mp h.reduced).1.symm.dvd_of_dvd_mul_left
      rw [h.eq]
      exact dvd_add hb (dvd_mul_right _ _)
    · intro hn
      apply (Nat.dvd_add_iff_left (dvd_mul_right g c)).mpr
      rw [← h.eq]
      exact dvd_mul_of_dvd_right hn _
  have hb := (hg.dvd_mul.mp (show g ∣ b*n from ⟨_, h.eq'⟩)).elim id h₁.mpr
  obtain ⟨k,hk⟩ := h₁.mp hb
  have he : e = b*k := Nat.mul_left_cancel hg.pos (by rw [← h.eq', hk]; ring)
  exact he ▸ dvd_mul_of_dvd_left hb k

lemma Step.option (h : Step a b c e n g) (ha : a < 16) (hc : 2 ≤ c) (hc' : c < 16) :
    (c,g) ∈ options a := by
  have h1 := h.gap
  have h2 := Nat.mul_le_mul_left g hc
  have hg := Nat.odd_iff.mp h.odd.1
  have hp := congrArg (· % 2) h.eq
  rw [Nat.add_mod, Nat.mul_mod, Nat.odd_iff.mp h.on', Nat.odd_iff.mp h.ob,
    Nat.mul_mod g, hg] at hp
  have hp' : (a+c)%2 = 1 := by omega
  simp only [options, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range,
    Prod.mk.injEq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨⟨c, hc', g, by omega, rfl, rfl⟩, ⟨⟨⟨hc, h.gap⟩, hg⟩, hp'⟩, h.reduced⟩

def Supports (W : Box) (b : ℕ) : Prop := ∀ w ∈ W, 0 < w.1 ∧ b % w.1 ∈ w.2

lemma initial (b : ℕ) : Supports start b := by
  intro w hw
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hw
  have pm : 0 < m := by simp at hm; omega
  refine ⟨pm, ?_⟩
  apply List.mem_range.mpr
  exact Nat.mod_lt _ pm

lemma Step.transport (h : Step a b c e n g) {W : Box} (hs : Supports W b) :
    Supports (W.map (advance a c g)) e := by
  intro v hv
  obtain ⟨⟨m,r⟩, hw, rfl⟩ := List.mem_map.mp hv
  obtain ⟨hm, hb⟩ := hs _ hw
  change 0 < m at hm
  change b%m ∈ r at hb
  refine ⟨hm, ?_⟩
  have h1 : b + g*c ≡ a [MOD 2*a] := by
    rw [← h.eq]
    obtain ⟨k,hk⟩ := h.on'
    rw [hk, show a*(2*k+1) = a+2*a*k by ring]
    simp [Nat.ModEq]
  have h2 : b%m + g*c ≡ a [MOD m.gcd (2*a)] :=
    (((Nat.mod_modEq b m).add_right _).of_dvd (Nat.gcd_dvd_left _ _)).trans
      (h1.of_dvd (Nat.gcd_dvd_right _ _))
  have h3 : b*(b+g*c) = a*g*e := by
    rw [← h.eq, Nat.mul_left_comm, h.eq', Nat.mul_assoc]
  have h4 : b%m*(b%m+g*c) ≡ a*g*(e%m) [MOD m] :=
    ((Nat.mod_modEq b m).mul ((Nat.mod_modEq b m).add_right _)).trans
      (by rw [h3]; exact (Nat.mod_modEq e m).symm.mul_left _)
  have cop : (2*c).Coprime e :=
    Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_two_left.mpr h.odd.2, h.ce⟩
  have cy : ((2*c).gcd m).gcd (e%m) = 1 := by
    rw [Nat.gcd_comm, ((Nat.mod_modEq e m).of_dvd (Nat.gcd_dvd_right (2*c) m)).gcd_eq,
      Nat.gcd_comm]
    exact Nat.Coprime.of_dvd_left (Nat.gcd_dvd_left _ _) cop
  simp only [advance, List.mem_filter, List.mem_range, Bool.and_eq_true,
    beq_iff_eq, List.contains_iff_mem, List.mem_map, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨Nat.mod_lt _ hm, ⟨⟨b%m, ⟨hb, h2⟩, h4⟩, cy⟩, ?_⟩
  apply or_iff_not_imp_left.mpr
  simp only [Bool.not_eq_false, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  rintro ⟨rfl, h'⟩
  exact Nat.mod_eq_zero_of_dvd (h.prime (by rcases h' with (rfl|rfl)|rfl <;> decide))

lemma options_eq_choices (h : a < 16) : options a = choices a := by
  have H : (List.range 16).all (fun i => options i == choices i) = true := by decide +kernel
  exact eq_of_beq (List.all_eq_true.mp H _ (List.mem_range.mpr h))

lemma Step.continueRun (h : Step a b c e n g) {W : Box} (hs : Supports W b)
    (ha : a < 16) (hc : 2 ≤ c) (hc' : c < 16) {k : ℕ}
    (hk : blocked (k+1) a W = true) :
    blocked k c (W.map (advance a c g)) = true := by
  have hw : W.all (canStart a c g) = true := by
    apply List.all_eq_true.mpr
    rintro ⟨m,r⟩ hmr
    have hb : b%m ∈ r := (hs _ hmr).2
    have h1 : b + g*c ≡ a [MOD 2*a] := by
      rw [← h.eq]
      obtain ⟨l,hl⟩ := h.on'
      rw [hl, show a*(2*l+1) = a+2*a*l by ring]
      simp [Nat.ModEq]
    simp only [canStart, Bool.or_eq_true]
    exact Or.inr (List.any_eq_true.mpr ⟨b%m, hb, beq_iff_eq.mpr
      ((((Nat.mod_modEq b m).add_right (g*c)).of_dvd (Nat.gcd_dvd_left m (2*a))).trans
        (h1.of_dvd (Nat.gcd_dvd_right _ _)))⟩)
  have hm := h.option ha hc hc'
  rw [options_eq_choices ha] at hm
  rw [blocked] at hk
  have hop := List.all_eq_true.mp hk _ hm
  simp only [hw, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.any_eq_true,
    List.isEmpty_iff] at hop
  rcases hop with ⟨w,hw',he⟩|hs'
  · have hv := (h.transport hs w hw').2
    rw [he] at hv
    contradiction
  · exact hs'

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

lemma Alive.escape (h : Alive A x k) (f : Fresh A x) {W : Box}
    (hs : Supports W x.den) (hk : blocked k (num x) W = true)
    (hn : num x < 16) (ht : ∀ i < k, num (rem A x i) < 16) : False := by
  induction k generalizing A x W with
  | zero => simp [blocked] at hk
  | succ k ih =>
    obtain ⟨f',g,hs'⟩ := h.move f
    have hc := ht 0 (by omega)
    rw [h.sub_eq] at hc
    refine ih h.next f' (hs'.transport hs) (hs'.continueRun hs hn (h.next.two f') hc hk) hc ?_
    intro i hi
    rw [← rem_succ h.pos]
    exact ht (i+1) (by omega)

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

/- Bounded jumps

If a fixed integer D absorbs every cancellation, a denominator valuation above
the corresponding valuation of D stays constant. Each new such prime rules out
one residue for all later numerators. The Chinese remainder theorem then
constructs arbitrarily long intervals which no later numerator can enter. -/

lemma odd_ne_zero {m : ℕ} (h : Odd m) : m ≠ 0 := by have := Nat.odd_iff.mp h; omega

lemma Step.freeze (h : Step a b c e n g) {p : ℕ} (hp : p.Prime)
    (hlt : g.factorization p < b.factorization p) :
    e.factorization p = b.factorization p := by
  have nb := odd_ne_zero h.ob
  have nn := odd_ne_zero h.on'
  have ng := odd_ne_zero h.odd.1
  have ne := odd_ne_zero h.odd.2
  have h1 : b.gcd n ∣ g := by
    have hc : b.gcd n ∣ g*c := by
      apply (Nat.dvd_add_iff_right (Nat.gcd_dvd_left b n)).mpr
      rw [← h.eq]
      exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
    have he : b.gcd n ∣ g*e := by
      rw [← h.eq']
      exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
    have hh := Nat.dvd_gcd hc he
    rwa [Nat.gcd_mul_left, h.ce.gcd_eq_one, mul_one] at hh
  have h2 := Nat.factorization_le_iff_dvd (Nat.gcd_ne_zero_left nb) ng |>.mpr h1
  rw [Nat.factorization_gcd nb nn] at h2
  have h3 : min (b.factorization p) (n.factorization p) ≤ g.factorization p := h2 p
  have h4 : p ^ (g.factorization p) ∣ b :=
    (hp.pow_dvd_iff_le_factorization nb).mpr hlt.le
  have h5 : p ^ (g.factorization p) ∣ n := by
    apply (Nat.Coprime.of_dvd_left h4 h.ab.symm).dvd_of_dvd_mul_left
    rw [h.eq]
    exact dvd_add h4 (dvd_mul_of_dvd_left (Nat.ordProj_dvd _ _) _)
  have h6 := (hp.pow_dvd_iff_le_factorization nn).mp h5
  have h7 := congrArg (fun k : ℕ => k.factorization p) h.eq'
  simp only [Nat.factorization_mul nb nn, Nat.factorization_mul ng ne, Finsupp.add_apply] at h7
  omega

structure Route (u v : ℕ → ℕ) (D : ℕ) : Prop where
  pos : 0 < D
  proper : ∀ i, u i < v i
  edge : ∀ i, ∃ n g, Step (u i) (v i) (u (i+1)) (v (i+1)) n g ∧ g ∣ D

variable {u v : ℕ → ℕ} {D : ℕ}

lemma Route.persist (h : Route u v D) {p i : ℕ} (hp : p.Prime)
    (hi : D.factorization p < (v i).factorization p) (j : ℕ) (hj : i ≤ j) :
    (v j).factorization p = (v i).factorization p := by
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j _ ih =>
    obtain ⟨n,g,st,hg⟩ := h.edge j
    have he := (Nat.factorization_le_iff_dvd (odd_ne_zero st.odd.1) h.pos.ne').mpr hg p
    exact (st.freeze hp (he.trans_lt (by rwa [ih]))).trans ih

lemma Route.gaps (h : Route u v D) (hu : ∀ i B, ∃ j ≥ i, B < u j) (k : ℕ) :
    ∃ i M r : ℕ, 0 < M ∧
      (∀ p : ℕ, p.Prime → p ∣ M → D.factorization p < (v i).factorization p) ∧
      ∀ j ≥ i, ∀ s < k, ¬ u j ≡ r+s [MOD M] := by
  induction k with
  | zero =>
    exact ⟨0, 1, 0, by decide, fun p hp hd => (hp.not_dvd_one hd).elim, by simp⟩
  | succ k ih =>
    obtain ⟨i,M,r,hM,hp,hr⟩ := ih
    obtain ⟨l,hle,hl⟩ := hu i (v i*D)
    have vi := Nat.zero_lt_of_lt (h.proper i)
    have hv : ¬ v l ∣ v i*D :=
      fun hd => (not_le.mpr (hl.trans (h.proper l))) (Nat.le_of_dvd (Nat.mul_pos vi h.pos) hd)
    rw [← Nat.factorization_prime_le_iff_dvd (Nat.zero_lt_of_lt (h.proper l)).ne'
      (Nat.mul_pos vi h.pos).ne', Nat.factorization_mul vi.ne' h.pos.ne'] at hv
    push Not at hv
    obtain ⟨p,pp,high⟩ := hv
    rw [Finsupp.add_apply] at high
    have fresh : ¬ p ∣ M := fun hd => by
      have := h.persist pp (hp p pp hd) l hle
      omega
    have hd : D.factorization p < (v l).factorization p := by omega
    obtain ⟨z,hz,hz'⟩ := Nat.chineseRemainder (pp.coprime_iff_not_dvd.mpr fresh).symm
      r (p*k-k)
    refine ⟨l,M*p,z,Nat.mul_pos hM pp.pos,?_,?_⟩
    · intro q pq hq
      rcases pq.dvd_mul.mp hq with hq|hq
      · rw [h.persist pq (hp q pq hq) l hle]
        exact hp q pq hq
      · have eq := (Nat.prime_dvd_prime_iff_eq pq pp).mp hq
        exact eq.symm ▸ hd
    · intro j hj s hs he
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hs) with hlt|rfl
      · exact hr j (hle.trans hj) s hlt ((he.of_dvd (dvd_mul_right M p)).trans (hz.add_right _))
      have he' := (he.of_dvd (dvd_mul_left p M)).trans (hz'.add_right s)
      rw [Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ pp.pos)] at he'
      have huj := (Nat.modEq_zero_iff_dvd.mp (he'.trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right p s))))
      have hj' := h.persist pp hd j hj
      have hvj := Nat.dvd_of_factorization_pos (n := v j) (p := p) (by omega)
      obtain ⟨n,g,step,_⟩ := h.edge j
      have hc := Nat.dvd_gcd huj hvj
      rw [step.ab.gcd_eq_one] at hc
      exact pp.not_dvd_one hc

theorem Route.bounded (h : Route u v D) (K : ℕ) (hK : ∀ i, u (i+1) ≤ u i+K) :
    ∃ i B, ∀ j ≥ i, u j < B := by
  by_contra! hu
  obtain ⟨i,M,r,hM,_,hgap⟩ := h.gaps (fun a b => by
    obtain ⟨j,hj,hb⟩ := hu a (b+1)
    exact ⟨j,hj,by omega⟩) K
  let B := r+M*(u i+1)
  have hb : u i < B := by
    have := Nat.le_mul_of_pos_left (u i+1) hM
    unfold B
    omega
  obtain ⟨j,hj,hge⟩ := hu i B
  apply (not_lt.mpr hge)
  clear hge
  induction j, hj using Nat.le_induction with
  | base => exact hb
  | succ j hj ih =>
    by_contra! hle
    have := hK j
    apply hgap (j+1) (by omega) (u (j+1)-B) (by omega)
    have he : B ≡ r [MOD M] := by simp [B,Nat.ModEq]
    exact (show u (j+1) ≡ B+(u (j+1)-B) [MOD M] by rw [Nat.add_sub_of_le hle]).trans
      (he.add_right _)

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

/-- Unbounded growth with bounded upward jumps requires arbitrarily large
multiplicative drops. Both bounds may be imposed only on a tail. -/
theorem bounded_of_limits {x : ℚ} (hx : x ∈ Set.Ioo 0 1) (hx_den : Odd x.den)
    {K R T : ℕ} (h₁ : ∀ i ≥ T, U x (i+1) ≤ U x i + K)
    (h₂ : ∀ i ≥ T, U x i ≤ R * U x (i+1)) :
    ∃ B, ∀ᶠ i in atTop, U x i < B := by
  by_cases h : (greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0)
  · refine ⟨1, ?_⟩
    filter_upwards [h] with i hi
    simp [U, num, hi]
  let L := max 6 T
  let v' := fun i => (rem {n | Odd n} x (L+i)).den
  have hr : Route (fun i => U x (L+i)) v' (2*R).factorial := by
    have ht : ∀ i, Clear {n | Odd n} x (L+i) 2 := fun i => ready_inf hx hx_den h
      ((le_max_left _ _).trans (Nat.le_add_right _ _))
    refine ⟨Nat.factorial_pos _, fun i => (tail_info (ht i)).2.1, ?_⟩
    intro i
    obtain ⟨hc,_,n,g,hs⟩ := tail_info (ht i)
    refine ⟨n,g,hs,Nat.dvd_factorial (Nat.pos_of_ne_zero (odd_ne_zero hs.odd.1)) ?_⟩
    have hh := h₂ (L+i) ((le_max_right _ _).trans (Nat.le_add_right _ _))
    have hg := hs.gap
    apply le_of_mul_le_mul_right _ hc
    rw [mul_assoc]
    exact (hg.le.trans (Nat.mul_le_mul_left 2 hh))
  obtain ⟨i,B,hB⟩ := hr.bounded K (fun i =>
    h₁ (L+i) ((le_max_right _ _).trans (Nat.le_add_right _ _)))
  refine ⟨B, eventually_atTop.mpr ⟨L+i, ?_⟩⟩
  intro j hj
  rw [← Nat.add_sub_of_le (show L ≤ j by omega)]
  exact hB _ (by omega)

theorem bounded_of_bounded_differences {x : ℚ} (hx : x ∈ Set.Ioo 0 1) (hx_den : Odd x.den)
    {K T : ℕ} (hh : ∀ i ≥ T, Nat.dist (U x (i+1)) (U x i) ≤ K) :
    ∃ B, ∀ᶠ i in atTop, U x i < B := by
  by_cases h : (greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0)
  · refine ⟨1, ?_⟩
    filter_upwards [h] with i hi
    simp [U, num, hi]
  apply bounded_of_limits hx hx_den (K := K) (R := K+1) (T := max T 6)
  · intro i hi
    have := hh i (by omega)
    unfold Nat.dist at this
    omega
  intro i hi
  have he := (tail_info (ready_inf hx hx_den h (show 6 ≤ i by omega))).1
  have hh' := hh i (by omega)
  unfold Nat.dist at hh'
  rw [Nat.succ_mul]
  have := Nat.le_mul_of_pos_right K he
  omega

/- Unit upward jumps. A prime power greater than twice the current numerator
cannot be lost before reaching the next multiple of its prime. -/

structure Slow (u v : ℕ → ℕ) : Prop where
  proper : ∀ i, 2 ≤ u i ∧ u i < v i
  up : ∀ i, u (i+1) ≤ u i + 1
  edge : ∀ i, ∃ n g, Step (u i) (v i) (u (i+1)) (v (i+1)) n g

lemma Slow.barrier (h : Slow u v) (i p : ℕ) (pp : p.Prime)
    (hbig : 2*u i < p^(v i).factorization p) :
    ∃ B, ∀ j ≥ i, u j < B := by
  have hpos : 0 < (v i).factorization p := by
    by_contra! hz
    rw [show (v i).factorization p = 0 by omega, pow_zero] at hbig
    have := (h.proper i).1
    omega
  let B := (u i / p + 1)*p
  have hi : u i < B := by
    have hm := Nat.mod_add_div (u i) p
    have hl := Nat.mod_lt (u i) pp.pos
    unfold B
    rw [add_mul, mul_comm (u i / p), one_mul]
    omega
  have hb : B ≤ p^(v i).factorization p := by
    by_cases he : u i < p
    · unfold B
      rw [Nat.div_eq_of_lt he, zero_add, one_mul]
      exact Nat.le_self_pow hpos.ne' p
    · have := Nat.div_mul_le_self (u i) p
      unfold B
      rw [add_mul, one_mul]
      omega
  refine ⟨B, fun j hj => ?_⟩
  suffices u j < B ∧ (v j).factorization p = (v i).factorization p from this.1
  induction j, hj using Nat.le_induction with
  | base => exact ⟨hi, rfl⟩
  | succ j _ ih =>
    obtain ⟨n,g,hs⟩ := h.edge j
    have hg : g < u j := by
      have := Nat.mul_le_mul_left g (h.proper (j+1)).1
      have := hs.gap
      omega
    have hf : g.factorization p < (v j).factorization p := by
      rw [ih.2]
      by_contra! he
      have hd := (pp.pow_dvd_iff_le_factorization (odd_ne_zero hs.odd.1)).mpr he
      exact (not_le.mpr ((hg.trans ih.1).trans_le hb)) (Nat.le_of_dvd (Nat.pos_of_ne_zero (odd_ne_zero hs.odd.1)) hd)
    have hv := (hs.freeze pp hf).trans ih.2
    refine ⟨?_, hv⟩
    have hu := h.up j
    by_contra! he
    have heq : u (j+1) = B := by omega
    have hvd := Nat.dvd_of_factorization_pos (p := p) (n := v (j+1)) (by omega)
    have hud : p ∣ u (j+1) := by rw [heq]; exact dvd_mul_left _ _
    have hc := Nat.dvd_gcd hud hvd
    rw [hs.ce.gcd_eq_one] at hc
    exact pp.not_dvd_one hc

lemma Slow.ratio (h : Slow u v) (i K L : ℕ) (hk : K*u i ≤ L*v i) :
    (3*K)*u (i+1) ≤ (2*L)*v (i+1) := by
  obtain ⟨n,g,hs⟩ := h.edge i
  have hu := (h.proper i).1
  have hn : 3 ≤ n := by
    have h1 := Nat.odd_iff.mp hs.on'
    have h2 := hs.eq
    have h3 := (h.proper i).2
    by_contra! hl
    rw [show n = 1 by omega, mul_one] at h2
    omega
  apply le_of_mul_le_mul_left _ (show 0 < u i by omega)
  calc
    _ = K*u i*3*u (i+1) := by ring
    _ ≤ L*v i*n*u (i+1) := by gcongr
    _ = L*(g*u (i+1))*v (i+1) := by
      rw [mul_assoc L (v i), hs.eq']; ring
    _ ≤ L*(2*u i)*v (i+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left L hs.gap.le)
    _ = _ := by ring

lemma Slow.square (h : Slow u v) (i k : ℕ) (hk : 2*k*u i ≤ v i) :
    2*(k*k)*u (i+1) ≤ v (i+1) := by
  obtain ⟨n,g,hs⟩ := h.edge i
  have hu := (h.proper i).1
  have hn : 2*k ≤ n := by
    apply le_of_mul_le_mul_right _ (show 0 < u i by omega)
    rw [Nat.mul_comm n, hs.eq]
    omega
  apply le_of_mul_le_mul_left _ (show 0 < 2*u i by omega)
  calc
    _ = (2*k*u i)*(2*k)*u (i+1) := by ring
    _ ≤ v i*n*u (i+1) := by gcongr
    _ = g*u (i+1)*v (i+1) := by rw [hs.eq']; ring
    _ ≤ _ := Nat.mul_le_mul_right _ hs.gap.le

/-- Once the reciprocal is at least 4, each step squares half the reciprocal
as a lower bound for half the next reciprocal. -/
lemma Slow.growth (h : Slow u v) (i : ℕ) :
    2*2^(2^i)*u (4+i) ≤ v (4+i) := by
  induction i with
  | zero =>
    have h₀ := h.ratio 0 1 1 (by simpa using (h.proper 0).2.le)
    have h₁ := h.ratio 1 _ _ h₀
    have h₂ := h.ratio 2 _ _ h₁
    have h₃ := h.ratio 3 _ _ h₂
    norm_num at h₃ ⊢
    omega
  | succ i ih =>
    rw [← Nat.add_assoc, pow_succ 2 i, mul_two, pow_add]
    exact h.square _ _ ih

/-- Otherwise every prime power in v i is at most twice u i, so v i divides
(2*u i)!. This is incompatible with double exponential growth. -/
theorem Slow.bounded (h : Slow u v) : ∃ B, ∀ᶠ j in atTop, u j < B := by
  let t := u 4 + 16
  have hpow : ∀ n : ℕ, 16 ≤ n → 16*n*n < 2^n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ]; nlinarith
  have hu : ∀ k, u (4+k) ≤ u 4+k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc]
      exact (h.up (4+k)).trans (Nat.succ_le_succ ih)
  let i := 4+t
  have hu' : 2*u i ≤ 4*t := by have := hu t; unfold i; unfold t at *; omega
  have hg : (2*u i).factorial < v i := by
    calc
      _ ≤ (2*u i)^(2*u i) := Nat.factorial_le_pow _
      _ ≤ (2^(2*u i))^(2*u i) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2^((2*u i)*(2*u i)) := (pow_mul _ _ _).symm
      _ < 2^(2^t) := by
        apply Nat.pow_lt_pow_right (by decide : 1 < 2)
        have he := hpow t (by unfold t; omega)
        nlinarith [Nat.mul_le_mul hu' hu']
      _ ≤ 2*2^(2^t)*u i := by
        have hp := (h.proper i).1
        exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
          (Nat.le_mul_of_pos_right _ (by omega))
      _ ≤ v i := h.growth t
  have hv : ¬ v i ∣ (2*u i).factorial :=
    fun hd => (not_le.mpr hg) (Nat.le_of_dvd (Nat.factorial_pos _) hd)
  rw [← Nat.factorization_prime_le_iff_dvd (Nat.zero_lt_of_lt (h.proper i).2).ne'
      (Nat.factorial_pos _).ne'] at hv
  push Not at hv
  obtain ⟨p,pp,hp⟩ := hv
  have high : 2*u i < p^(v i).factorization p := by
    by_contra! he
    have hh := Nat.dvd_factorial (pow_pos pp.pos _) he
    exact hp.not_ge ((pp.pow_dvd_iff_le_factorization (Nat.factorial_pos _).ne').mp hh)
  obtain ⟨B,hb⟩ := h.barrier i p pp high
  exact ⟨B,eventually_atTop.mpr ⟨i,hb⟩⟩

/-- With increases of at most one, the reduced numerators stay bounded
even when arbitrarily large downward jumps are allowed. -/
theorem bounded_of_unit_rises {x : ℚ} (hx : x ∈ Set.Ioo 0 1) (hx_den : Odd x.den)
    {T : ℕ} (hh : ∀ i ≥ T, U x (i+1) ≤ U x i + 1) :
    ∃ B, ∀ᶠ i in atTop, U x i < B := by
  by_cases h : (greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0)
  · refine ⟨1, ?_⟩
    filter_upwards [h] with i hi
    simp [U, num, hi]
  let L := max 6 T
  let v' := fun i => (rem {n | Odd n} x (L+i)).den
  have ht : ∀ i, Clear {n | Odd n} x (L+i) 2 := fun i => ready_inf hx hx_den h
    ((le_max_left _ _).trans (Nat.le_add_right _ _))
  have hs : Slow (fun i => U x (L+i)) v' := by
    refine ⟨fun i => ⟨?_,(tail_info (ht i)).2.1⟩,fun i =>
      hh (L+i) ((le_max_right _ _).trans (Nat.le_add_right _ _)),
      fun i => (tail_info (ht i)).2.2⟩
    obtain ⟨B,y,hb,fb,he⟩ := ht i
    have hm := he 0
    rw [Nat.add_zero, hb.sub_eq] at hm
    change 2 ≤ num (rem _ _ _)
    rw [hm]
    exact hb.next.two (hb.move fb).1
  obtain ⟨B,hB⟩ := hs.bounded
  obtain ⟨i,hi⟩ := eventually_atTop.mp hB
  refine ⟨B, eventually_atTop.mpr ⟨L+i, ?_⟩⟩
  intro j hj
  rw [← Nat.add_sub_of_le (show L ≤ j by omega)]
  exact hi _ (by omega)

/-- An eventually nondecreasing sequence of reduced numerators with bounded
increments is incompatible with an infinite run. -/
theorem terminates_of_monotone_tail {x : ℚ} (hx : x ∈ Set.Ioo 0 1) (hx_den : Odd x.den)
    {K T : ℕ} (hh : ∀ i ≥ T, U x i ≤ U x (i+1) ∧ U x (i+1) ≤ U x i + K) :
    greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0 := by
  by_contra h
  have hu := bounded_of_limits hx hx_den (K := K) (R := 1) (T := T)
    (fun i hi => (hh i hi).2) (fun i hi => by simpa using (hh i hi).1)
  obtain ⟨B,hB⟩ := hu
  obtain ⟨J,hJ⟩ := eventually_atTop.mp hB
  let L := J+T+6
  have hlow (i : ℕ) : i ≤ U x (L+i) := by
    induction i with
    | zero => omega
    | succ i ih =>
      have ha := (hh (L+i) (by unfold L; omega)).1
      obtain ⟨_,_,n,g,hs⟩ := tail_info (ready_inf hx hx_den h (show 6 ≤ L+i by unfold L; omega))
      have he := congrArg (· % 2) hs.eq
      rw [Nat.add_mod, Nat.mul_mod, Nat.odd_iff.mp hs.on', Nat.odd_iff.mp hs.ob,
        Nat.mul_mod g, Nat.odd_iff.mp hs.odd.1] at he
      rw [← Nat.add_assoc]
      omega
  exact (hJ (L+B) (by unfold L; omega)).not_ge (hlow B)

section Computation
set_option maxHeartbeats 0

/-- Finite residue calculation, split to bound peak memory during kernel checking. -/
private theorem bound0 : blocked 17 0 start = true := by decide +kernel
private theorem bound1 : blocked 17 1 start = true := by decide +kernel
private theorem bound2 : blocked 17 2 start = true := by decide +kernel
private theorem bound3 : blocked 17 3 start = true := by decide +kernel
private theorem bound4 : blocked 17 4 start = true := by decide +kernel
private theorem bound5 : blocked 17 5 start = true := by decide +kernel
private theorem bound6 : blocked 17 6 start = true := by decide +kernel
private theorem bound7 : blocked 17 7 start = true := by decide +kernel
private theorem bound8 : blocked 17 8 start = true := by decide +kernel
private theorem bound9 : blocked 17 9 start = true := by decide +kernel
private theorem bound10 : blocked 17 10 start = true := by decide +kernel
private theorem bound11 : blocked 17 11 start = true := by decide +kernel
private theorem bound12 : blocked 17 12 start = true := by decide +kernel
private theorem bound13 : blocked 17 13 start = true := by decide +kernel
private theorem bound14 : blocked 17 14 start = true := by decide +kernel
private theorem bound15 : blocked 17 15 start = true := by decide +kernel

theorem seventeen (ha : a < 16) : blocked 17 a start = true := by
  interval_cases a
  · exact bound0
  · exact bound1
  · exact bound2
  · exact bound3
  · exact bound4
  · exact bound5
  · exact bound6
  · exact bound7
  · exact bound8
  · exact bound9
  · exact bound10
  · exact bound11
  · exact bound12
  · exact bound13
  · exact bound14
  · exact bound15

end Computation

/-- If all 18 reduced numerators in the window are below 16, the next
remainder and every subsequent one vanish. Index k refers to subtraction k+1. -/
theorem window_deadline {x : ℚ} (hx : x ∈ Set.Ioo 0 1) (hx_den : Odd x.den)
    {k : ℕ} (hk : 6 ≤ k)
    (hw : ∀ j < 18, (greedyUnitFractionRem {n | Odd n} x (k+j)).num.natAbs < 16) :
    ∀ t ≥ k+18, greedyUnitFractionRem {n | Odd n} x t = 0 := by
  intro t ht
  by_contra h
  obtain ⟨B,y,hb,fb,he⟩ := ready hx hx_den (k := 18) ⟨t,ht,h⟩ hk
  change ∀ j < 18, num (rem {n | Odd n} x (k+j)) < 16 at hw
  simp only [he] at hw
  have hn := hw 0 (by decide)
  rw [hb.sub_eq] at hn
  refine hb.next.escape (hb.move fb).1 (initial _) (seventeen hn) hn ?_
  intro i hi
  rw [← rem_succ hb.pos]
  exact hw (i+1) (by omega)

theorem terminates_of_window {x : ℚ} (hx : x ∈ Set.Ioo 0 1) (hx_den : Odd x.den)
    (hw : ∃ k ≥ 6, ∀ j < 18, (greedyUnitFractionRem {n | Odd n} x (k+j)).num.natAbs < 16) :
    greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0 := by
  obtain ⟨k,hk,hw⟩ := hw
  exact eventually_atTop.mpr ⟨k+18,window_deadline hx hx_den hk hw⟩

theorem frequent {x : ℚ} (hx : x ∈ Set.Ioo 0 1) (hx_den : Odd x.den)
    (h : ¬ (greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0)) :
    ∀ k ≥ 6, ∃ j < 18, 16 ≤ (greedyUnitFractionRem {n | Odd n} x (k+j)).num.natAbs := by
  intro k hk
  by_contra! h0
  exact h (terminates_of_window hx hx_den ⟨k,hk,h0⟩)

/- Optimality of 16 as a threshold for windows of fixed length.
Each row describes a reduced fraction a/(r + h*t). On t = j + m*s the
step uses n + 572*s and enters the next row with parameter F s.
The finite lifting argument uses the secant method of prior-note/lean/Lifting.lean. -/

namespace Threshold

structure Row where
  a : ℕ
  r : ℕ
  h : ℕ
  j : ℕ
  m : ℕ
  n : ℕ
  k : ℕ
  l : ℕ
  d : ℕ

def row : Fin 8 → Row
  | 0 => ⟨8,277,1144,3,4,465,3015,7429,4576⟩
  | 1 => ⟨11,105,572,1,11,63,37,685,3146⟩
  | 2 => ⟨16,323,1144,4,8,307,2629,9811,9152⟩
  | 3 => ⟨13,205,572,4,13,193,420,2501,3718⟩
  | 4 => ⟨16,669,1144,3,8,257,1842,8213,9152⟩
  | 5 => ⟨11,333,572,9,11,499,2390,5485,3146⟩
  | 6 => ⟨8,859,1144,2,4,395,2173,6307,4576⟩
  | 7 => ⟨13,109,572,2,13,97,106,1257,3718⟩

def den (i : Fin 8) (t : ℕ) := (row i).r + (row i).h*t
noncomputable def val (i : Fin 8) (t : ℕ) : ℚ := (row i).a / (den i t : ℚ)
def input (i : Fin 8) (s : ℕ) := (row i).j + (row i).m*s
def F (i : Fin 8) (s : ℕ) := (row i).k + (row i).l*s + (row i).d*s^2
def unit (i : Fin 8) (s : ℕ) := (row i).n + 572*s

lemma data_ok (i : Fin 8) :
    8 ≤ (row i).a ∧ (row i).a ≤ 16 ∧ 100 ≤ (row i).r ∧
    (row i).r % 2 = 1 ∧ (row i).h % 2 = 0 ∧
    (row i).r.Coprime (row i).h ∧ (row i).a ∣ (row i).h^2 ∧
    (row i).j < (row i).m ∧ (row i).m ∣ 1144 ∧
    Nat.Coprime 286 (row i).l ∧ 286 ∣ (row i).d ∧
    3 ≤ (row i).n ∧ (row i).n % 2 = 1 ∧ (row (i+1)).a < 2*(row i).a := by
  fin_cases i <;> decide +kernel

lemma den_ok (i : Fin 8) (t : ℕ) :
    100 ≤ den i t ∧ Odd (den i t) ∧ (row i).a.Coprime (den i t) := by
  obtain ⟨_,_,hr,ho,he,hc,hd,_⟩ := data_ok i
  unfold den
  refine ⟨by omega, Nat.odd_iff.mpr ?_, ?_⟩
  · rw [Nat.add_mod, Nat.mul_mod, ho, he]
    simp
  · apply Nat.Coprime.of_dvd_left hd
    exact ((Nat.coprime_add_mul_left_left _ _ _).mpr hc).symm.pow_left 2

lemma as_rat (i : Fin 8) (t : ℕ) :
    0 < val i t ∧ val i t < 1 ∧ Odd (val i t).den ∧ num (val i t) = (row i).a := by
  obtain ⟨ha,hb,_⟩ := data_ok i
  obtain ⟨hd,ho,hc⟩ := den_ok i t
  have he : 0 < den i t := by omega
  have hp : 0 < (row i).a := by omega
  unfold val num
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rw [div_lt_one (by positivity : (0:ℚ) < den i t)]
    exact_mod_cast (by omega : (row i).a < den i t)
  · apply ho.of_dvd_nat
    have hh := Rat.den_dvd ((row i).a : ℤ) (den i t : ℤ)
    rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast] at hh
    exact_mod_cast hh
  · have h₁ := Rat.num_div_eq_of_coprime (a := ((row i).a : ℤ)) (b := (den i t : ℤ))
      (by omega) (by simpa using hc)
    simpa using congrArg Int.natAbs h₁

lemma laws (i : Fin 8) (s : ℕ) :
    (row i).a * unit i s = den i (input i s) + (row (i+1)).a ∧
    den (i+1) (F i s) = den i (input i s) * unit i s := by
  fin_cases i <;> norm_num [unit, input, den, F, row, Fin.add_def] <;>
    constructor <;> ring

lemma onto (i : Fin 8) (w k : ℕ) :
    ∃ u : ℕ, F i u ≡ w [MOD 1144^k] := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hl,hd,_⟩ := data_ok i
  have hm : 0 < 1144^k := by positivity
  let f : Fin (1144^k) → Fin (1144^k) :=
    fun t => ⟨F i t.val % (1144^k), Nat.mod_lt _ hm⟩
  have inj : Function.Injective f := by
    intro x y hxy
    have he : F i x.val ≡ F i y.val [MOD 1144^k] := congrArg Fin.val hxy
    let S := (row i).l + (row i).d*(x.val+y.val)
    have hs : Nat.Coprime 286 S :=
      (Nat.coprime_add_iff_left (dvd_mul_of_dvd_left hd _)).mpr hl
    have hs' : Nat.Coprime 1144 S :=
      Nat.Coprime.of_dvd_left (by decide : 1144 ∣ 286^3) (hs.pow_left 3)
    have hsx : F i x.val + y.val*S ≡ F i y.val + x.val*S [MOD 1144^k] := by
      have eq : F i x.val + y.val*S = F i y.val + x.val*S := by unfold F S; ring
      rw [eq]
    have hh := (he.add_left_cancel hsx).cancel_right_of_coprime (hs'.pow_left k).gcd_eq_one
    exact Fin.ext (hh.symm.eq_of_lt_of_lt x.isLt y.isLt)
  obtain ⟨z,hz⟩ := Finite.surjective_of_injective inj ⟨w % (1144^k), Nat.mod_lt _ hm⟩
  exact ⟨z.val, congrArg Fin.val hz⟩

lemma preimage (i : Fin 8) (k w : ℕ) :
    ∃ z : ℕ, ∀ t : ℕ, t ≡ z [MOD 1144^(k+1)] →
      ∃ s, t = input i s ∧ F i s ≡ w [MOD 1144^k] := by
  obtain ⟨u,hu⟩ := onto i w k
  obtain ⟨_,_,_,_,_,_,_,hj,hd,_⟩ := data_ok i
  refine ⟨input i u, fun t ht => ?_⟩
  rw [pow_succ'] at ht
  have hm : t ≡ (row i).j + (row i).m*u [MOD (row i).m * 1144^k] :=
    ht.of_dvd (mul_dvd_mul hd (dvd_refl _))
  have hn : t ≡ (row i).j [MOD (row i).m] :=
    (hm.of_mul_right _).trans (by simp [Nat.ModEq])
  let s := t / (row i).m
  have he : t = (row i).j + (row i).m*s := by
    have hh : t % (row i).m = (row i).j := Eq.trans hn (Nat.mod_eq_of_lt hj)
    rw [← hh]
    exact (Nat.mod_add_div _ _).symm
  rw [he] at hm
  have hs : s ≡ u [MOD 1144^k] :=
    Nat.ModEq.mul_left_cancel' (Nat.zero_lt_of_lt hj).ne' (hm.add_left_cancel' _)
  exact ⟨s,he,(((hs.mul_left (row i).l).add_left (row i).k).add
    ((hs.pow 2).mul_left (row i).d)).trans hu⟩

def Available (A : Set ℕ) (x : ℚ) : Prop :=
  (∀ n ∈ A, Odd n) ∧ ∀ k : ℕ, Odd k → 1/x ≤ k → k ∈ A

lemma eligible (i : Fin 8) (t k : ℕ) :
    1/val i t ≤ k ↔ den i t ≤ (row i).a*k := by
  have ha : 0 < (row i).a := by have := (data_ok i).1; omega
  rw [val, one_div_div, div_le_iff₀' (by positivity : (0:ℚ) < (row i).a)]
  norm_cast

lemma act (i : Fin 8) (s : ℕ) (ha : Available A (val i (input i s))) :
    pick A (val i (input i s)) = unit i s ∧
    val i (input i s) - 1/(unit i s) = val (i+1) (F i s) ∧
    Available (A \ {unit i s}) (val (i+1) (F i s)) := by
  obtain ⟨h₁,h₂⟩ := laws i s
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hn,ho,hg⟩ := data_ok i
  have hp : 0 < unit i s := by unfold unit; omega
  have hb : 0 < den i (input i s) := lt_of_lt_of_le (by decide) (den_ok i _).1
  have hn' : Odd (unit i s) := by rw [Nat.odd_iff]; unfold unit; omega
  have he := (eligible i (input i s) (unit i s)).mpr (by omega)
  refine ⟨?_,?_,fun k hk => ha.1 _ hk.1,?_⟩
  · apply IsLeast.csInf_eq
    refine ⟨⟨ha.2 _ hn' he, he⟩, ?_⟩
    rintro k ⟨hk,hf⟩
    have hk' := Nat.odd_iff.mp (ha.1 _ hk)
    have hfit := (eligible i _ k).mp hf
    by_contra! hl
    have hn₂ := Nat.odd_iff.mp hn'
    have hlow := Nat.mul_le_mul_left (row i).a (show k+2 ≤ unit i s by omega)
    rw [Nat.mul_add, Nat.mul_comm _ 2] at hlow
    omega
  · have hr : ((row i).a : ℚ)*unit i s = (den i (input i s) : ℚ)+(row (i+1)).a := by
      exact_mod_cast h₁
    rw [val, val, h₂, Nat.cast_mul]
    field_simp
    linarith
  · intro k hk hf
    have hh := (eligible (i+1) _ k).mp hf
    have hs := (den_ok i (input i s)).1
    have hu := (data_ok (i+1)).2.1
    have hs' := Nat.mul_lt_mul_of_pos_right (show (row (i+1)).a < den i (input i s) by omega) hp
    rw [h₂] at hh
    have hlt : unit i s < k := Nat.lt_of_mul_lt_mul_left (hs'.trans_le hh)
    exact ⟨ha.2 k hk (he.trans (by exact_mod_cast hlt.le)), ne_of_gt hlt⟩

def phase : ℕ → Fin 8 → Fin 8
  | 0,i => i+1
  | j+1,i => phase j (i+1)

lemma realize (k : ℕ) (i : Fin 8) :
    ∃ z : ℕ, ∀ t, t ≡ z [MOD 1144^k] → ∀ A, Available A (val i t) →
      ∀ j < k, num (rem A (val i t) j) = (row (phase j i)).a := by
  induction k generalizing i with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨w,hw⟩ := ih (i+1)
    obtain ⟨z,hz⟩ := preimage i k w
    refine ⟨z,fun t ht A h => ?_⟩
    obtain ⟨s,rfl,hs⟩ := hz t ht
    obtain ⟨hp,he,hA⟩ := act i s h
    have hv := (as_rat i (input i s)).1
    rintro (_|j) hj
    · have eq : rem A (val i (input i s)) 0 =
          val i (input i s) - 1/pick A (val i (input i s)) := by
        rw [rem, greedyUnitFractionRem, if_neg (not_le.mpr hv)]
        rfl
      rw [eq, hp, he, (as_rat _ _).2.2.2]
      rfl
    · rw [rem_succ hv, hp, he, hw _ hs _ hA j (by omega), phase]

end Threshold

/-- There is no fixed window length forcing a visit to 17 or more, even if
the window must stay positive. The starting rational may depend on L. -/
theorem arbitrarily_long_at_sixteen (L : ℕ) :
    ∃ x : ℚ, x ∈ Set.Ioo 0 1 ∧ Odd x.den ∧
      ∀ j < L, (greedyUnitFractionRem {n | Odd n} x j).num.natAbs ∈ Set.Icc 8 16 := by
  obtain ⟨t,ht⟩ := Threshold.realize L 0
  obtain ⟨hx,hx',hd,_⟩ := Threshold.as_rat 0 t
  refine ⟨_,⟨hx,hx'⟩,hd,fun j hj => ?_⟩
  change num (rem _ _ _) ∈ _
  rw [ht t (Nat.ModEq.refl _) {n | Odd n} ⟨fun _ h => h,fun _ h _ => h⟩ _ hj]
  exact ⟨(Threshold.data_ok _).1,(Threshold.data_ok _).2.1⟩


/-- The exact cutoff for forcing zero at the next subtraction from a block
of uniformly bounded numerators, with a block length independent of x. -/
theorem window_cutoff (B : ℕ) :
    (∃ L : ℕ, ∀ x : ℚ, x ∈ Set.Ioo 0 1 → Odd x.den →
      ∀ k ≥ 6, (∀ j < L, (greedyUnitFractionRem {n | Odd n} x (k+j)).num.natAbs ≤ B) →
        greedyUnitFractionRem {n | Odd n} x (k+L) = 0) ↔ B ≤ 15 := by
  constructor
  · rintro ⟨L,hL⟩
    by_contra! hb
    obtain ⟨x,hx,ho,hp⟩ := arbitrarily_long_at_sixteen (6+L+1)
    have hz := hL x hx ho 6 le_rfl (fun j hj => (hp (6+j) (by omega)).2.trans hb)
    have hh := (hp (6+L) (by omega)).1
    rw [hz] at hh
    norm_num at hh
  · intro hb
    refine ⟨18,fun x hx ho k hk hw => window_deadline hx ho hk ?_ _ le_rfl⟩
    exact fun j hj => lt_of_le_of_lt ((hw j hj).trans hb) (by decide)

end OMA.OddGreedy

#check type_of% @Erdos282.erdos_282
#print axioms OMA.OddGreedy.window_cutoff
#print axioms OMA.OddGreedy.window_deadline
#print axioms OMA.OddGreedy.frequent
#print axioms OMA.OddGreedy.terminates_of_window
#print axioms OMA.OddGreedy.arbitrarily_long_at_sixteen
#print axioms OMA.OddGreedy.bounded_of_limits
#print axioms OMA.OddGreedy.bounded_of_bounded_differences
#print axioms OMA.OddGreedy.bounded_of_unit_rises
#print axioms OMA.OddGreedy.terminates_of_monotone_tail
