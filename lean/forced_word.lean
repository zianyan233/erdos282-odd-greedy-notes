import FormalConjectures.ErdosProblems.«282»

/-!
# Forced period at an eventual numerator ceiling of sixteen

Based on the reduction to positive steps, the upstream bridge, and the
residue filter in `../prior-odd.lean` by @zianyan233. Those supporting
lemmas are reproduced with attribution for standalone verification.
The table now allows 16. Instead of eliminating all paths, the kernel
checks that every surviving path follows a prescribed triple in its
interior. Sliding this certificate forces an entire infinite tail.
-/

open Filter Erdos282

namespace OddGreedy.Forced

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
  ((List.range 17).flatMap (fun c => (List.range 16).map (fun g => (c,g)))).filter fun v =>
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
  | 9 => [(2, 1), (2, 5), (2, 7), (4, 1), (8, 1), (10, 1), (14, 1), (16, 1)]
  | 10 => [(3, 1), (3, 3), (7, 1), (9, 1), (11, 1), (13, 1)]
  | 11 => [(2, 1), (2, 3), (2, 5), (2, 7), (2, 9), (4, 1), (4, 3), (4, 5), (6, 1), (6, 3), (8, 1), (10, 1), (12, 1), (14, 1), (16, 1)]
  | 12 => [(5, 1), (7, 1), (11, 1), (13, 1)]
  | 13 => [(2, 1), (2, 3), (2, 5), (2, 7), (2, 9), (2, 11), (4, 1), (4, 3), (4, 5), (6, 1), (6, 3), (8, 1), (8, 3), (10, 1), (12, 1), (14, 1), (16, 1)]
  | 14 => [(3, 1), (3, 3), (3, 5), (3, 9), (5, 1), (5, 3), (5, 5), (9, 1), (9, 3), (11, 1), (13, 1), (15, 1)]
  | 15 => [(2, 1), (2, 7), (2, 11), (2, 13), (4, 1), (4, 7), (8, 1), (14, 1), (16, 1)]
  | 16 => [(3, 1), (3, 3), (3, 5), (3, 7), (3, 9), (5, 1), (5, 3), (5, 5), (7, 1), (7, 3), (9, 1), (9, 3), (11, 1), (13, 1), (15, 1)]
  | _ => []

def canStart (a c g : ℕ) (w : ℕ × List ℕ) : Bool :=
  let d := w.1.gcd (2*a)
  d == 1 || w.2.any fun x => (x+g*c)%d == a%d


/-- The eight edges in the graph of consecutive pairs have distinct
sources. All other pairs are sent to the forbidden numerator 0. -/
def nextNum : ℕ → ℕ → ℕ
  | 8,11 => 16
  | 11,16 => 13
  | 16,13 => 16
  | 13,16 => 11
  | 16,11 => 8
  | 11,8 => 13
  | 8,13 => 8
  | 13,8 => 11
  | _,_ => 0

/-- Only paths violating the test with six steps left must die. -/
def checked : ℕ → ℕ → ℕ → Box → Bool
  | 0, _, _, _ => false
  | k+1, prev, a, W => (choices a).all fun v =>
    let U := W.map (advance a v.1 v.2)
    (k == 5 && nextNum prev a == v.1 && v.2 == 1) ||
    !(W.all (canStart a v.1 v.2)) || U.any (fun w => w.2.isEmpty) || checked k a v.1 U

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

lemma Step.option (h : Step a b c e n g) (ha : a < 17) (hc : 2 ≤ c) (hc' : c < 17) :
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

lemma options_eq_choices (h : a < 17) : options a = choices a := by
  have H : (List.range 17).all (fun i => options i == choices i) = true := by decide +kernel
  exact eq_of_beq (List.all_eq_true.mp H _ (List.mem_range.mpr h))

lemma Step.continueRun (h : Step a b c e n g) {W : Box} (hs : Supports W b)
    (ha : a < 17) (hc : 2 ≤ c) (hc' : c < 17) {k prev : ℕ}
    (hk : checked (k+1) prev a W = true) :
    (k = 5 ∧ nextNum prev a = c ∧ g = 1) ∨ checked k a c (W.map (advance a c g)) = true := by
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
  rw [checked] at hk
  have hop := List.all_eq_true.mp hk _ hm
  simp only [hw, Bool.not_true, Bool.or_false, Bool.or_eq_true, List.any_eq_true,
    List.isEmpty_iff, Bool.and_eq_true, beq_iff_eq] at hop
  rcases hop with (⟨⟨h₁,h₂⟩,h₃⟩|⟨w,hw',he⟩)|hs'
  · exact Or.inl ⟨h₁,h₂,h₃⟩
  · have hv := (h.transport hs w hw').2
    rw [he] at hv
    contradiction
  · exact Or.inr hs'

namespace Certificate

private theorem C0 : checked 19 0 0 start = true := by decide +kernel
private theorem C1 : checked 19 0 1 start = true := by decide +kernel
private theorem C2 : checked 19 0 2 start = true := by decide +kernel
private theorem C3 : checked 19 0 3 start = true := by decide +kernel
private theorem C4 : checked 19 0 4 start = true := by decide +kernel
private theorem C5 : checked 19 0 5 start = true := by decide +kernel
private theorem C6 : checked 19 0 6 start = true := by decide +kernel
private theorem C7 : checked 19 0 7 start = true := by decide +kernel
private theorem C8 : checked 19 0 8 start = true := by decide +kernel
private theorem C9 : checked 19 0 9 start = true := by decide +kernel
private theorem C10 : checked 19 0 10 start = true := by decide +kernel
private theorem C11 : checked 19 0 11 start = true := by decide +kernel
private theorem C12 : checked 19 0 12 start = true := by decide +kernel
private theorem C13 : checked 19 0 13 start = true := by decide +kernel
private theorem C14 : checked 19 0 14 start = true := by decide +kernel
private theorem C15 : checked 19 0 15 start = true := by decide +kernel
private theorem C16 : checked 19 0 16 start = true := by decide +kernel

theorem valid {a : ℕ} (ha : a < 17) : checked 19 0 a start = true := by
  interval_cases a
  · exact C0
  · exact C1
  · exact C2
  · exact C3
  · exact C4
  · exact C5
  · exact C6
  · exact C7
  · exact C8
  · exact C9
  · exact C10
  · exact C11
  · exact C12
  · exact C13
  · exact C14
  · exact C15
  · exact C16

end Certificate


/-- The state variables are the numerator, denominator, chosen odd integer
and cancellation respectively. -/
structure Run (u v d q : ℕ → ℕ) : Prop where
  lo : ∀ i, 2 ≤ u i
  hi : ∀ i, u i < 17
  proper : ∀ i, u i < v i
  step : ∀ i, Step (u i) (v i) (u (i+1)) (v (i+1)) (d i) (q i)

variable {u v d q : ℕ → ℕ}

lemma Run.hit (h : Run u v d q) {W : Box} {k t : ℕ} (hs : Supports W (v (t+1)))
    (hk : checked k (u t) (u (t+1)) W = true) :
    ∃ j, j + 6 = k ∧ nextNum (u (t+j)) (u (t+j+1)) = u (t+j+2) ∧ q (t+j+1) = 1 := by
  induction k generalizing t W with
  | zero => simp [checked] at hk
  | succ k ih =>
    have ht := h.step (t+1)
    rcases ht.continueRun hs (h.hi _) (h.lo _) (h.hi _) hk with ⟨rfl,h₁,h₂⟩|he
    · exact ⟨0, rfl, h₁, h₂⟩
    obtain ⟨j,hj,h₁,h₂⟩ := ih (ht.transport hs) he
    exact ⟨j+1, by omega, by rw [show t+(j+1) = t+1+j by omega]; exact h₁,
      by rw [show t+(j+1) = t+1+j by omega]; exact h₂⟩

lemma Run.rule (h : Run u v d q) (t : ℕ) :
    nextNum (u (t+13)) (u (t+14)) = u (t+15) ∧ q (t+14) = 1 := by
  have hh : checked 19 (u t) (u (t+1)) start = true := Certificate.valid (h.hi (t+1))
  obtain ⟨j,hj,he⟩ := h.hit (initial _) hh
  rw [show j = 13 by omega] at he
  exact he

def word (i : ℕ) : ℕ :=
  match i % 8 with
  | 0 => 8
  | 1 => 11
  | 2 => 16
  | 3 => 13
  | 4 => 16
  | 5 => 11
  | 6 => 8
  | _ => 13

lemma word_rule (i : ℕ) : nextNum (word i) (word (i+1)) = word (i+2) := by
  have he : ∀ j < 8, nextNum (word j) (word (j+1)) = word (j+2) := by
    intro j hj
    interval_cases j <;> decide
  have h := he (i%8) (by omega)
  unfold word at *
  rw [Nat.mod_mod, show (i%8+1)%8 = (i+1)%8 by omega,
    show (i%8+2)%8 = (i+2)%8 by omega] at h
  exact h

lemma pair_exists (a b : ℕ) (hp : 0 < nextNum a b) :
    ∃ j < 8, a = word j ∧ b = word (j+1) := by
  unfold nextNum at hp
  split at hp
  · exact ⟨0, by decide, by norm_num [word], by norm_num [word]⟩
  · exact ⟨1, by decide, by norm_num [word], by norm_num [word]⟩
  · exact ⟨2, by decide, by norm_num [word], by norm_num [word]⟩
  · exact ⟨3, by decide, by norm_num [word], by norm_num [word]⟩
  · exact ⟨4, by decide, by norm_num [word], by norm_num [word]⟩
  · exact ⟨5, by decide, by norm_num [word], by norm_num [word]⟩
  · exact ⟨6, by decide, by norm_num [word], by norm_num [word]⟩
  · exact ⟨7, by decide, by norm_num [word], by norm_num [word]⟩
  · omega

theorem Run.tail (h : Run u v d q) :
    ∃ t, 14 ≤ t ∧ t ≤ 22 ∧ ∀ i, u (t+i) = word i ∧ q (t+i) = 1 := by
  have pos : 0 < nextNum (u 14) (u 15) := by
    rw [show nextNum (u 14) (u 15) = u 16 from (h.rule 1).1]
    exact lt_of_lt_of_le (by decide) (h.lo _)
  obtain ⟨j,hj,h₁,h₂⟩ := pair_exists _ _ pos
  have pair : ∀ i, u (14+i) = word (j+i) ∧ u (14+i+1) = word (j+i+1) := by
    intro i
    induction i with
    | zero => exact ⟨h₁,h₂⟩
    | succ i ih =>
      have hx := (h.rule (1+i)).1
      rw [show 1+i+13 = 14+i by omega, show 1+i+14 = 14+i+1 by omega,
        show 1+i+15 = 14+i+2 by omega, ih.1, ih.2, word_rule] at hx
      exact ⟨ih.2, hx.symm⟩
  refine ⟨14+(8-j), by omega, by omega, ?_⟩
  intro i
  constructor
  · rw [Nat.add_assoc, (pair _).1]
    unfold word
    rw [show (j+(8-j+i))%8 = i%8 by omega]
  · have hx := (h.rule (8-j+i)).2
    rwa [show 8-j+i+14 = 14+(8-j)+i by omega] at hx

/-- Concrete conclusions for the denominator sequence. -/
structure Tail (u v : ℕ → ℕ) : Prop where
  cycle : ∀ i, u i = word i
  odd : ∀ i, Odd (v i)
  strict : StrictMono v
  law : ∀ i, word i * v (i+1) = v i * (v i + word (i+1))
  div : ∀ i, word i ∣ v i + word (i+1)

theorem Run.rigid (h : Run u v d q) :
    ∃ t, 14 ≤ t ∧ t ≤ 22 ∧ Tail (fun i => u (t+i)) (fun i => v (t+i)) := by
  obtain ⟨t,ht,hb,he⟩ := h.tail
  have hs : ∀ i, Step (word i) (v (t+i)) (word (i+1)) (v (t+(i+1))) (d (t+i)) 1 := by
    intro i
    have hx := h.step (t+i)
    rw [(he i).2] at hx
    rw [← (he i).1, ← (he (i+1)).1]
    exact hx
  refine ⟨t,ht,hb,fun i => (he i).1,fun i => (hs i).ob,?_,?_,?_⟩
  · apply strictMono_nat_of_lt_succ
    intro i
    have hl := h.proper (t+i)
    have hp : 0 < v (t+i) := by omega
    rw [(he i).1] at hl
    have hd : 1 < d (t+i) := by
      by_contra! hd
      have hh := Nat.mul_le_mul_left (word i) hd
      rw [(hs i).eq, Nat.mul_one] at hh
      omega
    have hn := (hs i).eq'
    rw [one_mul] at hn
    exact lt_of_lt_of_eq (by simpa using Nat.mul_lt_mul_of_pos_left hd hp) hn
  · intro i
    have h₁ := (hs i).eq
    have h₂ := (hs i).eq'
    rw [one_mul] at h₁ h₂
    rw [← h₁, ← h₂]
    ring
  · intro i
    have h₁ := (hs i).eq
    rw [one_mul] at h₁
    exact ⟨_,h₁.symm⟩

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

/-- A nonterminating orbit eventually bounded by 16 must enter the
specified eight-phase cycle without cancellation. The statement uses
the exact upstream recursion, including deletion of used denominators. -/
theorem forced_word {x : ℚ} (hx : x ∈ Set.Ioo 0 1) (hx_den : Odd x.den)
    (h : ¬ (greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0))
    {T : ℕ} (hT : ∀ i ≥ T, U x i ≤ 16) :
    ∃ s, max 6 T + 14 ≤ s ∧ s ≤ max 6 T + 22 ∧
        Tail (fun i => U x (s+i)) (fun i => V x (s+i)) := by
  let L := max 6 T
  have ht : ∀ i, 6 ≤ L+i := fun i => (le_max_left _ _).trans (Nat.le_add_right _ _)
  have hsteps : ∀ i, ∃ n g, Step (U x (L+i)) (V x (L+i))
      (U x (L+(i+1))) (V x (L+(i+1))) n g :=
    fun i => (tail_info (ready_inf hx hx_den h (ht i))).2.2
  choose d q hdq using hsteps
  have hr : Run (fun i => U x (L+i)) (fun i => V x (L+i)) d q :=
    ⟨fun i => two_inf hx hx_den h (ht i),
     fun i => Nat.lt_succ_of_le (hT _ ((le_max_right _ _).trans (Nat.le_add_right _ _))),
     fun i => (tail_info (ready_inf hx hx_den h (ht i))).2.1,hdq⟩
  obtain ⟨t,ht',hb,he⟩ := hr.rigid
  refine ⟨L+t, Nat.add_le_add_left ht' _, Nat.add_le_add_left hb _, ?_⟩
  simpa only [Nat.add_assoc] using he

end OddGreedy.Forced

#check type_of% @Erdos282.erdos_282
#print axioms OddGreedy.Forced.Certificate.valid
#print axioms OddGreedy.Forced.Run.tail
#print axioms OddGreedy.Forced.forced_word
