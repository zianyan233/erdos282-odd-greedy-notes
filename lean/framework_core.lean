import FormalConjectures.ErdosProblems.«282»

/-!
# Secant divisibility and aperiodic residue streams in odd greedy dynamics

Given two integer trajectories following the same symbols, products of
denominators and secants force a congruence at their starting points. The
second trajectory can be a time shift of the first. In the eight-phase
word at bound sixteen, even a single ultimately periodic stream of
specified local residues is an obstruction to an infinite integer orbit.

This is a theorem on the step equations. No claim is made that every
orbit of the upstream function enters this word or is periodic.
-/

open Finset

namespace OddGreedy.Secants

variable {u r b c : ℕ → ℕ} {p n : ℕ}

/-- For odd greedy, take uᵢ = aᵢgᵢ and rᵢ = gᵢaᵢ₊₁. -/
def Follows (u r b : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ i < n, u i * b (i+1) = b i * (b i + r i)

def sec (b c r : ℕ → ℕ) (i : ℕ) := b i + c i + r i

/-- The quotient by d has no factors in common with p. -/
def Exact (p d x : ℕ) : Prop := ∃ y, x = d * y ∧ p.Coprime y

lemma transfer {x y x' y' a t : ℕ} (hx : a*x' = x*(x+t)) (hy : a*y' = y*(y+t)) :
    a * (y' - x') = (x + y + t) * (y - x) := by
  rw [Nat.mul_sub, hx, hy, Nat.mul_sub, ← Nat.add_sub_add_right _ (x*y)]
  congr 1 <;> ring

/-- Secants telescope on any shared finite itinerary, with arbitrary
integer symbols. Subtraction is natural subtraction throughout. -/
theorem secant_product (hb : Follows u r b n) (hc : Follows u r c n) :
    (∏ i ∈ range n, u i) * (c n - b n) =
    (∏ i ∈ range n, sec b c r i) * (c 0 - b 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : u n * (c (n+1) - b (n+1)) = sec b c r n * (c n - b n) :=
      transfer (hb _ (by omega)) (hc _ (by omega))
    rw [prod_range_succ, prod_range_succ, mul_assoc, he, mul_left_comm,
      ih (fun i hi => hb i (by omega)) (fun i hi => hc i (by omega))]
    ring

/-- The secant cost L may be shared across different steps. -/
theorem separation {D L : ℕ} (hb : Follows u r b n) (hc : Follows u r c n)
    (hL : 0 < L) (hu : L * p^D ∣ ∏ i ∈ range n, u i)
    (hs : Exact p L (∏ i ∈ range n, sec b c r i)) : p^D ∣ c 0 - b 0 := by
  obtain ⟨s, hs, hp⟩ := hs
  have h := dvd_mul_of_dvd_left hu (c n - b n)
  rw [secant_product hb hc, hs, mul_assoc] at h
  exact (hp.pow_left D).dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hL h)

lemma Exact.prod {d x : ℕ → ℕ} (he : ∀ i < n, Exact p (d i) (x i)) :
    Exact p (∏ i ∈ range n, d i) (∏ i ∈ range n, x i) := by
  induction n with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨a,h₁,h₂⟩ := ih (fun i hi => he _ (by omega))
    obtain ⟨b,h₃,h₄⟩ := he n (by omega)
    rw [prod_range_succ, prod_range_succ, h₁, h₃]
    exact ⟨a*b, by ring, h₂.mul_right h₄⟩

namespace Sixteen

def a (i : ℕ) : ℕ :=
  match i % 8 with
  | 0 => 8
  | 1 => 11
  | 2 => 16
  | 3 => 13
  | 4 => 16
  | 5 => 11
  | 6 => 8
  | _ => 13

def gap (i : ℕ) := a (i+1)

def cost (i : ℕ) : ℕ := if i%2 = 0 then 1 else 2

lemma a_shift (k i : ℕ) : a (8*k+i) = a i := by
  unfold a
  rw [show (8*k+i)%8 = i%8 by omega]

lemma cost_shift (k i : ℕ) : cost (8*k+i) = cost i := by
  unfold cost
  rw [show (8*k+i)%2 = i%2 by omega]

lemma period_product {f : ℕ → ℕ} (hf : ∀ k i, f (8*k+i) = f i) (k : ℕ) :
    (∏ i ∈ range (8*k), f i) = (∏ i ∈ range 8, f i)^k := by
  induction k with
  | zero => simp
  | succ k ih => simp only [Nat.mul_succ, prod_range_add, ih, hf, pow_succ]

lemma a_product (k : ℕ) :
    (∏ i ∈ range (8*k), a i) = (2^14 * 11^2 * 13^2)^k := by
  rw [period_product a_shift]
  congr 1

lemma cost_product (k : ℕ) : (∏ i ∈ range (8*k), cost i) = 16^k := by
  rw [period_product cost_shift]
  congr 1

lemma gap_parity (i : ℕ) :
    (i%2 = 0 → gap i % 2 = 1) ∧ (i%2 = 1 → gap i % 4 = 0) := by
  have h : ∀ j < 8, (j%2 = 0 → a (j+1) % 2 = 1) ∧ (j%2 = 1 → a (j+1) % 4 = 0) := by
    intro j hj
    interval_cases j <;> decide
  have hm := h (i%8) (by omega)
  unfold gap
  rw [show (i%8)%2 = i%2 by omega, show a (i%8+1) = a (i+1) by
    unfold a
    rw [show (i%8+1)%8 = (i+1)%8 by omega]] at hm
  exact hm

lemma two_cost (i : ℕ) (hb : Odd (b i)) (hc : Odd (c i))
    (hs : Odd i → b i % 4 = c i % 4) : Exact 2 (cost i) (sec b c gap i) := by
  have h := gap_parity i
  rw [Nat.odd_iff] at hb hc hs
  unfold cost sec
  split
  · exact ⟨_, (one_mul _).symm, Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))⟩
  · refine ⟨(b i + c i + gap i)/2, by omega, Nat.coprime_two_left.mpr ?_⟩
    rw [Nat.odd_iff]
    omega

/-- Each aligned eight-step comparison costs four powers of 2 and
contributes fourteen from denominators. Only odd phases need alignment. -/
theorem two_separation {k : ℕ} (hb : Follows a gap b (8*k)) (hc : Follows a gap c (8*k))
    (hob : ∀ i < 8*k, Odd (b i)) (hoc : ∀ i < 8*k, Odd (c i))
    (hs : ∀ i < 8*k, Odd i → b i % 4 = c i % 4) : 2^(10*k) ∣ c 0 - b 0 := by
  refine separation (L := 16^k) hb hc (by positivity) ?_ ?_
  · rw [a_product, pow_mul, ← mul_pow]
    exact pow_dvd_pow_of_dvd (by decide) k
  · rw [← cost_product]
    exact Exact.prod fun i hi => two_cost _ (hob i hi) (hoc i hi) (hs i hi)

/-- Every sufficiently late repetition of the residue stream at odd
phases would give two distinct starting points at distance divisible by
arbitrarily high powers of 2. -/
theorem two_aperiodic
    (hb : ∀ i, a i * b (i+1) = b i * (b i + gap i))
    (hob : ∀ i, Odd (b i)) (hmono : StrictMono b) (N m : ℕ) (hm : 0 < m) :
    ∃ i ≥ N, Odd i ∧ b i % 4 ≠ b (i+8*m) % 4 := by
  by_contra! h
  let x (i : ℕ) := b (8*N+i)
  let y (i : ℕ) := b (8*N+i+8*m)
  have hxy : x 0 < y 0 := hmono (by omega)
  let k := y 0 - x 0
  have hx : Follows a gap x (8*k) := by
    intro i _
    unfold x gap
    simpa only [gap, Nat.add_assoc, a_shift] using hb (8*N+i)
  have hy : Follows a gap y (8*k) := by
    intro i _
    unfold y gap
    rw [show 8*N+i+8*m = 8*(N+m)+i by ring,
      show 8*N+(i+1)+8*m = 8*(N+m)+(i+1) by ring]
    simpa only [gap, Nat.add_assoc, a_shift] using hb (8*(N+m)+i)
  have hpow : 2^(10*k) ∣ k := by
    refine two_separation hx hy (fun _ _ => hob _) (fun _ _ => hob _) ?_
    intro i _ hi
    exact h _ (by omega) (Nat.odd_iff.mpr (by rw [Nat.odd_iff] at hi; omega))
  have hbound : 2^(10*k) ≤ k := Nat.le_of_dvd (Nat.sub_pos_of_lt hxy) hpow
  rw [pow_mul] at hbound
  exact (Nat.lt_pow_self (by decide : 1 < 2^10)).not_ge hbound

/-- Cancellation-free integer dynamics along the word. The second
condition remembers that the chosen denominator is integral. -/
structure Orbit (b : ℕ → ℕ) : Prop where
  step : ∀ i, a i * b (i+1) = b i * (b i + gap i)
  div : ∀ i, a i ∣ b i + gap i

lemma Orbit.shift (hb : Orbit b) (k : ℕ) : Orbit (fun i => b (8*k+i)) := by
  constructor
  · intro i
    simpa only [gap, Nat.add_assoc, a_shift] using hb.step (8*k+i)
  · intro i
    simpa only [gap, Nat.add_assoc, a_shift] using hb.div (8*k+i)

lemma Orbit.follows (hb : Orbit b) (n : ℕ) : Follows a gap b n := fun i _ => hb.step i

lemma thirteen_phase (i : ℕ) : (13 ∣ a i) ↔ (i+1)%4 = 0 := by
  have h : ∀ j < 8, 13 ∣ a j ↔ (j+1)%4 = 0 := by
    intro j hj
    interval_cases j <;> decide
  have hm := h (i%8) (by omega)
  rw [show (i%8+1)%4 = (i+1)%4 by omega, show a (i%8) = a i by
    unfold a
    rw [Nat.mod_mod]] at hm
  exact hm

local notation "K" => ZMod 13
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- Check the next phase with 13-divisible leading coefficient. -/
def check13 : ℕ → ℕ → K → Bool
  | 0, i, x => if 13 ∣ a i then x + gap i == 0 else true
  | n+1, i, x => if 13 ∣ a i then x + gap i == 0
    else check13 n (i+1) (x * (x + gap i) / (a i : K))

lemma Orbit.check (hb : Orbit b) (n i : ℕ) : check13 n i (b i) = true := by
  have stop : 13 ∣ a i → (b i : K) + gap i = 0 := by
    intro hd
    rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
    exact hd.trans (hb.div i)
  induction n generalizing i with
  | zero =>
    rw [check13]
    split
    · exact beq_iff_eq.mpr (stop (by assumption))
    · rfl
  | succ n ih =>
    rw [check13]
    split
    · exact beq_iff_eq.mpr (stop (by assumption))
    · rename_i h
      have ha : (a i : K) ≠ 0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr h
      have he : (b i : K) * (b i + gap i) / (a i : K) = b (i+1) := by
        apply (div_eq_iff ha).mpr
        rw [← Nat.cast_add, ← Nat.cast_mul, ← hb.step, Nat.cast_mul, mul_comm]
      rw [he]
      apply ih
      intro hd
      rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
      exact hd.trans (hb.div _)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
lemma residue_table : ∀ i : Fin 8, ∀ x : K, check13 3 i x = true →
    (x + x + gap i ≠ 0) ∧ (i.val = 0 → x = 4 ∨ x = 11) ∧
    (i.val = 4 → x = 6 ∨ x = 9) := by
  decide +kernel

lemma Orbit.unit (hb : Orbit b) (i : ℕ) : (b i : K) + b i + gap i ≠ 0 := by
  have h₁ := (hb.shift (i/8)).check 3 (i%8)
  have h₂ := (residue_table ⟨i%8, by omega⟩ _ h₁).1
  have hgap : gap (i%8) = gap i := by
    unfold gap a
    rw [show (i%8+1)%8 = (i+1)%8 by omega]
  change (b (8*(i/8)+i%8) : K) + b (8*(i/8)+i%8) + gap (i%8) ≠ 0 at h₂
  rw [show 8*(i/8)+i%8 = i by omega, hgap] at h₂
  exact h₂

lemma thirteen_align (hb : Orbit b) (hc : Orbit c)
    (hs : ∀ i < n, i%4 = 0 → b i % 13 = c i % 13) :
    ∀ i < n, b i ≡ c i [MOD 13] := by
  intro i hi
  induction i with
  | zero => exact hs _ hi rfl
  | succ i ih =>
    by_cases h : (i+1)%4 = 0
    · exact hs _ hi h
    have hg : Nat.Coprime 13 (a i) :=
      (by decide : Nat.Prime 13).coprime_iff_not_dvd.mpr ((thirteen_phase _).not.mpr h)
    apply Nat.ModEq.cancel_left_of_coprime hg.gcd_eq_one
    rw [hb.step, hc.step]
    have hu := ih (by omega)
    exact hu.mul (hu.add_right _)

/-- Only the two choices following the 13-phases need to agree. -/
theorem thirteen_separation {k : ℕ} (hb : Orbit b) (hc : Orbit c)
    (hs : ∀ i < 8*k, i%4 = 0 → b i % 13 = c i % 13) : 13^(2*k) ∣ c 0 - b 0 := by
  refine separation (L := 1) (hb.follows (8*k)) (hc.follows (8*k)) (by decide) ?_ ?_
  · rw [one_mul, a_product, pow_mul]
    exact pow_dvd_pow_of_dvd (by decide) k
  · refine ⟨_, (one_mul _).symm, Nat.Coprime.prod_right ?_⟩
    intro i hi
    have he : (b i : K) = c i :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (thirteen_align hb hc hs i (mem_range.mp hi))
    rw [(by decide : Nat.Prime 13).coprime_iff_not_dvd, ← ZMod.natCast_eq_zero_iff]
    unfold sec
    rw [Nat.cast_add, Nat.cast_add, ← he]
    exact hb.unit _

/-- The 13-adic branch sequence also cannot eventually repeat. -/
theorem thirteen_aperiodic (hb : Orbit b) (hmono : StrictMono b) (N m : ℕ) (hm : 0 < m) :
    ∃ i ≥ N, i%4 = 0 ∧ b i % 13 ≠ b (i+8*m) % 13 := by
  by_contra! h
  let k := b (8*(N+m)+0) - b (8*N+0)
  have hpow : 13^(2*k) ∣ k := by
    refine thirteen_separation (hb.shift N) (hb.shift (N+m)) ?_
    intro i _ hi
    rw [show 8*(N+m)+i = 8*N+i+8*m by ring]
    exact h _ (by omega) (by omega)
  have hbound : 13^(2*k) ≤ k :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt (hmono (by omega))) hpow
  rw [pow_mul] at hbound
  exact (Nat.lt_pow_self (by decide : 1 < 13^2)).not_ge hbound
end Sixteen
end OddGreedy.Secants

#check type_of% @Erdos282.erdos_282
#print axioms OddGreedy.Secants.separation
#print axioms OddGreedy.Secants.Sixteen.two_separation
#print axioms OddGreedy.Secants.Sixteen.two_aperiodic
#print axioms OddGreedy.Secants.Sixteen.thirteen_separation
#print axioms OddGreedy.Secants.Sixteen.thirteen_aperiodic
