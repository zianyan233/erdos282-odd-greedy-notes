import FormalConjectures.ErdosProblems.«282»

/-!
# Integral returns outside the odd-greedy domain

For the eight prescribed numerators, the rational return map F admits
infinite strictly increasing integer orbits even with an odd seed prime to
11 and 13 and two initial reduced odd steps. The next formal choice is even.
-/

namespace OddGreedy.Integral

def A (i : ℕ) : ℕ :=
  match i % 8 with
  | 0 => 8
  | 1 => 11
  | 2 => 16
  | 3 => 13
  | 4 => 16
  | 5 => 11
  | 6 => 8
  | _ => 13

theorem A_period (j i : ℕ) : A (8*j+i) = A i := by
  unfold A
  rw [show (8*j+i)%8 = i%8 by omega]

lemma A_spec (i : ℕ) : 0 < A i ∧ A i ∣ 2288 := by
  have h : ∀ x : Fin 8, 0 < A x.val ∧ A x.val ∣ 2288 := by decide +kernel
  have h₁ := h ⟨i % 8, by omega⟩
  simpa only [A, Nat.mod_mod] using h₁

def step (a c : ℕ) (x : ℚ) : ℚ := x * (x + c) / a

def run (x : ℚ) : ℕ → ℚ
  | 0 => x
  | i+1 => step (A i) (A (i+1)) (run x i)

def F (x : ℚ) := run x 8

lemma run_shift (x : ℚ) (j i : ℕ) : run x (8*j+i) = run (run x (8*j)) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← Nat.add_assoc, run, ih, Nat.add_assoc, A_period, A_period, run]

theorem return_eq (x : ℚ) (j : ℕ) : F^[j] x = run x (8*j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Nat.mul_succ, run_shift]
    rfl

/-- The normalized ordinate strictly increases on every positive input. -/
lemma increasing (x : ℚ) (hx : 0 < x) :
    StrictMono (fun i => run x i / (A i : ℚ)) := by
  have pos : ∀ i, 0 < run x i := by
    intro i
    induction i with
    | zero => exact hx
    | succ i ih =>
      rw [run, step]
      have ha := (A_spec i).1
      positivity
  apply strictMono_nat_of_lt_succ
  intro i
  have ha := (A_spec i).1
  have hc := (A_spec (i+1)).1
  have ht := pos i
  rw [run, step]
  field_simp
  nlinarith [sq_pos_of_pos ht]

theorem strict_returns (x : ℚ) (hx : 0 < x) : StrictMono (fun j => F^[j] x) := by
  intro i j hij
  have h := increasing x hx (show 8*i < 8*j by omega)
  have hz (k : ℕ) : A (8*k) = 8 := A_period k 0
  dsimp only at h ⊢
  rw [hz, hz] at h
  rw [return_eq, return_eq]
  exact (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℚ) < (↑(8 : ℕ) : ℚ))).mp h

/-- A common multiple L of the ordinates A makes the moving lattices
A i * L * ℕ invariant. This step only requires divisibility by the next c. -/
theorem lattice {a c L t : ℕ} (ha : 0 < a) (hc : c ∣ L) :
    ∃ u : ℕ, step a c ((a : ℚ) * L * t) = (c : ℚ) * L * u := by
  obtain ⟨m,rfl⟩ := hc
  refine ⟨t+a*m*t^2,?_⟩
  unfold step
  push_cast
  field_simp
  ring

def b₀ (k : ℕ) := 3533 + 3221504*k
def d₀ (k : ℕ) := 443 + 402688*k
def b₁ (k : ℕ) := b₀ k * d₀ k
def d₁ (k : ℕ) := (b₁ k+16)/11
def b₂ (k : ℕ) := b₁ k * d₁ k

lemma first_eq (k : ℕ) : b₀ k + 11 = 8 * d₀ k := by
  unfold b₀ d₀
  omega

lemma first_mod (k : ℕ) : b₁ k ≡ 1565119 [MOD 402688] := by
  have h : b₀ k ≡ 3533 [MOD 402688] := by unfold b₀ Nat.ModEq; omega
  have e : d₀ k ≡ 443 [MOD 402688] := by unfold d₀ Nat.ModEq; omega
  exact h.mul e

lemma second_eq (k : ℕ) : b₁ k + 16 = 11 * d₁ k := by
  have h := first_mod k
  unfold Nat.ModEq at h
  unfold d₁
  omega

lemma second_mod (k : ℕ) : b₂ k ≡ 222692956915 [MOD 36608] := by
  have h : b₁ k ≡ 1565119 [MOD 36608] := (first_mod k).of_dvd (by decide)
  have e : d₁ k ≡ 142285 [MOD 36608] := by
    have g := first_mod k
    unfold Nat.ModEq at g
    unfold d₁ Nat.ModEq
    omega
  exact h.mul e

/-- The first two steps satisfy the odd-choice equation with the given
defect in (0,2a), odd denominator and reduced fractions at both ends.
The third proposed defect of 13 can only come from an even choice. -/
theorem legal_prefix (k : ℕ) :
    16 < b₀ k ∧ Nat.Coprime 286 (b₀ k) ∧
    Nat.Coprime 8 (b₀ k) ∧ Nat.Coprime 11 (b₁ k) ∧ Nat.Coprime 16 (b₂ k) ∧
    Odd (b₀ k) ∧ Odd (d₀ k) ∧ Odd (d₁ k) ∧
    b₀ k + 11 = 8*d₀ k ∧ b₁ k = b₀ k*d₀ k ∧
    b₁ k + 16 = 11*d₁ k ∧ b₂ k = b₁ k*d₁ k ∧
    (∀ d : ℕ, b₂ k + 13 = 16*d → ¬ Odd d) := by
  have h₀ : b₀ k%286 = 101 ∧ b₀ k%8 = 5 := by unfold b₀; omega
  have h₁ := first_mod k
  have h₂ := second_mod k
  unfold Nat.ModEq at h₁ h₂
  refine ⟨by unfold b₀; omega,?_,?_,?_,?_,?_,?_,?_,first_eq k,rfl,second_eq k,rfl,?_⟩
  · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, h₀.1]; decide
  · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, h₀.2]; decide
  · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, show b₁ k%11 = 6 by omega]; decide
  · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, show b₂ k%16 = 3 by omega]; decide
  · rw [Nat.odd_iff]; omega
  · rw [Nat.odd_iff]; unfold d₀; omega
  · rw [Nat.odd_iff]; unfold d₁; omega
  · intro d hd; rw [Nat.odd_iff]; omega

lemma first_steps (k : ℕ) :
    run (b₀ k) 1 = b₁ k ∧ run (b₀ k) 2 = b₂ k := by
  have h₁ : run (b₀ k) 1 = b₁ k := by
    change (b₀ k : ℚ) * (b₀ k + (↑(11:ℕ) : ℚ)) / (↑(8:ℕ) : ℚ) = ↑(b₀ k*d₀ k)
    rw [← Nat.cast_add, first_eq]
    push_cast
    ring
  refine ⟨h₁,?_⟩
  rw [run, h₁]
  change (b₁ k : ℚ) * (b₁ k + (↑(16:ℕ) : ℚ)) / (↑(11:ℕ) : ℚ) = ↑(b₁ k*d₁ k)
  rw [← Nat.cast_add, second_eq]
  push_cast
  ring

theorem enters_lattice (k n : ℕ) (hn : 3 ≤ n) :
    ∃ u : ℕ, run (b₀ k) n = (A n : ℚ)*2288*u := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h := second_mod k
    unfold Nat.ModEq at h
    have h₁ : b₂ k = 143*(b₂ k/143) := by omega
    have h₂ : b₂ k+13 = 3328*((b₂ k+13)/3328) := by omega
    refine ⟨(b₂ k/143)*((b₂ k+13)/3328),?_⟩
    rw [run, (first_steps k).2]
    change (b₂ k : ℚ) * (b₂ k + (↑(13:ℕ) : ℚ)) / (↑(16:ℕ) : ℚ) =
      (↑(13:ℕ) : ℚ)*2288*↑((b₂ k/143)*((b₂ k+13)/3328))
    rw [← Nat.cast_add]
    nth_rw 1 [h₂]
    nth_rw 1 [h₁]
    push_cast
    ring
  | succ n _ ih =>
    obtain ⟨u,hu⟩ := ih
    rw [run, hu]
    exact lattice (A_spec n).1 (A_spec (n+1)).2

theorem integral_all (k n : ℕ) : ∃ b : ℕ, run (b₀ k) n = b := by
  by_cases h : 3 ≤ n
  · obtain ⟨u,hu⟩ := enters_lattice k n h
    exact ⟨A n*2288*u,by push_cast; exact hu⟩
  interval_cases n
  · exact ⟨b₀ k,rfl⟩
  · exact ⟨b₁ k,(first_steps k).1⟩
  · exact ⟨b₂ k,(first_steps k).2⟩

theorem wandering_integer_returns (k : ℕ) :
    StrictMono (fun j => F^[j] (b₀ k)) ∧
    (∀ j : ℕ, ∃ b : ℕ, F^[j] (b₀ k) = b) := by
  refine ⟨strict_returns _ (by unfold b₀; positivity),?_⟩
  intro j
  rw [return_eq]
  exact integral_all k _

end OddGreedy.Integral

#check type_of% @Erdos282.erdos_282
#print axioms OddGreedy.Integral.legal_prefix
#print axioms OddGreedy.Integral.enters_lattice
#print axioms OddGreedy.Integral.integral_all
#print axioms OddGreedy.Integral.wandering_integer_returns
