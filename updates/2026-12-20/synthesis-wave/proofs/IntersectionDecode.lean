import IntersectionUpstream

/-!
# Removing the existential symbol sequence from the power test

With t fixed there are at most floor(t) + 1 candidate initial symbols.
Each initial symbol determines the entire word and all witnesses by
rounding powers, taking residues and performing integer arithmetic.
-/

namespace OddGreedy.PowerTest
open Erdos282 Filter Forced
noncomputable section

def nearest (x : ℝ) : ℕ := ⌊x + 1/2⌋₊

/-- At every stage the pair consists of a symbol and its power scale. -/
def decode (t : ℝ) (k : ℕ) : ℕ → ℕ × ℕ
  | 0 => (k,1)
  | i+1 =>
    let p := decode t k i
    let M := 2 * p.1
    let Y := nearest (t^(2^i) / p.2)
    (M - Y % M, M * p.2 ^ 2)

def symbols (t : ℝ) (k i : ℕ) := (decode t k i).1

def witness (a : ℕ → ℕ) (t : ℝ) (i : ℕ) : ℕ :=
  (nearest (wave a i t) - a (i+1)) / 2

/-- Each inequality and divisibility is evaluated at an explicit integer. -/
def Test (a : ℕ → ℕ) (t : ℝ) : Prop :=
  0 ≤ t ∧ ∀ i, admissible a i (witness a t i) ∧
    |wave a i t ^ 2 - square a i (witness a t i)| ≤ 1

variable {a b : ℕ → ℕ} {t : ℝ}

lemma Chain.two (h : Word a) (hc : Chain a b) (i : ℕ) : 2 ≤ a i := by
  obtain ⟨d,hd,_,he,_⟩ := (hc.path h).label h i
  have ho := (hc.adm i).2.1
  have hi := h.pos i
  have hj := h.pos (i+1)
  have hk := h.gap i
  by_contra! hn
  rw [show a i = 1 by omega, one_mul] at he
  have := Nat.odd_iff.mp hd
  have := Nat.odd_iff.mp ho
  omega

lemma round_center (h : Word a) (ht : 0 ≤ t) (hc : Chain a b)
    (he : ∀ i, |wave a i t ^ 2 - square a i (b i)| ≤ 1) (i : ℕ) :
    nearest (wave a i t) = 2*b i + a (i+1) := by
  have hs := (hc.two h i).trans (h.bound i)
  have hq := abs_le.mp (h.center ht i _ 2 hs (hc.adm _).1 (he i))
  have hw : 0 ≤ wave a i t := by unfold wave; positivity
  unfold nearest
  rw [Nat.floor_eq_iff (by positivity)]
  push_cast at hq ⊢
  constructor <;> linarith

lemma recover_symbol {M y c : ℕ} (hc : 0 < c) (hl : c < M) (hd : M ∣ y+c) :
    M - y % M = c := by
  have hh : M ∣ y % M + c := by
    rwa [Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod, ← Nat.dvd_iff_mod_eq_zero]
  obtain ⟨j,hj⟩ := hh
  have hm := Nat.mod_lt y (show 0 < M by omega)
  have hj' : j < 2 := by
    by_contra! h
    have := Nat.mul_le_mul_left M h
    omega
  interval_cases j <;> simp at hj <;> omega

/-- A passing parameter with the given initial symbol has no choice of later symbols. -/
theorem Hits.decode_eq (h : Word a) (ht : Hits a t) (i : ℕ) :
    decode t (a 0) i = (a i,scale a i) := by
  obtain ⟨b,hc,he⟩ := ht.realized h
  induction i with
  | zero => rfl
  | succ i ih =>
    have hd : 2 * a i ∣ 2 * b i + a (i+1) + a (i+1) := by
      rw [show 2 * b i + a (i+1) + a (i+1) = 2 * (b i + a (i+1)) by ring]
      exact Nat.mul_dvd_mul_left _ (hc.adm _).2.2
    simp only [decode,ih,scale]
    change (2 * a i - nearest (wave a i t) % (2 * a i), _) = _
    rw [round_center h ht.1 hc he, recover_symbol (h.pos _) (h.gap _) hd]

theorem test_iff (h : Word a) : Test a t ↔ Hits a t := by
  constructor
  · exact fun ht => ⟨ht.1,fun i => ⟨_,ht.2 i⟩⟩
  · intro ht
    obtain ⟨b,hc,he⟩ := ht.realized h
    refine ⟨ht.1,fun i => ?_⟩
    have hw : witness a t i = b i := by
      unfold witness
      rw [round_center h ht.1 hc he]
      omega
    rw [hw]
    exact ⟨hc.adm i,he i⟩

lemma Hits.search_limit (h : Word a) (ht : Hits a t) : a 0 ≤ ⌊t⌋₊ := by
  obtain ⟨b,hc,he⟩ := ht.realized h
  have hq := abs_le.mp (h.center ht.1 0 _ 2 ((hc.two h 0).trans (h.bound 0))
    (hc.adm _).1 (he 0))
  rw [wave_zero] at hq
  push_cast at hq
  have hh : 2*(a 0 : ℝ) < b 0 := by exact_mod_cast hc.large h 0
  have hh' : (2:ℝ) ≤ a 0 := by exact_mod_cast hc.two h 0
  have hh'' : (0:ℝ) ≤ a 1 := by positivity
  exact Nat.le_floor (by linarith)

/-- At ceiling sixteen, the only search parameter is the real t. -/
theorem sixteen_explicit :
    (∀ {x : ℚ}, x ∈ Set.Ioo 0 1 → Odd x.den → (∃ T, ∀ i ≥ T, U x i ≤ 16) →
      greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0) ↔ ∀ t : ℝ, ¬ Test word t := by
  simp only [sixteen,test_iff word_ok]

/-- The full problem with one real parameter and a finite initial-symbol search.
The infinitely many symbols are computed, including for nonperiodic words. -/
theorem unrestricted_explicit :
    (type_of% @Erdos282.erdos_282) ↔
    ∀ t : ℝ, ∀ k : ℕ, k ≤ ⌊t⌋₊ → Word (symbols t k) → ¬ Test (symbols t k) t := by
  rw [unrestricted]
  constructor
  · exact fun H t k _ hw ht => H _ hw t ((test_iff hw).mp ht)
  · intro H a h t ht
    have hs : symbols t (a 0) = a := by
      funext i
      rw [symbols,ht.decode_eq h]
    have he := H t (a 0) (ht.search_limit h)
    rw [hs] at he
    exact he h ((test_iff h).mpr ht)

end
end OddGreedy.PowerTest

#print axioms OddGreedy.PowerTest.Hits.decode_eq
#print axioms OddGreedy.PowerTest.sixteen_explicit
#print axioms OddGreedy.PowerTest.unrestricted_explicit
