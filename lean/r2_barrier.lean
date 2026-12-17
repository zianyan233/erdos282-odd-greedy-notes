import FormalConjectures.ErdosProblems.«282»

/-!
# One persistent prime and backwards propagation of rises by three

The proof isolates a finite family of residue exclusions near a first
crossing. It proves that the exclusions suffice on any reduced path and
instantiates them for the single prime 5, with no auxiliaries beyond parity.
-/

namespace OddGreedy.Barrier

/-- The reduced equations on a tail with rises of at most three. -/
structure Step (a b c e d g : ℕ) : Prop where
  ab : a.Coprime b
  ce : c.Coprime e
  od : Odd d
  og : Odd g
  eq : a*d = b + g*c
  denom : b*d = g*e
  gap : g*c < 2*a
  parity : (a+c)%2 = 1
  up : c ≤ a+3

variable {a b c e d g f h t u p x k : ℕ}

lemma avoid (hp : p.Prime) (co : a.Coprime b) (hb : p ∣ b) : ¬p ∣ a := by
  intro ha
  have h := Nat.dvd_gcd ha hb
  rw [co.gcd_eq_one] at h
  exact hp.not_dvd_one h

lemma Step.adjacent (s : Step a b c e d g) (hp : p.Prime) (ha : p ∣ a) : ¬ p ∣ c := by
  intro hc
  have hb : p ∣ b := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hc g)).mpr
    (s.eq ▸ dvd_mul_of_dvd_left ha d : p ∣ b+g*c)
  exact avoid hp s.ab hb ha

/-- Primes cannot disappear at a cancellation below their square. -/
lemma Step.keep (s : Step a b c e d g) (hp : p.Prime) (hb : p ∣ b)
    (hg : g < p^2) : p ∣ e := by
  by_contra he
  have hge : p ∣ g*e := s.denom ▸ dvd_mul_of_dvd_left hb d
  have hpg := (hp.dvd_mul.mp hge).resolve_right he
  have had : p ∣ a*d := by
    rw [s.eq]
    exact dvd_add hb (dvd_mul_of_dvd_left hpg _)
  have hd := (hp.dvd_mul.mp had).resolve_left (avoid hp s.ab hb)
  have hd2 : p^2 ∣ g*e := by rw [← s.denom, sq]; exact Nat.mul_dvd_mul hb hd
  have hgg := ((hp.coprime_iff_not_dvd.mpr he).pow_left 2).dvd_of_dvd_mul_right hd2
  have hpos := Nat.odd_iff.mp s.og
  exact hg.not_ge (Nat.le_of_dvd (by omega) hgg)

lemma Step.one (s : Step a b c e d g) (h : 2*a ≤ 3*c) : g = 1 := by
  have h₁ := Nat.odd_iff.mp s.og
  have h₂ := s.gap
  by_contra hn
  have h₃ := Nat.mul_le_mul_right c (show 3 ≤ g by omega)
  omega

/-- An exact square congruence written without negative differences. -/
theorem Step.square (s : Step a b c e d g) (r : Step c e f h t u)
    (h₁ : 2*a ≤ 3*c) (h₂ : f = c+3) :
    2*c ∣ a*d^2 + c + 3 := by
  have hs := s.eq
  have hr := r.eq
  have hd := s.denom
  rw [s.one h₁, one_mul] at hs hd
  rw [r.one (by omega), one_mul, h₂] at hr
  obtain ⟨v,hv⟩ := s.od
  obtain ⟨w,hw⟩ := r.od
  refine ⟨v+w+1,?_⟩
  calc
    a*d^2 + c + 3 = (a*d)*d + (c+3) := by ring
    _ = (b+c)*d + (c+3) := by rw [hs]
    _ = c*(d+t) := by rw [add_mul, hd]; linarith
    _ = 2*c*(v+w+1) := by rw [hv,hw]; ring

/-- At level x, test k prescribed middle numerators below the first crossing.
Every condition in `force` is local. The variable d may be reduced modulo 2y. -/
structure Guard (x p k : ℕ) : Prop where
  size : 9*k ≤ x
  phase : x%3 = 1
  forbid : p ∣ x
  hit : p ∣ x-(2+3*k)
  force : ∀ j < k, ∀ z y d : ℕ, y+2+3*j = x → z < x → y ≤ z+3 →
    Odd d → 2*y ∣ z*d^2 + y + 3 → z+3 = y

variable {A B D G : ℕ → ℕ}
def Run (A B D G : ℕ → ℕ) : Prop :=
  ∀ i, Step (A i) (B i) (A (i+1)) (B (i+1)) (D i) (G i)

/-- The first crossing, if it existed, would force k further rises by
three backwards and hence an earlier forbidden numerator. -/
theorem no_first_cross (run : Run A B D G) (hp : p.Prime) (guard : Guard x p k)
    (init : A 0+2+3*k < x) (n : ℕ) (before : ∀ i ≤ n, A i < x)
    (persist : ∀ i ≤ n+1, p ∣ B i) : A (n+1) < x := by
  by_contra! high
  have sn := run n
  have hx : A (n+1) ≠ x := by
    intro he
    exact avoid hp sn.ce (persist _ le_rfl) (he ▸ guard.forbid)
  have ph := guard.phase
  have prev := before n le_rfl
  have par := sn.parity
  have jump := sn.up
  have diff : A n+2 = x ∧ A (n+1) = A n+3 := by
    by_contra hn
    exact sn.adjacent (by decide : Nat.Prime 3) (by omega) (by omega)
  have descend : ∀ j ≤ k, ∃ i ≤ n, A i+2+3*j = x ∧ A (i+1) = A i+3 := by
    intro j hj
    induction j with
    | zero => exact ⟨n,le_rfl,by omega,diff.2⟩
    | succ j ih =>
      obtain ⟨i,hi,hmid,hrise⟩ := ih (by omega)
      cases i with
      | zero => omega
      | succ i =>
        have ht := before i (by omega)
        have hsize := guard.size
        have hs := (run i).square (run (i+1)) (by omega) hrise
        have hf := guard.force j hj _ _ _ hmid ht (run i).up (run i).od hs
        exact ⟨i,by omega,by omega,hf.symm⟩
  obtain ⟨i,hi,hmid,_⟩ := descend k le_rfl
  have hit := guard.hit
  rw [show x-(2+3*k) = A i by omega] at hit
  exact avoid hp (run i).ab (persist i (by omega)) hit

/-- Conditional only on the indicated cancellation price before x.
The cancellation that clears p could occur on the crossing step itself. -/
theorem bounded (run : Run A B D G) (hp : p.Prime) (guard : Guard x p k)
    (init : A 0+2+3*k < x) (start : p ∣ B 0)
    (price : ∀ i, A i < x → G i < p^2) : ∀ n, A n < x := by
  have inv : ∀ n, ∀ i ≤ n, A i < x ∧ p ∣ B i := by
    intro n
    induction n with
    | zero =>
      intro i hi
      rw [show i = 0 by omega]
      exact ⟨by omega,start⟩
    | succ n ih =>
      have keep : ∀ i ≤ n+1, p ∣ B i := by
        intro i hi
        rcases Nat.eq_or_lt_of_le hi with he|hl
        · rw [he]
          exact (run n).keep hp (ih _ le_rfl).2 (price n (ih _ le_rfl).1)
        exact (ih _ (by omega)).2
      intro i hi
      rcases Nat.eq_or_lt_of_le hi with he|hl
      · rw [he]
        exact ⟨no_first_cross run hp guard init n (fun j hj => (ih j hj).1) keep,keep _ le_rfl⟩
      exact ih _ (by omega)
  exact fun n => (inv n n le_rfl).1

lemma odd_square (hd : Odd d) : d^2 ≡ 1 [MOD 8] := by
  have sq : ∀ t < 8, t%2 = 1 → t^2%8 = 1 := by
    intro t ht
    interval_cases t <;> decide
  have he := sq (d%8) (by omega) (by rw [Nat.odd_iff] at hd; omega)
  unfold Nat.ModEq
  rw [Nat.pow_mod, he]

theorem five_guard (m : ℕ) : Guard (60*m+10) 5 1 := by
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  intro j hj z y d hm hz hy hd h
  have h₈ : 8 ∣ z*d^2+y+3 := (show 8 ∣ 2*y by omega).trans h
  have hs := (((odd_square hd).mul_left z).add_right y).add_right 3
  rw [Nat.mul_one] at hs
  have hm8 := hs.symm.trans (Nat.modEq_zero_iff_dvd.mpr h₈)
  have := Nat.modEq_zero_iff_dvd.mp hm8
  omega

/-- A single prime in the denominator gives a uniform obstruction.
If cancellation is below 25 there until the threshold is reached, the
numerator can never rise by more than 65 above its initial value. -/
theorem five_barrier (run : Run A B D G) (start : 5 ∣ B 0)
    (price : ∀ i, A i < A 0 + 66 → G i < 25) : ∀ n, A n < A 0 + 66 := by
  let m := (A 0 + 56)/60
  have lo : A 0+2+3*1 < 60*m+10 := by unfold m; omega
  have hi : 60*m+10 ≤ A 0+66 := by unfold m; omega
  exact fun n => (bounded run (by decide : Nat.Prime 5) (five_guard m) lo start
    (fun i h => price i (h.trans_le hi)) n).trans_le hi

end OddGreedy.Barrier

#check type_of% @Erdos282.erdos_282
#print axioms OddGreedy.Barrier.Step.square
#print axioms OddGreedy.Barrier.no_first_cross
#print axioms OddGreedy.Barrier.bounded
#print axioms OddGreedy.Barrier.five_barrier
