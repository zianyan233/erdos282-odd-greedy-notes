import Orbit

/-! Certified local implications. All hints are untrusted. -/
namespace OddGreedy.Descent

/-- A preimage modulus, a divisor to clear, and a multiplier. -/
abbrev Hint := ℕ × ℕ × ℕ

def pull (a c n : ℕ) (P : ℕ → Bool) (h : Hint) (x : ℕ) : Bool :=
  let (m,g,u) := h
  let k := m.gcd (2*a)
  let z := u*x*(x+c)
  let v := g*n
  ((x+c) % k != a % k) ||
    (g != 0 && u*a % v == g % v && u*m*m % v == 0 &&
      u*m*(2*x+c) % v == 0 && z % g == 0 && P (z/g % n))

theorem pull_sound {a b c y n : ℕ} {P : ℕ → Bool} {h : Hint}
    (e : Edge a b c y) (ok : pull a c n P h (b % h.1)) : P (y % n) := by
  obtain ⟨m,g,u⟩ := h
  let x := b % m
  let k := m.gcd (2*a)
  have gate : x+c ≡ a [MOD k] :=
    (((Nat.mod_modEq b m).of_dvd (Nat.gcd_dvd_left m (2*a))).add_right c).trans
      (e.congr.of_dvd (Nat.gcd_dvd_right m (2*a)))
  change (x+c) % k = a % k at gate
  simp only [pull, Bool.or_eq_true, bne_iff_ne, Bool.and_eq_true, beq_iff_eq] at ok
  rcases ok with no | ⟨⟨⟨⟨⟨hg, hinv⟩, hs⟩, hl⟩, hz⟩, hp⟩
  · exact (no gate).elim
  let v := g*n
  let z := u*x*(x+c)
  have hs' : v ∣ u*m*m := Nat.dvd_of_mod_eq_zero hs
  have hl' : v ∣ u*m*(2*x+c) := Nat.dvd_of_mod_eq_zero hl
  have hz' : g ∣ z := Nat.dvd_of_mod_eq_zero hz
  have ht : u*a ≡ g [MOD v] := hinv
  let q := b/m
  have he : x + m*q = b := Nat.mod_add_div _ _
  have hf : u*(b*(b+c)) = z + (u*m*(2*x+c)*q + u*m*m*(q*q)) := by
    conv_lhs => rw [← he]
    dsimp only [z]
    ring
  have hc : g*y ≡ g*(z/g) [MOD g*n] := by
    rw [Nat.mul_div_cancel' hz']
    calc
      g*y ≡ u*a*y [MOD v] := ht.symm.mul_right y
      _ = u*(b*(b+c)) := by rw [mul_assoc, e.eqn]
      _ ≡ z [MOD v] := by
        rw [hf, Nat.add_modEq_left_iff]
        exact dvd_add (dvd_mul_of_dvd_left hl' _) (dvd_mul_of_dvd_left hs' _)
  have hr : y % n = z/g % n := Nat.ModEq.mul_left_cancel' hg hc
  rw [hr]
  exact hp

def allOdd (n : ℕ) (P : ℕ → Bool) : Bool :=
  n != 0 && (List.range n).all fun x => n % 2 == 0 && x % 2 == 0 || P x

theorem allOdd_sound {b n : ℕ} {P : ℕ → Bool} (hb : Odd b)
    (h : allOdd n P) : P (b % n) := by
  simp only [allOdd, Bool.and_eq_true, bne_iff_ne, List.all_eq_true, List.mem_range] at h
  have hp := h.2 _ (Nat.mod_lt b (Nat.pos_of_ne_zero h.1))
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hp
  rcases hp with ⟨hn,hb'⟩ | hp
  · rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hn), Nat.odd_iff.mp hb] at hb'
    contradiction
  · exact hp

/-- Pull a postcondition back through any suffix. Only at the original
start may the check use an alternative conclusion about the input. -/
def check (r : ℕ) (Q : ℕ → Bool) :
    List ℕ → ℕ → ℕ → (ℕ → Bool) → List Hint → Bool
  | [], _, n, P, _ => n % r == 0 && allOdd n (fun x => Q (x%r) || P x)
  | _::_, _, n, P, [] => allOdd n P
  | a::w, c, n, P, h::hs => check r Q w a h.1 (pull a c n P h) hs

theorem Walk.check_sound {b c y w} (s : Walk b w c y)
    (r : ℕ) (Q : ℕ → Bool) (n : ℕ) (P : ℕ → Bool) (hs : List Hint)
    (h : check r Q w c n P hs) : Q (b%r) ∨ P (y%n) := by
  induction s generalizing n P hs with
  | start a hb =>
    simp only [check, Bool.and_eq_true, beq_iff_eq] at h
    have ht := allOdd_sound hb h.2
    simpa only [Bool.or_eq_true, Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero h.1)] using ht
  | push s e ih =>
    cases hs with
    | nil =>
      rw [check] at h
      exact Or.inr (allOdd_sound (s.push e).odd h)
    | cons k ks =>
      rw [check] at h
      exact (ih _ _ ks h).imp_right (pull_sound e)

theorem Walk.last {b c y w} (s : Walk b w c y)
    (n : ℕ) (S : List ℕ) (hs : List Hint)
    (h : check 1 (fun _ => false) w c n (fun x => S.contains x) hs) : y%n ∈ S := by
  simpa using s.check_sound 1 _ n _ hs h

theorem Walk.first {b c y w} (s : Walk b w c y)
    (r : ℕ) (R : List ℕ) (hs : List Hint)
    (h : check r (fun x => R.contains x) w c 1 (fun _ => false) hs) : b%r ∈ R := by
  simpa using s.check_sound r _ 1 _ hs h

end OddGreedy.Descent
