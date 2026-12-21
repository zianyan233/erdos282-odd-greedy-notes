import CycleArithmetic

/-!
# A conservative modular test with precision gains at critical points

At a known x modulo m, the numerator is known modulo m gcd(m,2x+c).
Every inverse is checked before use. Failed precision or inverse checks
keep the input in the sieve.
-/

namespace OddGreedy.PowerTest.Returns
open Wide Sieve
set_option maxHeartbeats 1000000

lemma precision {m x y c : ℕ} (he : x ≡ y [MOD m]) :
    x*(x+c) ≡ y*(y+c) [MOD m * Nat.gcd m (2*x+c)] := by
  let g := Nat.gcd m (2*x+c)
  have hd : g ∣ x+y+c := by
    have hu := ((he.of_dvd (Nat.gcd_dvd_left m (2*x+c))).add_left x).add_right c
    rw [← two_mul] at hu
    exact (hu.dvd_iff dvd_rfl).mp (Nat.gcd_dvd_right _ _)
  have hh := (he.mul_right' (x+y+c)).of_dvd (Nat.mul_dvd_mul_left m hd)
  apply Nat.ModEq.add_right_cancel' (x*y)
  convert hh using 1 <;> ring

/-- The Bezout coefficient is only a hint. -/
def inverse (p a d : ℕ) : ℕ :=
  let m := p^48
  ((Nat.gcdA (a/d) m) % (m:ℤ)).toNat

def probe (r p : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | _,_,_,0 => true
  | k,m,x,n+1 =>
    if 0 < m ∧ p ∣ m then
      let a := cycle r k
      let c := cycle r (k+1)
      let M := m * Nat.gcd m (2*x+c)
      let d := Nat.gcd M a
      let u := inverse p a d
      x%p != 0 && (x+c)%Nat.gcd m a == 0 &&
        (if a*u%M = d%M then
          probe r p (k+1) (M/d) (u*(x*(x+c))/d%(M/d)) n
        else true)
    else true

variable {r p : ℕ} {b : ℕ → ℕ}

lemma probe_ok (hr : r < 3) (h : Chain (cycle r) b) (hp : p.Prime)
    (hd : p ∣ modulus r) (i k m n : ℕ) :
    probe r p k m (b (8*i+k)%m) n = true := by
  induction n generalizing k m with
  | zero => rfl
  | succ n ih =>
    rw [probe]
    split
    · rename_i hm
      let a := cycle r k
      let c := cycle r (k+1)
      let x := b (8*i+k)%m
      let M := m * Nat.gcd m (2*x+c)
      let d := Nat.gcd M a
      let u := inverse p a d
      have hu := hp.coprime_iff_not_dvd.mp ((unit hr h (8*i+k)).symm.of_dvd_left hd)
      have hx : x ≡ b (8*i+k) [MOD m] := Nat.mod_modEq _ _
      have ha : a ∣ b (8*i+k) + c := by
        simpa only [Nat.add_assoc,Wide.phase] using (h.adm (8*i+k)).2.2
      have h₁ := ((hx.add_right c).dvd_iff (Nat.gcd_dvd_left m a)).mpr
        ((Nat.gcd_dvd_right _ _).trans ha)
      simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq]
      refine ⟨⟨?_,Nat.mod_eq_zero_of_dvd h₁⟩,?_⟩
      · rw [Nat.mod_mod_of_dvd _ hm.2]
        exact fun hh => hu (Nat.dvd_of_mod_eq_zero hh)
      split
      · rename_i hg
        change a*u ≡ d [MOD M] at hg
        have hs : u*(x*(x+c)) ≡ d*b (8*i+(k+1)) [MOD M] := by
          apply ((precision hx (c := c)).mul_left u).trans
          rw [← law h,← mul_assoc,mul_comm u]
          exact hg.mul_right _
        have hp' : 0 < d := Nat.gcd_pos_of_pos_right _ ((properties _ hr).1.pos _)
        have hv := Nat.gcd_dvd_left M a
        have hw := (hs.dvd_iff hv).mpr (dvd_mul_right _ _)
        have he : u*(x*(x+c))/d ≡ b (8*i+(k+1)) [MOD M/d] := by
          apply Nat.ModEq.mul_left_cancel' hp'.ne'
          rw [Nat.mul_div_cancel' hv,Nat.mul_div_cancel' hw]
          exact hs
        change probe r p (k+1) (M/d) (u*(x*(x+c))/d%(M/d)) n = true
        rw [show u*(x*(x+c))/d%(M/d) = b (8*i+(k+1))%(M/d) from he]
        exact ih _ _
      rfl
    rfl

/-- Test all lifts of allowed residues at the next precision. -/
def liftCheck (r p m n : ℕ) (s : List ℕ) (f : ℕ → Bool) :=
  s.all fun x => every (fun j =>
    let y := x + m*j
    !(probe r p 0 (m*p) y n) || f y) p

lemma lift_ok (hr : r < 3) (h : Chain (cycle r) b) (hp : p.Prime) (hd : p ∣ modulus r)
    {m n : ℕ} (hm : 0 < m) {s : List ℕ} (hs : b 0%m ∈ s) {f : ℕ → Bool}
    (hc : liftCheck r p m n s f = true) : f (b 0%(m*p)) = true := by
  let y := b 0%(m*p)
  have hl : y/m < p := (Nat.div_lt_iff_lt_mul hm).mpr (by
    rw [mul_comm]; exact Nat.mod_lt _ (Nat.mul_pos hm hp.pos))
  have he : b 0%m + m*(y/m) = y := by
    have hx : y%m = b 0%m := Nat.mod_mod_of_dvd _ (dvd_mul_right m p)
    rw [← hx,Nat.mod_add_div]
  have hh := every_iff.mp (List.all_eq_true.mp hc _ hs) _ hl
  have hw : probe r p 0 (m*p) y n = true := probe_ok hr h hp hd 0 0 _ _
  simpa only [he,hw,Bool.not_true,Bool.false_or] using hh

end OddGreedy.PowerTest.Returns
