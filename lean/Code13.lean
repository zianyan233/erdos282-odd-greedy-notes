import Mathlib

/-!
A local coding theorem for the two four-step blocks
8,11,16,13,16 and 16,11,8,13,8. The theorem uses only the integer denominator
identities. The finite classification of itineraries is separate.
-/

namespace OddCode

/-- Four transitions with no cancellation. The numerators are
    a, 11, c, 13, c, in that order. -/
def Block (a c x y : ℤ) : Prop :=
  ((a = 8 ∧ c = 16) ∨ (a = 16 ∧ c = 8)) ∧
  ∃ s t u : ℤ, a*s = x*(x+11) ∧ 11*t = s*(s+c) ∧
    c*u = t*(t+13) ∧ 13*y = u*(u+c) ∧ 13 ∣ u+c

abbrev F := ZMod 13
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

private theorem residues (a c x s t u : F)
    (phase : (a = 8 ∧ c = 16) ∨ (a = 16 ∧ c = 8))
    (h : a*s = x*(x+11)) (i : 11*t = s*(s+c))
    (j : c*u = t*(t+13)) (k : u+c = 0) :
    ((a = 8 ∧ c = 16) ∧ (x = 4 ∨ x = 11) ∧ s = 1 ∧ t = 11 ∧ u = 10) ∨
    ((a = 16 ∧ c = 8) ∧ (x = 6 ∨ x = 9) ∧ s = 8 ∧ t = 1 ∧ u = 5) := by
  have ha : (if a = 8 then 5 else 9) * a = 1 := by
    rcases phase with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  have hc : (if c = 8 then 5 else 9) * c = 1 := by
    rcases phase with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  have hs : s = (if a = 8 then 5 else 9) * (x*(x+11)) := by
    rw [← h, ← mul_assoc, ha, one_mul]
  have ht : t = 6 * (s*(s+c)) := by
    rw [← i, ← mul_assoc, show (6:F)*11 = 1 by decide, one_mul]
  have hu : u = (if c = 8 then 5 else 9) * (t*(t+13)) := by
    rw [← j, ← mul_assoc, hc, one_mul]
  clear h i j ha hc
  subst u t s
  rcases phase with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> revert x <;> decide

def bit (x : ℤ) : Bool := decide ((x : F) = 4 ∨ (x : F) = 6)

private theorem cancel {x x' z z' a c : ℤ} {n : ℕ}
    (hx : a*z = x*(x+c)) (hx' : a*z' = x'*(x'+c))
    (unit : (x : F) + (x' : F) + (c : F) ≠ 0)
    (hd : (13 : ℤ)^n ∣ a * (z-z')) : (13 : ℤ)^n ∣ x-x' := by
  have hp : Prime (13 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hu : IsCoprime (13 : ℤ) (x+x'+c) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro he
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd (x+x'+c) 13).mpr (by exact he)
    push_cast at hh
    exact unit hh
  apply hu.pow_left.dvd_of_dvd_mul_right
  rwa [show (x-x')*(x+x'+c) = a * (z-z') by rw [mul_sub, hx, hx']; ring]

theorem gain {a c x x' y y' : ℤ} {n : ℕ}
    (hx : Block a c x y) (hx' : Block a c x' y')
    (hb : bit x = bit x') (hd : (13 : ℤ)^n ∣ y-y') :
    (13 : ℤ)^(n+1) ∣ x-x' := by
  obtain ⟨ph,s,t,u,h,i,j,k,ku⟩ := hx
  obtain ⟨_,s',t',u',h',i',j',k',ku'⟩ := hx'
  have phF : ((a:F) = 8 ∧ (c:F) = 16) ∨ ((a:F) = 16 ∧ (c:F) = 8) := by
    rcases ph with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num
  have mod13 (v : ℤ) (he : 13 ∣ v+c) : (v:F)+(c:F) = 0 := by
    rw [← Int.cast_add]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (v+c) 13).mpr he
  have e := residues a c x s t u phF (by simpa using congrArg (fun z : ℤ => (z : F)) h)
    (by simpa using congrArg (fun z : ℤ => (z : F)) i) (by simpa using congrArg (fun z : ℤ => (z : F)) j) (mod13 u ku)
  have e' := residues a c x' s' t' u' phF (by simpa using congrArg (fun z : ℤ => (z : F)) h')
    (by simpa using congrArg (fun z : ℤ => (z : F)) i') (by simpa using congrArg (fun z : ℤ => (z : F)) j') (mod13 u' ku')
  have hu : (u:F) + (u':F) + (c:F) ≠ 0 ∧
      (t:F) + (t':F) + ((13:ℤ):F) ≠ 0 ∧
      (s:F) + (s':F) + (c:F) ≠ 0 ∧
      (x:F) + (x':F) + ((11:ℤ):F) ≠ 0 := by
    unfold bit at hb
    rcases e with ⟨⟨ha,hc⟩,hx|hx,hs,ht,hu⟩|⟨⟨ha,hc⟩,hx|hx,hs,ht,hu⟩ <;>
      rcases e' with ⟨⟨ha',_⟩,hx'|hx',hs',ht',hu'⟩|⟨⟨ha',_⟩,hx'|hx',hs',ht',hu'⟩ <;>
      rw [ha] at ha' <;> rw [hx,hx'] at hb <;>
      rw [hc,hx,hx',hs,hs',ht,ht',hu,hu'] <;> revert ha' hb <;> decide
  have udiv := cancel k k' hu.1 (n := n+1)
    (by rw [pow_succ']; exact mul_dvd_mul_left _ hd)
  have tdiv := cancel j j' hu.2.1 (dvd_mul_of_dvd_right udiv _)
  have sdiv := cancel i i' hu.2.2.1 (dvd_mul_of_dvd_right tdiv _)
  exact cancel h h' hu.2.2.2 (dvd_mul_of_dvd_right sdiv _)

/-- The boundary denominators are sampled every four choices. -/
def Run (a x : ℕ → ℤ) (k : ℕ) : Prop :=
  ∀ i < k, Block (a i) (a (i+1)) (x i) (x (i+1))

theorem code_dvd {a x z : ℕ → ℤ} {k : ℕ}
    (hx : Run a x k) (hz : Run a z k)
    (hb : ∀ i < k, bit (x i) = bit (z i)) :
    (13 : ℤ)^k ∣ x 0 - z 0 := by
  induction k generalizing a x z with
  | zero => simp
  | succ k ih =>
    apply gain (hx 0 (by omega)) (hz 0 (by omega)) (hb 0 (by omega))
    exact ih (a := fun i => a (i+1)) (x := fun i => x (i+1)) (z := fun i => z (i+1))
      (fun i hi => hx (i+1) (by omega)) (fun i hi => hz (i+1) (by omega))
      (fun i hi => hb (i+1) (by omega))

/-- Every family of distinct initial points of diameter less than 13^k
    following the same k phases has at most 2^k members. -/
theorem thin {I : Type} [Fintype I] (a : ℕ → ℤ) (x : I → ℕ → ℤ) (k : ℕ)
    (h : ∀ i, Run a (x i) k) (hi : Function.Injective (fun i => x i 0))
    (hd : ∀ i j, (x i 0 - x j 0).natAbs < 13^k) :
    Fintype.card I ≤ 2^k := by
  let f : I → Fin k → Bool := fun i j => bit (x i j.val)
  have hinj : Function.Injective f := by
    intro i j he
    apply hi
    by_contra hneq
    have hdiv := code_dvd (h i) (h j) (fun l hl => congrFun he ⟨l,hl⟩)
    have hle := Int.natAbs_le_of_dvd_ne_zero hdiv (sub_ne_zero.mpr hneq)
    rw [Int.natAbs_pow] at hle
    exact (hd i j).not_ge hle
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f hinj

/-- No two distinct positions on the same growing orbit can share a whole
    infinite phase and bit suffix. -/
theorem distinct_suffix (a x : ℕ → ℤ)
    (h : ∀ i, Block (a i) (a (i+1)) (x i) (x (i+1)))
    (hi : StrictMono x) {i j : ℕ} (hij : i < j)
    (ha : ∀ t, a (i+t) = a (j+t)) :
    ∃ t, bit (x (i+t)) ≠ bit (x (j+t)) := by
  by_contra! he
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (x j - x i) (show (1:ℤ) < 13 by decide)
  have hdiv := code_dvd (a := fun t => a (j+t)) (x := fun t => x (j+t))
      (z := fun t => x (i+t)) (k := k)
      (fun t _ => h (j+t))
      (fun t _ => by
        dsimp
        rw [← ha t, ← ha (t+1)]
        exact h (i+t))
      (fun t _ => (he t).symm)
  exact hk.not_ge (Int.le_of_dvd (sub_pos.mpr (hi hij)) hdiv)

#print axioms gain
#print axioms thin
#print axioms distinct_suffix
end OddCode
