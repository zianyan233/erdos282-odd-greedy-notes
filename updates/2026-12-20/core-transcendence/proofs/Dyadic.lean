import IntersectionDecode

/-!
# Dyadic separation of return denominators

Two starts agreeing to enough bits move closer to the boundary of their
residue class on each full turn. Arbitrarily late return pairs must realize
every sufficiently deep band of precisions. This excludes every finite
set of dyadic limit points.
-/

namespace OddGreedy.PowerTest
open Forced Filter Topology
namespace Dyadic

variable {b : ℕ → ℕ}

lemma phase (i n : ℕ) : word (8*i+n) = word n := by
  unfold word
  rw [show (8*i+n)%8 = n%8 by omega]

lemma law (h : Chain word b) (i n : ℕ) :
    word n * b (8*i+(n+1)) = b (8*i+n) * (b (8*i+n) + word (n+1)) := by
  simpa only [Nat.add_assoc,phase] using h.law (8*i+n)

lemma propagate (h : Chain word b) (i j n k : ℕ)
    (he : b (8*i) ≡ b (8*j) [MOD 2^(k+4*n)]) :
    b (8*i+n) ≡ b (8*j+n) [MOD 2^k] := by
  induction n generalizing k with
  | zero => simpa using he
  | succ n ih =>
    rw [show k+4*(n+1) = k+4+4*n by omega] at he
    have hh := ih (k+4) he
    have hd := hh.mul (hh.add_right (word (n+1)))
    rw [← law h,← law h] at hd
    have ha : Odd (word n) ∨ word n ∣ 16 := by
      unfold word
      split <;> decide
    rcases ha with ho|ho
    · exact Nat.ModEq.cancel_left_of_coprime
        ((Nat.coprime_two_left.mpr ho).pow_left k).gcd_eq_one
        (hd.of_dvd (pow_dvd_pow 2 (by omega)))
    · apply Nat.ModEq.mul_left_cancel' (word_ok.pos n).ne'
      rw [pow_add,mul_comm] at hd
      exact hd.of_dvd (Nat.mul_dvd_mul ho dvd_rfl)

lemma secant {x y z w a c m : ℕ} (hx : a*z = x*(x+c)) (hy : a*w = y*(y+c))
    (he : z ≡ w [MOD m]) :
    (x+y+c)*x ≡ (x+y+c)*y [MOD a*m] := by
  have hh := (he.mul_left' a).add_right (x*y)
  rw [hx,hy] at hh
  convert hh using 1 <;> ring

lemma gain (h : Chain word b) (i j n k : ℕ)
    (ha : 8 ∣ word n) (hc : Odd (word (n+1))) (hd : 4 ∣ word (n+2))
    (hx : b (8*i+(n+1)) ≡ b (8*j+(n+1)) [MOD 4])
    (he : b (8*i+(n+2)) ≡ b (8*j+(n+2)) [MOD 2^(k+1)]) :
    b (8*i+n) ≡ b (8*j+n) [MOD 2^(k+3)] := by
  have h₁ := secant (law h i (n+1)) (law h j (n+1)) he
  let s := b (8*i+(n+1)) + b (8*j+(n+1)) + word (n+2)
  have hs : s%4 = 2 := by
    have := Nat.odd_iff.mp (h.adm (8*i+(n+1))).2.1
    unfold s
    unfold Nat.ModEq at hx
    omega
  have e : s = 2*(s/2) := by omega
  have ho : Odd (s/2) := Nat.odd_iff.mpr (by omega)
  have h₂ : b (8*i+(n+1)) ≡ b (8*j+(n+1)) [MOD 2^k] := by
    apply Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_two_left.mpr ho).pow_left k).gcd_eq_one
    apply Nat.ModEq.mul_left_cancel' (by decide : (2:ℕ) ≠ 0)
    rw [← mul_assoc,← mul_assoc,← e,← pow_succ']
    exact h₁.of_mul_left _
  have h₃ := secant (law h i n) (law h j n) h₂
  have hu : Odd (b (8*i+n) + b (8*j+n) + word (n+1)) := by
    have := Nat.odd_iff.mp (h.adm (8*i+n)).2.1
    have := Nat.odd_iff.mp (h.adm (8*j+n)).2.1
    have := Nat.odd_iff.mp hc
    rw [Nat.odd_iff]; omega
  apply Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_two_left.mpr hu).pow_left _).gcd_eq_one
  apply h₃.of_dvd
  rw [pow_add,mul_comm]
  exact Nat.mul_dvd_mul ha dvd_rfl

def point (b : ℕ → ℕ) (i : ℕ) := b (8*i)

lemma expand (h : Chain word b) (i j k : ℕ) (hk : 34 ≤ k)
    (he : point b i ≡ point b j [MOD 2^k])
    (hf : point b (i+1) ≡ point b (j+1) [MOD 2^k]) :
    point b i ≡ point b j [MOD 2^(k+1)] := by
  have hx (n : ℕ) (hn : n ≤ 8) : b (8*i+n) ≡ b (8*j+n) [MOD 4] :=
    propagate h i j n 2 (he.of_dvd (pow_dvd_pow 2 (by omega)))
  have h₁ := gain h i j 6 (k-1) (by decide) (by decide) (by decide) (hx _ (by decide))
    (by rw [Nat.sub_add_cancel (by omega)]; exact hf)
  have h₂ := gain h i j 4 (k-1+2) (by decide) (by decide) (by decide) (hx _ (by decide)) h₁
  have h₃ := gain h i j 2 (k-1+4) (by decide) (by decide) (by decide) (hx _ (by decide)) h₂
  have h₄ := gain h i j 0 (k-1+6) (by decide) (by decide) (by decide) (hx _ (by decide)) h₃
  exact h₄.of_dvd (pow_dvd_pow 2 (by omega))

lemma growth (h : Chain word b) : StrictMono b := by
  apply strictMono_nat_of_lt_succ
  intro i
  have hb := (h.adm i).2.1.pos
  obtain ⟨d,_,hd,_,he⟩ := (h.path word_ok).label word_ok i
  rw [he]
  simpa using Nat.mul_lt_mul_of_pos_left (show 1 < d by omega) hb

/-- Every sufficiently deep precision k occurs up to a slack of 31 bits,
arbitrarily far out in the denominators of the full returns. -/
theorem bands (h : Chain word b) (k N : ℕ) (hk : 34 ≤ k) :
    ∃ i ≥ N, ∃ j ≥ N, point b i ≡ point b j [MOD 2^k] ∧
      ¬ point b i ≡ point b j [MOD 2^(k+32)] := by
  by_contra! bad
  let f (i : ℕ) : Fin (2^k) := ⟨point b (N+i) % 2^k,Nat.mod_lt _ (by positivity)⟩
  obtain ⟨i,j,hn,he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have eq (l : ℕ) (hl : k ≤ l) :
      ∀ r, point b (N+i+r) ≡ point b (N+j+r) [MOD 2^l] := by
    induction l,hl using Nat.le_induction with
    | base =>
      intro r
      induction r with
      | zero => exact congrArg Fin.val he
      | succ r ih =>
        have hh := bad (N+i+r) (by omega) (N+j+r) (by omega) ih
        exact propagate h _ _ 8 k hh
    | succ l hl ih =>
      intro r
      exact expand h _ _ l (by omega) (ih r) (ih (r+1))
  let L := k + point b (N+i) + point b (N+j)
  have ht := eq L (by unfold L; omega) 0
  have hh := Nat.lt_two_pow_self (n := L)
  have hi : point b (N+i) < 2^L := lt_of_le_of_lt (by unfold L; omega) hh
  have hj : point b (N+j) < 2^L := lt_of_le_of_lt (by unfold L; omega) hh
  have he' : point b (N+i) = point b (N+j) := ht.eq_of_lt_of_lt hi hj
  have := (growth h).injective he'
  omega

end Dyadic
end OddGreedy.PowerTest
