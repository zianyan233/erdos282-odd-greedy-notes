import FourAlt

/-!
# Excluding a low odd maximum with four primes per five-term window

The search runs backwards from the maximum. A partial window is padded
with ones. A zero label marks the final vertex without a successor.
Only windows starting at the first and third vertices are tested.
The alternating gain of two is excluded by the local sign theorem.
-/

namespace OddGreedy.Four
open OddAudit

namespace LowSearch

def primes : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,
   97,101,103,107,109,113,127,131]

def sparse (N : ℕ) : Bool :=
  decide ((primes.filter (fun p => N % p == 0)).length ≤ 4)

/-- Try residues 2k+1 modulo 2yg. -/
def valid (x y z g h : ℕ) : Bool :=
  h == 0 || (List.range (y*g)).any (fun k => (x*(2*k+1)^2+g*h*z) % (2*y*g) == 0)

def watch (n N : ℕ) : Bool :=
  if n = 0 ∨ n = 2 then sparse N else true

def ordinary (n M x z v : ℕ) : Bool :=
  decide (¬ (n = 0 ∧ 15 ≤ M ∧ x+2 = z ∧ v = x ∧ M = z))

/-- The four current symbols y,z,u,v are in forward order.
The next backwards extension prepends x and shifts out v. -/
def scan (M : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => true
  | n+1, y, z, u, v, h =>
    (List.range (M+4-(y-3))).any fun j =>
      let x := y-3+j
      decide (2 ≤ x) && (x%2 != y%2) && (x%2 == 0 || decide (x ≤ M)) &&
        (List.range (x/y+1)).any fun k =>
          let g := 2*k+1
          decide (g*y < 2*x) && (x.gcd (g*y) == 1) &&
            valid x y z g h && watch n (x*y*z*u*v) &&
            ordinary n M x z v && scan M n x y z u g

def found : Bool :=
  (List.range 58).any fun n =>
    let M := 15 + 2*n
    scan M 6 M 1 1 1 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem checked : found = false := by decide +kernel

theorem prime_entries : ∀ p ∈ primes, p.Prime := by decide +kernel

theorem sparse_of_card {N : ℕ} (hN : 0 < N) (hs : N.primeFactors.card ≤ 4) :
    sparse N = true := by
  have hnd : primes.Nodup := by decide +kernel
  let ps := primes.filter (fun p => N % p == 0)
  have hsub : ps.toFinset ⊆ N.primeFactors := by
    intro p hp
    obtain ⟨hm,hd⟩ := List.mem_filter.mp (List.mem_toFinset.mp hp)
    exact Nat.mem_primeFactors.mpr ⟨prime_entries p hm,
      Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hd),hN.ne'⟩
  have hh := (Finset.card_le_card hsub).trans hs
  rw [List.toFinset_card_of_nodup (hnd.filter _)] at hh
  exact decide_eq_true hh

theorem valid_of_dvd {x y z g h d : ℕ} (hy : 0 < y) (hg : 0 < g) (ho : Odd d)
    (hd : 2*y*g ∣ x*d^2 + g*h*z) :
    valid x y z g h = true := by
  obtain ⟨k,hk⟩ := ho
  have hm : 2*(k % (y*g))+1 ≡ d [MOD 2*y*g] := by
    rw [hk,mul_assoc 2 y g]
    exact ((Nat.mod_modEq k (y*g)).mul_left' 2).add_right 1
  have he := (((hm.pow 2).mul_left x).add_right (g*h*z)).trans
    (Nat.modEq_zero_iff_dvd.mpr hd)
  rw [valid,Bool.or_eq_true,List.any_eq_true]
  exact Or.inr ⟨k % (y*g),List.mem_range.mpr (Nat.mod_lt _ (by positivity)),
    beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd (Nat.modEq_zero_iff_dvd.mp he))⟩

theorem extend {M n x y z u v g h : ℕ} (hx : 2 ≤ x) (hy : 0 < y)
    (hc : x ≤ M+3) (hr : y ≤ x+3) (he : x%2 ≠ y%2)
    (ht : x%2 = 0 ∨ x ≤ M) (ho : Odd g) (hg : g*y < 2*x) (hp : x.Coprime (g*y))
    (hv : valid x y z g h = true) (hs : watch n (x*y*z*u*v) = true)
    (ha : ordinary n M x z v = true)
    (hn : scan M n x y z u g = true) :
    scan M (n+1) y z u v h = true := by
  obtain ⟨k,hk⟩ := ho
  have hkg : k ≤ x/y := by
    apply (Nat.le_div_iff_mul_le hy).mpr
    rw [hk,add_mul,mul_assoc,one_mul] at hg
    omega
  rw [scan,List.any_eq_true]
  refine ⟨x-(y-3),List.mem_range.mpr (by omega),?_⟩
  dsimp only
  rw [show y-3+(x-(y-3)) = x by omega]
  simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,
    Bool.or_eq_true,beq_iff_eq,List.any_eq_true]
  refine ⟨⟨⟨hx,he⟩,ht⟩,k,List.mem_range.mpr (by omega),?_⟩
  rw [← hk]
  exact ⟨⟨⟨⟨⟨hg,hp.gcd_eq_one⟩,hv⟩,hs⟩,ha⟩,hn⟩

/-- Unknown future symbols contribute the factor one. -/
def clip (a : ℕ → ℕ) (e j : ℕ) := if j ≤ e then a j else 1
def edge (g : ℕ → ℕ) (e j : ℕ) := if j < e then g j else 0

variable {a b d g : ℕ → ℕ}

theorem clip_dvd (a : ℕ → ℕ) (e j : ℕ) : clip a e j ∣ a j := by
  unfold clip
  split <;> simp

theorem clipped (h : Trace a b d g)
    (j e : ℕ)
    (thin : ((a j).primeFactors ∪ (a (j+1)).primeFactors ∪
      (a (j+2)).primeFactors ∪ (a (j+3)).primeFactors ∪ (a (j+4)).primeFactors).card ≤ 4) :
    sparse (a j * a (j+1) * clip a e (j+2) * clip a e (j+3) * clip a e (j+4)) = true := by
  have h₀ := h.apos j
  have h₁ := h.apos (j+1)
  have h₂ := h.apos (j+2)
  have h₃ := h.apos (j+3)
  have h₄ := h.apos (j+4)
  have hd := Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl (a j * a (j+1))) (clip_dvd a e (j+2)))
       (clip_dvd a e (j+3))) (clip_dvd a e (j+4))
  have hp : 0 < a j * a (j+1) * a (j+2) * a (j+3) * a (j+4) := by positivity
  apply sparse_of_card (Nat.pos_of_dvd_of_pos hd hp)
  apply le_trans (Finset.card_le_card (Nat.primeFactors_mono hd hp.ne'))
  rw [Nat.primeFactors_mul (by positivity) h₄.ne', Nat.primeFactors_mul (by positivity) h₃.ne',
      Nat.primeFactors_mul (by positivity) h₂.ne', Nat.primeFactors_mul h₀.ne' h₁.ne']
  exact thin

theorem parity (h : Trace a b d g) (i : ℕ) : a i % 2 ≠ a (i+1) % 2 := by
  have hp := h.parity i
  simp only [T,Nat.mul_mod,Nat.odd_iff.mp (h.odd_cost _),one_mul,Nat.mod_mod] at hp
  omega

theorem pair (h : Trace a b d g) (j e : ℕ) :
    valid (a j) (a (j+1)) (clip a e (j+2)) (g j) (edge g e (j+1)) = true := by
  by_cases hl : j+1 < e
  · rw [clip,if_pos (by omega),edge,if_pos hl]
    have s := h.step j
    have t := h.step (j+1)
    apply valid_of_dvd (h.apos _) (h.gpos _) s.on'
    have he : a j*(d j)^2 + g j*g (j+1)*a (j+2) =
        (d j+d (j+1))*a (j+1)*g j := by
      calc
        _ = (a j*d j)*d j + g j*g (j+1)*a (j+2) := by ring
        _ = g j*(b (j+1)+g (j+1)*a (j+2))+g j*a (j+1)*d j := by
          rw [s.eq,add_mul,s.eq']
          ring
        _ = _ := by rw [← t.eq]; ring
    rw [he]
    exact Nat.mul_dvd_mul
      (Nat.mul_dvd_mul (even_iff_two_dvd.mp (s.on'.add_odd t.on')) (dvd_refl _))
      (dvd_refl _)
  · simp [valid,edge,hl]

theorem ordinary_trace (h : Trace a b d g) (i : ℕ)
    (up : ∀ j, i ≤ j → j < i+6 → a (j+1) ≤ a j+3)
    (n : ℕ) (ho : Odd (a (i+6))) :
    ordinary n (a (i+6)) (a (i+n)) (clip a (i+6) (i+n+2))
      (clip a (i+6) (i+n+4)) = true := by
  apply decide_eq_true
  rintro ⟨rfl,hl,inc,back,again⟩
  simp only [Nat.add_zero,clip,show i+2 ≤ i+6 by omega,show i+4 ≤ i+6 by omega,
    if_true] at inc back again
  have ox : Odd (a i) := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp ho; omega)
  have one : ∀ j < 6, g (i+j) = 1 := by
    intro j hj
    have u0 := up i le_rfl (by omega)
    have u1 := up (i+1) (by omega) (by omega)
    have u2 := up (i+2) (by omega) (by omega)
    have u3 := up (i+3) (by omega) (by omega)
    have u4 := up (i+4) (by omega) (by omega)
    have u5 := up (i+5) (by omega) (by omega)
    simp only [Nat.add_assoc,Nat.reduceAdd] at u1 u2 u3 u4 u5
    have hb : 2*a (i+j) ≤ 3*a (i+j+1) := by
      interval_cases j <;> norm_num [Nat.add_assoc] <;> omega
    have hg := Nat.odd_iff.mp (h.step (i+j)).odd.1
    have hgap := (h.step (i+j)).gap
    by_contra hne
    have := Nat.mul_le_mul_right (a (i+j+1)) (show 3 ≤ g (i+j) by omega)
    omega
  exact alt_short h i up ox one back again (.inl inc)

theorem witness (h : Trace a b d g) (i : ℕ)
    (up : ∀ j, i ≤ j → j < i+6 → a (j+1) ≤ a j+3)
    (thin : ∀ j, (j=i ∨ j=i+2) → ((a j).primeFactors ∪ (a (j+1)).primeFactors ∪
      (a (j+2)).primeFactors ∪ (a (j+3)).primeFactors ∪ (a (j+4)).primeFactors).card ≤ 4)
    (ho : Odd (a (i+6)))
    (top : ∀ j ≤ 6, Odd (a (i+j)) → a (i+j) ≤ a (i+6)) (n : ℕ) (hn : n ≤ 6) :
    scan (a (i+6)) n (a (i+n)) (clip a (i+6) (i+n+1))
      (clip a (i+6) (i+n+2)) (clip a (i+6) (i+n+3)) (edge g (i+6) (i+n)) = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hb : a (i+n) % 2 = 0 ∨ a (i+n) ≤ a (i+6) := by
      by_cases hp : a (i+n) % 2 = 0
      · exact Or.inl hp
      exact Or.inr (top n (by omega) (Nat.odd_iff.mpr (by omega)))
    have hc : a (i+n) ≤ a (i+6)+3 := by
      rcases hb with hb|hb
      · cases n with
        | zero =>
          have hh := h.parity_shift i 6
          rw [Nat.add_mod] at hh
          rw [Nat.add_zero] at hb
          simp only [T,Nat.mul_mod,Nat.odd_iff.mp (h.odd_cost _),one_mul,Nat.mod_mod] at hh
          have := Nat.odd_iff.mp ho
          omega
        | succ n =>
          change a (i+n+1) % 2 = 0 at hb
          change a (i+n+1) ≤ a (i+6)+3
          have hh := parity h (i+n)
          have ht := top n (by omega) (Nat.odd_iff.mpr (by omega))
          have hu := up (i+n) (by omega) (by omega)
          omega
      · omega
    have hi := ih (by omega)
    rw [clip,if_pos (by omega),edge,if_pos (by omega)] at hi
    refine extend (h.two _) (h.apos _) hc (up (i+n) (by omega) (by omega)) (parity h (i+n)) hb
      (h.step (i+n)).odd.1 (h.step _).gap (h.step _).reduced (pair h (i+n) (i+6))
      ?_ (ordinary_trace h i up n ho) hi
    unfold watch
    split
    · exact clipped h (i+n) (i+6) (thin (i+n) (by omega))
    · rfl

end LowSearch

open LowSearch

theorem low {a b d g : ℕ → ℕ} (h : Trace a b d g) (i : ℕ)
    (up : ∀ j, i ≤ j → j < i+6 → a (j+1) ≤ a j+3)
    (thin : ∀ j, (j=i ∨ j=i+2) → ((a j).primeFactors ∪ (a (j+1)).primeFactors ∪
      (a (j+2)).primeFactors ∪ (a (j+3)).primeFactors ∪ (a (j+4)).primeFactors).card ≤ 4)
    (ho : Odd (a (i+6))) (hl : 15 ≤ a (i+6)) (hb : a (i+6) ≤ 130)
    (top : ∀ j ≤ 6, Odd (a (i+j)) → a (i+j) ≤ a (i+6)) : False := by
  have hw := witness h i up thin ho top 6 le_rfl
  simp only [clip,edge,show ¬ i+6+1 ≤ i+6 by omega,show ¬ i+6+2 ≤ i+6 by omega,
    show ¬ i+6+3 ≤ i+6 by omega,lt_self_iff_false,if_false] at hw
  have hm := Nat.odd_iff.mp ho
  have hf : found = true := by
    rw [found,List.any_eq_true]
    refine ⟨(a (i+6)-15)/2,List.mem_range.mpr (by omega),?_⟩
    dsimp only
    rw [show 15 + 2*((a (i+6)-15)/2) = a (i+6) by omega]
    exact hw
  rw [checked] at hf
  contradiction

end OddGreedy.Four

#print axioms OddGreedy.Four.LowSearch.checked
#print axioms OddGreedy.Four.low
