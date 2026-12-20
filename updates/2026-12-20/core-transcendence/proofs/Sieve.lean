import IntersectionDecode

/-!
# Checking excluded windows at ceiling 33

Use d = h k, where h is the least positive integer whose square is
divisible by the cancellation g. Then the input and output denominators
are polynomials in k, even at primes dividing g. The bit in position
r of a natural number represents the possible residue r.
-/

namespace OddGreedy.Sieve
open Forced

def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && every f n

lemma every_iff {f : ℕ → Bool} {n : ℕ} :
    every f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    rw [every,Bool.and_eq_true,ih]
    exact ⟨fun ⟨h,h'⟩ i hi => if e : i = n then e.symm ▸ h else h' i (by omega),
      fun h => ⟨h n (by omega), fun i hi => h i (by omega)⟩⟩

def root (g : ℕ) := if g % 9 == 0 then g / 3 else if g == 25 then 5 else g

lemma factor {g d : ℕ} (hg : g < 33) (ho : Odd g) (hd : g ∣ d*d) :
    root g ∣ d ∧ root g * root g = g * (root g * root g / g) := by
  have test : every (fun g => g%2 == 0 ||
      (root g * root g == g * (root g * root g / g) && g % root g == 0 &&
       every (fun d => d*d%g != 0 || d%root g == 0) g)) 33 = true := by decide +kernel
  have ht := every_iff.mp test g hg
  simp only [Nat.odd_iff.mp ho, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    one_ne_zero, false_or, every_iff, bne_iff_ne] at ht
  refine ⟨Nat.dvd_of_mod_eq_zero ?_,ht.1.1⟩
  have he := ht.2 (d%g) (Nat.mod_lt _ ho.pos)
  rw [← Nat.mul_mod, Nat.mod_eq_zero_of_dvd hd,
    Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero ht.1.2)] at he
  exact he.resolve_left (not_not.mpr rfl)

structure Trace (u v d q : ℕ → ℕ) : Prop where
  lo : ∀ i, 2 ≤ u i
  hi : ∀ i, u i ≤ 33
  step : ∀ i, Step (u i) (v i) (u (i+1)) (v (i+1)) (d i) (q i)

variable {u v d q : ℕ → ℕ}

lemma Trace.bounds (t : Trace u v d q) (i : ℕ) :
    q i < u i ∧ q i < 33 ∧ (u i + u (i+1))%2 = 1 := by
  have h := t.step i
  have := h.gap
  have := Nat.mul_le_mul_left (q i) (t.lo (i+1))
  have := t.hi i
  have he := congrArg (· % 2) h.eq
  rw [Nat.add_mod,Nat.mul_mod,Nat.odd_iff.mp h.on',Nat.odd_iff.mp h.ob,
    Nat.mul_mod (q i),Nat.odd_iff.mp h.odd.1] at he
  omega

def weight (g : ℕ) := root g * root g / g

lemma Trace.poly (t : Trace u v d q) (i : ℕ) :
    ∃ k : ℕ, Odd k ∧ u i * root (q i) * k = v i + q i * u (i+1) ∧
      u i * weight (q i) * k * k = v (i+1) + u (i+1) * root (q i) * k := by
  have h := t.step i
  have he : u i * (d i * d i) = q i * (v (i+1) + u (i+1)*d i) := by
    rw [← mul_assoc,h.eq,add_mul,h.eq',mul_add,mul_assoc]
  have hd : q i ∣ d i * d i :=
    (Nat.coprime_mul_iff_right.mp h.reduced).1.symm.dvd_of_dvd_mul_left ⟨_,he⟩
  obtain ⟨⟨k,hk⟩,hr⟩ := factor (t.bounds i).2.1 h.odd.1 hd
  have ho := h.on'
  rw [hk] at ho he
  refine ⟨k,ho.of_dvd_nat (dvd_mul_left _ _),by rw [mul_assoc,← hk,h.eq],?_⟩
  apply Nat.mul_left_cancel h.odd.1.pos
  rw [mul_assoc (u (i+1)),← he]
  unfold weight
  calc
    _ = u i * (q i * (root (q i) * root (q i) / q i)) * k * k := by ring
    _ = _ := by rw [← hr]; ring

/-- Low six bits of a digit store u, the next six store g. -/
def window (u q : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => u i
  | n+1 => u i + 64*q i + 4096 * window u q (i+1) n

def headA (w : ℕ) := w % 64
def headG (w : ℕ) := w / 64 % 64
def headC (w : ℕ) := w / 4096 % 64

lemma Trace.digits (t : Trace u v d q) (i n : ℕ) :
    let w := window u q i (n+1)
    headA w = u i ∧ headG w = q i ∧ headC w = u (i+1) ∧
    w / 4096 = window u q (i+1) n ∧ w % 4096 = u i + 64*q i := by
  have := t.hi i
  have := (t.bounds i).2.1
  have := t.hi (i+1)
  dsimp only [headA,headG,headC,window]
  cases n <;> simp only [window] <;> omega

def pairBad (w : ℕ) : Bool :=
  let c := headC w
  every (fun j =>
    let k := 2*j+1
    (headA w * weight (headG w) * k * k +
      headG (w/4096) * headC (w/4096)) % (2*c) != 0) c

lemma Trace.pair (t : Trace u v d q) (i n : ℕ) :
    pairBad (window u q i (n+2)) ≠ true := by
  have h := t.digits i (n+1)
  have f := t.digits (i+1) n
  obtain ⟨k,ok,_,he⟩ := t.poly i
  have s := t.step (i+1)
  let c := u (i+1)
  let A := u i * weight (q i)
  let E := q (i+1) * u (i+2)
  have dv : 2*c ∣ A*k*k+E := by
    have eq : A*k*k+E = (d (i+1)+root (q i)*k)*c := by
      unfold A E c
      rw [he, add_mul,mul_comm (d _),s.eq]
      ring
    rw [eq]
    have hk : Odd (root (q i) * k) := by
      have hr := (t.step i).odd.1
      have ht : Odd (root (q i)) := by
        apply hr.of_dvd_nat
        have : ∀ g : Fin 33, root g.val ∣ g.val := by decide +kernel
        exact this ⟨_,(t.bounds i).2.1⟩
      exact ht.mul ok
    exact Nat.mul_dvd_mul (s.on'.add_odd hk).two_dvd dvd_rfl
  intro bad
  simp only [pairBad,h.1,h.2.1,h.2.2.1,h.2.2.2.1,f.2.1,f.2.2.1,every_iff,bne_iff_ne] at bad
  obtain ⟨j,rfl⟩ := ok
  have hj : 2*(j%c)+1 ≡ 2*j+1 [MOD 2*c] :=
    ((Nat.mod_modEq j c).mul_left' 2).add_right _
  have hm := (((hj.mul_left A).mul hj).add_right E)
  exact bad _ (Nat.mod_lt j (show 0 < c from lt_of_lt_of_le (by decide) (t.lo _)))
    (Eq.trans hm (Nat.mod_eq_zero_of_dvd dv))

def diff (m x z : ℕ) := (x + m - z%m) % m

lemma residue {m a b x y : ℕ} (hm : 0 < m)
    (he : x ≡ a+b [MOD m]) (hy : y ≡ b [MOD m]) : diff m x y = a%m := by
  have h : x + m - y%m + y%m = x + m :=
    Nat.sub_add_cancel (by have := Nat.mod_lt y hm; omega)
  apply Nat.ModEq.add_right_cancel ((Nat.mod_modEq y m).trans hy)
  rw [h]
  exact (show x + m ≡ x [MOD m] by simp [Nat.ModEq]).trans he

/-- Image of the bit mask S under one possible residue of k. -/
def imageBit (m w S j : ℕ) : ℕ :=
  let a := headA w
  let c := headC w
  let g := headG w
  let k := 2*j+1
  let x := diff m (a*root g*k) (g*c)
  let y := diff m (a*weight g*k*k) (c*root g*k)
  if S.testBit x && y.gcd ((2*c).gcd m) == 1 then 1 <<< y else 0

def unionBits (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => f n ||| unionBits f n

lemma union_mem {f : ℕ → ℕ} {n j k : ℕ} (hj : j < n)
    (h : (f j).testBit k = true) : (unionBits f n).testBit k = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [unionBits,Nat.testBit_or,Bool.or_eq_true]
    by_cases e : j = n
    · subst j; exact Or.inl h
    exact Or.inr (ih (by omega))

def period (m : ℕ) := if m%2 = 0 then m / 2 else m

lemma cover {m : ℕ} (hm : 0 < m) (j : ℕ) :
    ∃ t < period m, 2*t+1 ≡ 2*j+1 [MOD m] := by
  unfold period
  split
  · refine ⟨j%(m/2),Nat.mod_lt _ (by omega),?_⟩
    exact (((Nat.mod_modEq j (m/2)).mul_left' 2).add_right 1).of_dvd
      (dvd_of_eq (by omega))
  exact ⟨j%m,Nat.mod_lt _ hm,((Nat.mod_modEq j m).mul_left 2).add_right _⟩

def run (m w S : ℕ) : ℕ → ℕ
  | 0 => S
  | n+1 => run m (w / 4096) (unionBits (imageBit m w S) (period m)) n

lemma Trace.image (t : Trace u v d q) (i n : ℕ) {m S : ℕ}
    (hm : 0 < m) (hs : S.testBit (v i % m) = true) :
    (unionBits (imageBit m (window u q i (n+1)) S) (period m)).testBit (v (i+1) % m) = true := by
  obtain ⟨k,⟨j,rfl⟩,hi,ho⟩ := t.poly i
  have h := t.digits i n
  obtain ⟨z,hz,hj⟩ := cover hm j
  have hx := residue hm ((hj.mul_left (u i * root (q i))).trans (congrArg (· % m) hi))
    (Nat.ModEq.refl (q i * u (i+1)))
  have hy := residue hm (((hj.mul_left (u i * weight (q i))).mul hj).trans (congrArg (· % m) ho))
    (hj.mul_left (u (i+1)*root (q i)))
  have hcop : (2*u (i+1)).Coprime (v (i+1)) :=
    Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_two_left.mpr (t.step i).odd.2,(t.step i).ce⟩
  have hc : Nat.gcd (v (i+1)%m) ((2*u (i+1)).gcd m) = 1 := by
    rw [((Nat.mod_modEq _ m).of_dvd (Nat.gcd_dvd_right _ _)).gcd_eq]
    exact hcop.symm.of_dvd_right (Nat.gcd_dvd_left _ _)
  apply union_mem hz
  simp only [imageBit,h.1,h.2.1,h.2.2.1,hx,hy,hs,hc,beq_self_eq_true,Bool.and_self,
    if_true,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_self]

lemma Trace.survives (t : Trace u v d q) (i n : ℕ) {m S : ℕ}
    (hm : 0 < m) (hs : S.testBit (v i % m) = true) :
    run m (window u q i n) S n ≠ 0 := by
  induction n generalizing i S with
  | zero => intro e; rw [run] at e; simp [e] at hs
  | succ n ih =>
    rw [run,(t.digits i n).2.2.2.1]
    exact ih (i+1) (t.image i n hm hs)

def blocked (m w n : ℕ) : Bool :=
  if m == 1 then pairBad w else m != 0 && run m w ((1 <<< m)-1) n == 0

theorem Trace.sound (t : Trace u v d q) (m i n : ℕ) :
    blocked m (window u q i (n+2)) (n+2) ≠ true := by
  unfold blocked
  split
  · exact t.pair i n
  intro eq
  simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at eq
  obtain ⟨hp,h⟩ := eq
  apply t.survives i _ (Nat.pos_of_ne_zero hp) _ h
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (Nat.mod_lt _ (Nat.pos_of_ne_zero hp))

end OddGreedy.Sieve
