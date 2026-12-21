import UnitWindows
import Box42

/-! Extended from ref-lane1-cycles. -/

/- # The five exact return recurrences and their square divisors -/

namespace OddGreedy.PowerTest.Returns
open Box42 OddGreedy.PowerTest.Dyadic
set_option maxHeartbeats 1200000

def modulus (r : ℕ) : ℕ :=
  match r with
  | 0 => 2288
  | 1 => 936700
  | 2 => 89623456
  | 3 => 1531800
  | _ => 1118880

def mass (r : ℕ) : ℕ :=
  match r with
  | 0 => 19512
  | 1 => 8042392
  | 2 => 757005177
  | 3 => 12703453
  | _ => 9272911

def weight (r k : ℕ) := modulus r / cycle r k
def cost (r k : ℕ) := modulus r / (cycle r k * cycle r (k+1))
def total (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => total r k + cost r k * cycle r k ^ 2

variable {r : ℕ} {b : ℕ → ℕ}

lemma tables (hr : r < 5) (k : ℕ) :
    weight r k * cycle r k = modulus r ∧
    cost r k * cycle r k = weight r (k+1) ∧
    cost r k * cycle r (k+1) = weight r k ∧
    (cycle r k).Coprime (cycle r (k+1)) := by
  have h : ∀ s : Fin 5, ∀ i : Fin 8, weight s i * cycle s i = modulus s ∧
      cost s i * cycle s i = weight s (i.val+1) ∧
      cost s i * cycle s (i.val+1) = weight s i ∧
      (cycle s i).Coprime (cycle s (i.val+1)) := by decide +kernel
  have hh := h ⟨r,hr⟩ ⟨k%8,by omega⟩
  dsimp only at hh
  unfold weight cost at hh ⊢
  rwa [mod_eight,← mod_eight r (k%8+1),show (k%8+1)%8 = (k+1)%8 by omega,mod_eight] at hh

lemma letter_dvd (hr : r < 5) (k : ℕ) : cycle r k ∣ modulus r :=
  ⟨weight r k,by rw [mul_comm,(tables hr k).1]⟩

lemma initial (hr : r < 5) : 0 < weight r 0 ∧ weight r 0 ∣ modulus r ∧
    286 ≤ 128*cap (cycle r) 0 ^ 3 ∧ total r 8 = mass r := by
  interval_cases r <;> decide +kernel

lemma pathLaw (h : Path (cycle r) b) (i k : ℕ) :
    cycle r k * b (8*i+(k+1)) = b (8*i+k) * (b (8*i+k) + cycle r (k+1)) := by
  simpa only [Nat.add_assoc,Box42.phase] using h.law (8*i+k)

lemma pathDivides (hr : r < 5) (h : Path (cycle r) b) {i j : ℕ} (hij : i ≤ j) : b i ∣ b j := by
  have ha := (properties _ hr).1
  induction j,hij using Nat.le_induction with
  | base => exact dvd_rfl
  | succ j _ ih =>
    obtain ⟨d,_,_,_,he⟩ := h.label ha j
    exact ih.trans ⟨d,he⟩

lemma pathLocal (hr : r < 5) (h : Path (cycle r) b) (i : ℕ) : (b i).Coprime (cycle r i) := by
  have hc := (tables hr i).2.2.2
  apply Nat.coprime_iff_gcd_eq_one.mpr
  have hl := Nat.gcd_dvd_left (b i) (cycle r i)
  have hu := Nat.gcd_dvd_right (b i) (cycle r i)
  have hd := (Nat.dvd_add_iff_right hl).mpr (hu.trans (h.div i))
  exact Nat.eq_one_of_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hu hd)

lemma pathUnit (hr : r < 5) (h : Path (cycle r) b) (i : ℕ) : (b i).Coprime (modulus r) := by
  have hc (s : ℕ) : (b i).Coprime (cycle r s) := by
    have hu := pathLocal hr h (8*i+s)
    rw [Box42.phase] at hu
    exact hu.of_dvd_left (pathDivides hr h (by omega))
  have hh := (((((((hc 0).mul_right (hc 1)).mul_right (hc 2)).mul_right (hc 3)).mul_right
    (hc 4)).mul_right (hc 5)).mul_right (hc 6)).mul_right (hc 7)
  exact hh.of_dvd_right (by interval_cases r <;> decide +kernel)

lemma law (h : Chain (cycle r) b) (i k : ℕ) :
    cycle r k * b (8*i+(k+1)) = b (8*i+k) * (b (8*i+k) + cycle r (k+1))  := by
  simpa only [Nat.add_assoc,Box42.phase] using h.law (8*i+k)

lemma divides (hr : r < 5) (h : Chain (cycle r) b) {i j : ℕ} (hij : i ≤ j) : b i ∣ b j :=
  pathDivides hr (h.path (properties r hr).1) hij

lemma unit (hr : r < 5) (h : Chain (cycle r) b) (i : ℕ) : (b i).Coprime (modulus r) :=
  pathUnit hr (h.path (properties r hr).1) i

lemma strict (hr : r < 5) (h : Chain (cycle r) b) : StrictMono b := by
  have ha := (properties _ hr).1
  apply strictMono_nat_of_lt_succ
  intro i
  obtain ⟨d,_,hd,_,he⟩ := (h.path ha).label ha i
  rw [he]
  simpa using Nat.mul_lt_mul_of_pos_left (show 1 < d by omega) (h.adm i).2.1.pos

lemma increasing (hr : r < 5) (h : Chain (cycle r) b) : StrictMono (point b) :=
  fun _ _ he => strict hr h (Nat.mul_lt_mul_of_pos_left he (by decide : 0 < 8))

lemma margin (hr : r < 5) (h : Chain (cycle r) b) (i : ℕ) : 286 ≤ point b i :=
  (initial hr).2.2.1.trans ((h.adm 0).1.trans ((strict hr h).monotone (Nat.zero_le _)))

lemma total_add (r i k : ℕ) : total r (8*i+k) = total r (8*i) + total r k := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [← Nat.add_assoc,total,ih,total]
    unfold cost
    simp only [Nat.add_assoc,Box42.phase]

lemma sum_mass (hr : r < 5) (i : ℕ) : total r (8*i) = mass r*i := by
  induction i with
  | zero => simp [total]
  | succ i ih => rw [Nat.mul_succ,total_add,ih,Nat.mul_succ,(initial hr).2.2.2]

lemma telescope (hr : r < 5) (h : Chain (cycle r) b) (i k : ℕ) :
    weight r (k+1) * b (8*i+(k+1)) =
      weight r k * b (8*i+k) + cost r k * b (8*i+k)^2 := by
  rw [← (tables hr k).2.1,← (tables hr k).2.2.1,mul_assoc,law h]
  ring

lemma expansion (hr : r < 5) (h : Chain (cycle r) b) (i k : ℕ) :
    ∃ w, weight r k * b (8*i+k) = weight r 0*point b i + (point b i)^2 * w ∧
      cycle r 0 ^ 2*w ≡ total r k [MOD point b i] := by
  let x := point b i
  have hp : 0 < x := (h.adm _).2.1.pos
  have hu : x.Coprime (modulus r) := unit hr h _
  induction k with
  | zero => exact ⟨0,by rw [mul_zero,add_zero]; rfl,by rw [mul_zero,total]⟩
  | succ k ih =>
    obtain ⟨w,hw,hc⟩ := ih
    obtain ⟨e,he⟩ := divides hr h (Nat.le_add_right (8*i) k)
    change b (8*i+k) = x*e at he
    change weight r k * b (8*i+k) = weight r 0*x + x^2*w at hw
    have hn : weight r k * e = weight r 0 + x*w := by
      apply Nat.mul_left_cancel hp
      rw [he] at hw
      linear_combination (norm := ring) hw
    have hl : weight r k * e ≡ weight r 0 [MOD x] := by rw [hn]; simp [Nat.ModEq]
    have hm : cycle r 0*e ≡ cycle r k [MOD x] := by
      apply Nat.ModEq.cancel_left_of_coprime
        (hu.of_dvd_right (show weight r k ∣ modulus r from ⟨_,(tables hr k).1.symm⟩)).gcd_eq_one
      rw [mul_left_comm,(tables hr k).1,← (tables hr 0).1,mul_comm (weight r 0)]
      exact hl.mul_left _
    refine ⟨w+cost r k*e^2,?_,?_⟩
    · rw [telescope hr h,hw,he]
      change _ = weight r 0*x+x^2*_
      ring
    rw [mul_add,total]
    apply hc.add
    convert (hm.pow 2).mul_left (cost r k) using 1
    ring

/-- Full turns give a square divisor with the first residue of its quotient. -/
theorem turns (hr : r < 5) (h : Chain (cycle r) b) (i l : ℕ) :
    ∃ w, point b (i+l) = point b i + point b i ^ 2 * w ∧
      cycle r 0 ^ 2 * (weight r 0 * w) ≡ mass r*l [MOD point b i] := by
  obtain ⟨w,hw,hc⟩ := expansion hr h i (8*l)
  have hw₀ : weight r (8*l) = weight r 0 := congrArg (fun k => modulus r / k) (Box42.phase r l 0)
  rw [hw₀] at hw
  rw [sum_mass hr] at hc
  have hu := ((unit hr h (8*i)).of_dvd_right (initial hr).2.1).symm.pow_right 2
  have hd : weight r 0 ∣ point b i ^ 2 * w :=
    (Nat.dvd_add_iff_right (dvd_mul_right (weight r 0) (point b i))).mpr
      (show weight r 0 ∣ weight r 0 * point b i + point b i ^ 2 * w by rw [← hw]; exact dvd_mul_right _ _)
  obtain ⟨u,rfl⟩ := hu.dvd_of_dvd_mul_left hd
  refine ⟨u,?_,hc⟩
  apply Nat.mul_left_cancel (initial hr).1
  change weight r 0 * b (8*(i+l)) = _
  rw [mul_add 8,hw,mul_add]
  ring

lemma square_dvd (hr : r < 5) (h : Chain (cycle r) b) {i j : ℕ} (hij : i < j) :
    point b i ^ 2 ∣ point b j - point b i := by
  obtain ⟨w,he,_⟩ := turns hr h i (j-i)
  rw [Nat.add_sub_of_le hij.le] at he
  rw [he,Nat.add_sub_cancel_left]
  exact dvd_mul_right _ _

end OddGreedy.PowerTest.Returns


/-
# A conservative modular test with precision gains at critical points

At a known x modulo m, the numerator is known modulo m gcd(m,2x+c).
Every inverse is checked before use. Failed precision or inverse checks
keep the input in the sieve.
-/

namespace OddGreedy.PowerTest.Returns
open Box42 Sieve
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

lemma pathProbe (hr : r < 5) (h : Path (cycle r) b) (hp : p.Prime)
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
      have hu := hp.coprime_iff_not_dvd.mp ((pathUnit hr h (8*i+k)).symm.of_dvd_left hd)
      have hx : x ≡ b (8*i+k) [MOD m] := Nat.mod_modEq _ _
      have ha : a ∣ b (8*i+k) + c := by
        simpa only [Nat.add_assoc,Box42.phase] using (h.div (8*i+k))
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
          rw [← pathLaw h,← mul_assoc,mul_comm u]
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

lemma probe_ok (hr : r < 5) (h : Chain (cycle r) b) (hp : p.Prime)
    (hd : p ∣ modulus r) (i k m n : ℕ) :
    probe r p k m (b (8*i+k)%m) n = true :=
  pathProbe hr (h.path (properties r hr).1) hp hd i k m n

/-- Test all lifts of allowed residues at the next precision. -/
def liftCheck (r p m n : ℕ) (s : List ℕ) (f : ℕ → Bool) :=
  s.all fun x => every (fun j =>
    let y := x + m*j
    !(probe r p 0 (m*p) y n) || f y) p

lemma lift_ok (hr : r < 5) (h : Chain (cycle r) b) (hp : p.Prime) (hd : p ∣ modulus r)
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


/-
# Exact expansion on the regular part of the symbol primes

The local code records the eight phase residues. Removing the prime-to-code
part of the leading factors gives the exact depth of a matching prefix.
-/

namespace OddGreedy.PowerTest.Returns
open Box42 Sieve OddGreedy.PowerTest.Dyadic
set_option maxHeartbeats 1600000

def regularPrimes (r : ℕ) : List ℕ :=
  match r with
  | 0 => [11,13]
  | 1 => [5,17,19,29]
  | 2 => [13,19,29]
  | 3 => [3,5,23,37]
  | _ => [37]

def base (r : ℕ) := (regularPrimes r).prod

def leading (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => leading r k * cycle r k

def active (r k : ℕ) := Nat.gcd (leading r k) (base r^6)

def gain (r : ℕ) := active r 8
def boundary (r : ℕ) := base r * active r 7

def regularCheck (r p : ℕ) := every (fun k =>
  every (fun x => (2*x+cycle r (k+1))%p != 0 || !(probe r p k p x 16)) p) 8

set_option maxHeartbeats 0 in
lemma checked : ∀ r : Fin 5, (regularPrimes r).all (fun p =>
    decide (p.Prime ∧ p ∣ modulus r) && regularCheck r p) = true := by decide +kernel

variable {r i j p : ℕ} {b : ℕ → ℕ}

theorem constants :
    (base 0, gain 0, boundary 0) = (143,20449,224939) ∧
    (base 1, gain 1, boundary 1) = (46835,1890963125,5209603409375) ∧
    (base 2, gain 2, boundary 2) = (7163,207727,51308569) := by decide +kernel

lemma pathRegular (hr : r < 5) (h : Path (cycle r) b) (i k : ℕ) (hk : k < 8)
    (hp : p ∈ regularPrimes r) :
    p.Prime ∧ ¬ p ∣ 2*b (8*i+k)+cycle r (k+1) := by
  have hh := List.all_eq_true.mp (checked ⟨r,hr⟩) _ hp
  simp only [Bool.and_eq_true] at hh
  obtain ⟨hu,hc⟩ := hh
  obtain ⟨hp',hd⟩ := of_decide_eq_true hu
  have hw := pathProbe hr h hp' hd i k p 16
  have hg := every_iff.mp (every_iff.mp hc k hk) _ (Nat.mod_lt (b (8*i+k)) hp'.pos)
  simp only [hw,Bool.not_true,Bool.or_false,bne_iff_ne] at hg
  refine ⟨hp',fun h' => hg ?_⟩
  have he := ((Nat.mod_modEq (b (8*i+k)) p).mul_left 2).add_right (cycle r (k+1))
  exact Nat.mod_eq_zero_of_dvd ((he.dvd_iff dvd_rfl).mpr h')

lemma regular (hr : r < 5) (h : Chain (cycle r) b) (i k : ℕ) (hk : k < 8)
    (hp : p ∈ regularPrimes r) :
    p.Prime ∧ ¬ p ∣ 2*b (8*i+k)+cycle r (k+1) :=
  pathRegular hr (h.path (properties r hr).1) i k hk hp

def gap (b : ℕ → ℕ) (i j k : ℕ) := b (8*j+k) - b (8*i+k)
def chord (r : ℕ) (b : ℕ → ℕ) (i j k : ℕ) := b (8*i+k) + b (8*j+k) + cycle r (k+1)
def chords (r : ℕ) (b : ℕ → ℕ) (i j : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => chords r b i j k * chord r b i j k

def matchBlock (m : ℕ) (b : ℕ → ℕ) (i j : ℕ) :=
  ∀ k < 8, b (8*i+k) ≡ b (8*j+k) [MOD m]

lemma secant_eq (hr : r < 5) (h : Chain (cycle r) b) (hij : i < j) (k : ℕ) :
    cycle r k * gap b i j (k+1) = chord r b i j k * gap b i j k := by
  have hh (l : ℕ) := Nat.sub_add_cancel (strict hr h (by omega : 8*i+l < 8*j+l)).le
  unfold gap chord
  linear_combination (norm := ring) law h j k - law h i k +
    cycle r k * hh (k+1) - (b (8*i+k)+b (8*j+k)+cycle r (k+1)) * hh k

lemma product_eq (hr : r < 5) (h : Chain (cycle r) b) (hij : i < j) (k : ℕ) :
    leading r k * gap b i j k = chords r b i j k * gap b i j 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [leading,chords,mul_assoc,secant_eq hr h hij,mul_left_comm,ih]
    ring

lemma cop_prod {x : ℕ} {S : List ℕ} (hc : ∀ p ∈ S, x.Coprime p) : x.Coprime S.prod := by
  induction S with
  | nil => simp
  | cons p S ih =>
    rw [List.prod_cons]
    exact (hc _ (by simp)).mul_right (ih (fun q hq => hc _ (by simp [hq])))

lemma chords_unit (hr : r < 5) (h : Chain (cycle r) b)
    (hm : matchBlock (base r) b i j) (k : ℕ) (hk : k ≤ 8) :
    (chords r b i j k).Coprime (base r) := by
  induction k with
  | zero => exact Nat.coprime_one_left _
  | succ k ih =>
    rw [chords]
    apply (ih (by omega)).mul_left
    apply cop_prod
    intro p hp
    obtain ⟨hp',hreg⟩ := regular hr h i k hk hp
    have hd : p ∣ base r := List.dvd_prod hp
    have he : 2*b (8*i+k)+cycle r (k+1) ≡ chord r b i j k [MOD p] := by
      rw [two_mul]
      exact (((hm k hk).of_dvd hd).add_left _).add_right _
    exact (hp'.coprime_iff_not_dvd.mpr fun hd' => hreg ((he.dvd_iff dvd_rfl).mpr hd')).symm

lemma factors (hr : r < 5) (k : ℕ) (hk : k ≤ 8) :
    0 < active r k ∧ active r k ∣ base r ^ 6 ∧
      (leading r k / active r k).Coprime (base r) ∧
      active r k * (leading r k / active r k) = leading r k := by
  have hh : ∀ r : Fin 5, ∀ k : Fin 9, 0 < active r k ∧ active r k ∣ base r ^ 6 ∧
      (leading r k / active r k).Coprime (base r) ∧
      active r k * (leading r k / active r k) = leading r k := by decide +kernel
  exact hh ⟨r,hr⟩ ⟨k,by omega⟩

lemma transport (hr : r < 5) (h : Chain (cycle r) b) (hij : i < j)
    (k : ℕ) (hk : k ≤ 8) {m e : ℕ} (hd : m ∣ base r^e) :
    (active r k * m ∣ gap b i j 0 → m ∣ gap b i j k) ∧
    (matchBlock (base r) b i j → m ∣ gap b i j k → active r k * m ∣ gap b i j 0) := by
  obtain ⟨hp,ha,hu,he⟩ := factors hr k hk
  constructor
  · intro hv
    apply ((hu.pow_right e).of_dvd_right hd).symm.dvd_of_dvd_mul_left
    apply (Nat.mul_dvd_mul_iff_left hp).mp
    rw [← mul_assoc,he,product_eq hr h hij]
    exact dvd_mul_of_dvd_right hv _
  intro hm hv
  have hc := chords_unit hr h hm k hk
  apply (((hc.pow_right 6).of_dvd_right ha).mul_right
    ((hc.pow_right e).of_dvd_right hd)).symm.dvd_of_dvd_mul_left
  rw [← product_eq hr h hij]
  exact Nat.mul_dvd_mul ⟨_,he.symm⟩ hv

lemma match_iff (hr : r < 5) (h : Chain (cycle r) b) (hij : i < j) :
    matchBlock (base r) b i j ↔ boundary r ∣ point b j - point b i := by
  have hh (k) := transport hr h hij k
  have hd : base r ∣ base r ^ 1 := by simp
  have hv (k) : b (8*i+k) ≡ b (8*j+k) [MOD base r] ↔ base r ∣ gap b i j k :=
    Nat.modEq_iff_dvd' (strict hr h (by omega : 8*i+k < 8*j+k)).le
  rw [boundary,mul_comm]
  constructor
  · intro hm
    exact (hh 7 (by decide) hd).2 hm ((hv 7).mp (hm 7 (by decide)))
  intro hm k hk
  have ht : active r k ∣ active r 7 := by
    have hu : ∀ r : Fin 5, ∀ k : Fin 8, active r k ∣ active r 7 := by decide +kernel
    exact hu ⟨r,hr⟩ ⟨k,hk⟩
  exact (hv k).mpr ((hh k hk.le hd).1 ((Nat.mul_dvd_mul_right ht _).trans hm))

lemma code_dvd (hr : r < 5) (k : ℕ) : boundary r * gain r ^ k ∣ base r ^ (1+6+6*k) := by
  rw [pow_add,pow_add,pow_one,pow_mul]
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul_left _ (factors hr 7 (by decide)).2.1)
    (pow_dvd_pow_of_dvd (factors hr 8 le_rfl).2.1 _)

theorem prefix_iff (hr : r < 5) (h : Chain (cycle r) b) (hij : i < j) (k : ℕ) :
    (∀ u < k+1, matchBlock (base r) b (i+u) (j+u)) ↔
      boundary r * gain r ^ k ∣ point b j - point b i := by
  induction k generalizing i j with
  | zero => simp [match_iff hr h hij]
  | succ k ih =>
    have split : (∀ u < k+1+1, matchBlock (base r) b (i+u) (j+u)) ↔
        matchBlock (base r) b i j ∧ ∀ u < k+1, matchBlock (base r) b (i+1+u) (j+1+u) := by
      constructor
      · intro hm
        exact ⟨hm 0 (by omega),fun u hu => by
          rw [show i+1+u = i+(u+1) by omega,show j+1+u = j+(u+1) by omega]
          exact hm _ (by omega)⟩
      rintro ⟨hm,hn⟩ (_|u) hu
      · exact hm
      rw [show i+(u+1) = i+1+u by omega,show j+(u+1) = j+1+u by omega]
      exact hn _ (by omega)
    rw [split,ih (by omega : i+1 < j+1),pow_succ',mul_left_comm]
    have ht := transport hr h hij 8 le_rfl (code_dvd hr k)
    have step : gap b i j 8 = point b (j+1) - point b (i+1) := by simp [gap,point,Nat.mul_succ]
    rw [step] at ht
    exact ⟨fun hh => ht.2 hh.1 hh.2,fun hd =>
      ⟨(match_iff hr h hij).mpr ((dvd_mul_of_dvd_right (dvd_mul_right _ _) _).trans hd),ht.1 hd⟩⟩

end OddGreedy.PowerTest.Returns


/- # Kernel verification of finite CRT exclusions -/

namespace OddGreedy.PowerTest.Returns
open Box42 Sieve
set_option maxHeartbeats 1300000
variable {r p : ℕ} {b : ℕ → ℕ}

def cover (r m : ℕ) (s : List ℕ) := ∀ b, Chain (cycle r) b → b 0%m ∈ s

lemma seed (r : ℕ) : cover r 1 [0] := fun b _ => by simp [Nat.mod_one]

lemma refine_cover (hr : r < 5) (hp : p.Prime) (hd : p ∣ modulus r)
    {m : ℕ} (hm : 0 < m) {s : List ℕ} (hs : cover r m s) (n : ℕ) (z : List ℕ)
    (hc : liftCheck r p m n s (fun y => z.contains y) = true) :
    cover r (m*p) z := by
  intro b h
  exact List.contains_iff_mem.mp (lift_ok hr h hp hd hm (hs b h) hc)

def crt (m n u v a b : ℕ) := (u*a+v*b)%(m*n)
def merge (m n u v : ℕ) (s z : List ℕ) :=
  s.flatMap (fun x => z.map (fun y => crt m n u v x y))

lemma merged {m n : ℕ} {s z : List ℕ} (hs : cover r m s) (hz : cover r n z)
    (u v : ℕ) (hc : m.Coprime n ∧ u ≡ 1 [MOD m] ∧ v ≡ 0 [MOD m] ∧
      u ≡ 0 [MOD n] ∧ v ≡ 1 [MOD n]) :
    cover r (m*n) (merge m n u v s z) := by
  intro b h
  obtain ⟨hm,hu,hv,hu',hv'⟩ := hc
  apply List.mem_flatMap.mpr
  refine ⟨_,hs b h,List.mem_map.mpr ⟨_,hz b h,?_⟩⟩
  change u*(b 0%m)+v*(b 0%n) ≡ b 0 [MOD m*n]
  apply (Nat.modEq_and_modEq_iff_modEq_mul hm).mp
  exact ⟨by simpa using (hu.mul (Nat.mod_modEq (b 0) m)).add (hv.mul_right (b 0%n)),
    by simpa using (hu'.mul_right (b 0%m)).add (hv'.mul (Nat.mod_modEq (b 0) n))⟩

def replayPrime (r : ℕ) := if r = 0 then 13 else if r < 3 then 29 else 37

def replay (r x : ℕ) :=
  let p := replayPrime r
  probe r p 0 (p^14) (x%(p^14)) 112

lemma replay_ok (hr : r < 5) (h : Chain (cycle r) b) : replay r (b 0) = true := by
  have hp : (replayPrime r).Prime ∧ replayPrime r ∣ modulus r := by
    interval_cases r <;> decide +kernel
  exact probe_ok hr h hp.1 hp.2 0 0 _ _

def screen (r _m limit : ℕ) (s : List ℕ) := s.all fun x => decide (limit ≤ x) || !replay r x

theorem excluded (hr : r < 5) {m : ℕ} {s : List ℕ} (hs : cover r m s)
    (L : ℕ) (hl : L ≤ m) (hc : screen r m L s = true) (h : Chain (cycle r) b) : L ≤ b 0 := by
  by_contra! he
  have hh := List.all_eq_true.mp hc _ (hs b h)
  simp [Nat.mod_eq_of_lt (he.trans_le hl),he.not_ge,replay_ok hr h] at hh

lemma parameter_lower (hr : r < 5) {t : ℝ} (ht : Test (cycle r) t) {L : ℕ}
    (hb : L ≤ witness (cycle r) t 0) :
    2*(L:ℝ) + cycle r 1 - 1 ≤ t := by
  have hh := (abs_le.mp ((test_data (properties _ hr).1 ht).center 0)).1
  rw [wave_zero] at hh
  have hl : (L:ℝ) ≤ witness (cycle r) t 0 := by exact_mod_cast hb
  linarith

end OddGreedy.PowerTest.Returns

