import Probe

/-!
# Exact expansion on the regular part of the symbol primes

The local code records the eight phase residues. Removing the prime-to-code
part of the leading factors gives the exact depth of a matching prefix.
-/

namespace OddGreedy.PowerTest.Returns
open Wide Sieve OddGreedy.PowerTest.Dyadic
set_option maxHeartbeats 1600000

def regularPrimes (r : ℕ) : List ℕ :=
  match r with
  | 0 => [11,13]
  | 1 => [5,17,19,29]
  | _ => [13,19,29]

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
lemma checked : ∀ r : Fin 3, (regularPrimes r).all (fun p =>
    decide (p.Prime ∧ p ∣ modulus r) && regularCheck r p) = true := by decide +kernel

variable {r i j p : ℕ} {b : ℕ → ℕ}

theorem constants :
    (base 0, gain 0, boundary 0) = (143,20449,224939) ∧
    (base 1, gain 1, boundary 1) = (46835,1890963125,5209603409375) ∧
    (base 2, gain 2, boundary 2) = (7163,207727,51308569) := by decide +kernel

lemma regular (hr : r < 3) (h : Chain (cycle r) b) (i k : ℕ) (hk : k < 8)
    (hp : p ∈ regularPrimes r) :
    p.Prime ∧ ¬ p ∣ 2*b (8*i+k)+cycle r (k+1) := by
  have hh := List.all_eq_true.mp (checked ⟨r,hr⟩) _ hp
  simp only [Bool.and_eq_true] at hh
  obtain ⟨hu,hc⟩ := hh
  obtain ⟨hp',hd⟩ := of_decide_eq_true hu
  have hw := probe_ok hr h hp' hd i k p 16
  have hg := every_iff.mp (every_iff.mp hc k hk) _ (Nat.mod_lt (b (8*i+k)) hp'.pos)
  simp only [hw,Bool.not_true,Bool.or_false,bne_iff_ne] at hg
  refine ⟨hp',fun h' => hg ?_⟩
  have he := ((Nat.mod_modEq (b (8*i+k)) p).mul_left 2).add_right (cycle r (k+1))
  exact Nat.mod_eq_zero_of_dvd ((he.dvd_iff dvd_rfl).mpr h')

def gap (b : ℕ → ℕ) (i j k : ℕ) := b (8*j+k) - b (8*i+k)
def chord (r : ℕ) (b : ℕ → ℕ) (i j k : ℕ) := b (8*i+k) + b (8*j+k) + cycle r (k+1)
def chords (r : ℕ) (b : ℕ → ℕ) (i j : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => chords r b i j k * chord r b i j k

def matchBlock (m : ℕ) (b : ℕ → ℕ) (i j : ℕ) :=
  ∀ k < 8, b (8*i+k) ≡ b (8*j+k) [MOD m]

lemma secant_eq (hr : r < 3) (h : Chain (cycle r) b) (hij : i < j) (k : ℕ) :
    cycle r k * gap b i j (k+1) = chord r b i j k * gap b i j k := by
  have hh (l : ℕ) := Nat.sub_add_cancel (strict hr h (by omega : 8*i+l < 8*j+l)).le
  unfold gap chord
  linear_combination (norm := ring) law h j k - law h i k +
    cycle r k * hh (k+1) - (b (8*i+k)+b (8*j+k)+cycle r (k+1)) * hh k

lemma product_eq (hr : r < 3) (h : Chain (cycle r) b) (hij : i < j) (k : ℕ) :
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

lemma chords_unit (hr : r < 3) (h : Chain (cycle r) b)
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

lemma factors (hr : r < 3) (k : ℕ) (hk : k ≤ 8) :
    0 < active r k ∧ active r k ∣ base r ^ 6 ∧
      (leading r k / active r k).Coprime (base r) ∧
      active r k * (leading r k / active r k) = leading r k := by
  have hh : ∀ r : Fin 3, ∀ k : Fin 9, 0 < active r k ∧ active r k ∣ base r ^ 6 ∧
      (leading r k / active r k).Coprime (base r) ∧
      active r k * (leading r k / active r k) = leading r k := by decide +kernel
  exact hh ⟨r,hr⟩ ⟨k,by omega⟩

lemma transport (hr : r < 3) (h : Chain (cycle r) b) (hij : i < j)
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

lemma match_iff (hr : r < 3) (h : Chain (cycle r) b) (hij : i < j) :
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
    have hu : ∀ r : Fin 3, ∀ k : Fin 8, active r k ∣ active r 7 := by decide +kernel
    exact hu ⟨r,hr⟩ ⟨k,hk⟩
  exact (hv k).mpr ((hh k hk.le hd).1 ((Nat.mul_dvd_mul_right ht _).trans hm))

lemma code_dvd (hr : r < 3) (k : ℕ) : boundary r * gain r ^ k ∣ base r ^ (1+6+6*k) := by
  rw [pow_add,pow_add,pow_one,pow_mul]
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul_left _ (factors hr 7 (by decide)).2.1)
    (pow_dvd_pow_of_dvd (factors hr 8 le_rfl).2.1 _)

theorem prefix_iff (hr : r < 3) (h : Chain (cycle r) b) (hij : i < j) (k : ℕ) :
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
