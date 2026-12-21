import Local

/-!
# Reading denominator precision from power residues of the choices

Only the edges out of letters divisible by the selected prime are read.
The inputs being compared may come from two different paths.
-/

namespace OddGreedy.PowerTest.Signal
open Box42 Returns Sieve
set_option maxHeartbeats 2400000

def primeAt (r : ℕ) : ℕ := match r with
  | 0 => 13
  | 1 | 2 => 29
  | 3 => 23
  | _ => 37

def exponent (r : ℕ) : ℕ := match r with
  | 0 => 6
  | 1 | 2 => 14
  | _ => 2

def offset (r : ℕ) := if r = 1 then 2 else if r = 3 then 0 else 3
def stride (r : ℕ) := if r = 1 then 8 else 4

def pick (r n : ℕ) := primeAt r ∣ cycle r n

instance pickDecidable (r n : ℕ) : Decidable (pick r n) := inferInstanceAs (Decidable (_ ∣ _))

def coeff (r n : ℕ) := if pick r n then cycle r n / primeAt r else cycle r n
def mult (r n : ℕ) := if pick r n then 1 else 0

def choice (r : ℕ) (b : ℕ → ℕ) (n : ℕ) := (b n + cycle r (n+1)) / cycle r n

def readout (r : ℕ) (b : ℕ → ℕ) (n : ℕ) :=
  if pick r n then (choice r b n)^exponent r else 1

def count (r n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => mult r n + count r (n+1) k

variable {r n k : ℕ} {b c : ℕ → ℕ}

lemma info (hr : r < 5) :
    (primeAt r).Prime ∧ primeAt r ∣ modulus r ∧ primeAt r ∈ regularPrimes r ∧
    pick r (offset r) ∧ 0 < stride r := by
  interval_cases r <;> decide +kernel

lemma letter (hr : r < 5) (n : ℕ) :
    (primeAt r).Coprime (coeff r n) ∧
    cycle r n = primeAt r ^ mult r n * coeff r n := by
  have tab : ∀ i : Fin 5, ∀ j : Fin 8, (primeAt i).Coprime (coeff i j) ∧
      cycle i j = primeAt i ^ mult i j * coeff i j := by decide +kernel
  have h := tab ⟨r,hr⟩ ⟨n%8,by omega⟩
  have he : pick r (n%8) ↔ pick r n := by simp only [pick,mod_eight]
  by_cases hd : pick r n
  · simpa only [coeff,mult,if_pos hd,if_pos (he.mpr hd),mod_eight] using h
  · simpa only [coeff,mult,if_neg hd,if_neg (mt he.mp hd),mod_eight] using h

lemma selected (hr : r < 5) (n : ℕ) :
    pick r n ↔ n % stride r = offset r := by
  have tab : ∀ i : Fin 5, ∀ j : Fin 8, pick i j ↔ j.val % stride i = offset i := by
    decide +kernel
  have h := tab ⟨r,hr⟩ ⟨n%8,by omega⟩
  have he : (n%8)%stride r = n%stride r := Nat.mod_mod_of_dvd _ (by
    unfold stride
    split <;> decide)
  simpa only [pick, mod_eight, he] using h

lemma label (hr : r < 5) (hb : Path (cycle r) b) (n : ℕ) :
    3 ≤ choice r b n ∧ cycle r n * choice r b n = b n + cycle r (n+1) ∧
    b (n+1) = b n * choice r b n := by
  obtain ⟨d,_,hd,he,hf⟩ := hb.label (properties r hr).1 n
  have e : choice r b n = d := by
    rw [choice, ← he, Nat.mul_div_cancel_left _ ((properties r hr).1.pos _)]
  rwa [e, and_iff_right hd, and_iff_right he]

lemma bpos (hr : r < 5) (hb : Path (cycle r) b) (n : ℕ) : 0 < b n :=
  ((properties r hr).1.pos n).trans (hb.proper n)

lemma grows (hr : r < 5) (hb : Path (cycle r) b) : StrictMono b := by
  apply strictMono_nat_of_lt_succ
  intro i
  obtain ⟨h,_,e⟩ := label hr hb i
  rw [e]
  exact lt_mul_of_one_lt_right (bpos hr hb _) (by omega)

lemma unitB (hr : r < 5) (hb : Path (cycle r) b) (i : ℕ) :
    (primeAt r).Coprime (b i) :=
  ((pathUnit hr hb i).symm.of_dvd_left (info hr).2.1)

lemma unitD (hr : r < 5) (hb : Path (cycle r) b) (i : ℕ) :
    (primeAt r).Coprime (choice r b i) := by
  have h := unitB hr hb (i+1)
  rw [(label hr hb i).2.2] at h
  exact (Nat.coprime_mul_iff_right.mp h).2

def digits (r j : ℕ) := match r with
  | 0 => if j = 3 then [6,9] else [4,11]
  | 1 => [14,25]
  | 2 => if j = 3 then [9,26] else [14,25]
  | 3 => if j = 0 then [1,9,12,20] else [2,7]
  | _ => if j = 3 then [4,6,13,34] else [17,22]

def checkDigits (r j : ℕ) :=
  let p := primeAt r
  let s := digits r j
  every (fun x => !probe r p (j+1) p x 16 || s.contains x) p &&
    s.all (fun x => s.all (fun y => (x^exponent r%p != y^exponent r%p) || x == y))

set_option maxHeartbeats 0 in
lemma checkedDigits : ∀ i : Fin 5, ∀ j : Fin 8, pick i j → checkDigits i j := by
  decide +kernel

lemma member (hr : r < 5) (hb : Path (cycle r) b) (hn : pick r n) :
    b (n+1) % primeAt r ∈ digits r (n%8) := by
  have hs : checkDigits r (n%8) := checkedDigits ⟨r,hr⟩ ⟨n%8,by omega⟩
    (by simpa only [pick,mod_eight] using hn)
  have hp := (info hr).1
  have hw := pathProbe hr hb hp (info hr).2.1 (n/8) (n%8+1) (primeAt r) 16
  rw [show 8*(n/8)+(n%8+1) = n+1 by omega] at hw
  simp only [checkDigits,Bool.and_eq_true] at hs
  have h := every_iff.mp hs.1 _ (Nat.mod_lt (b (n+1)) hp.pos)
  simpa only [hw,Bool.not_true,Bool.false_or,List.contains_iff_mem] using h

lemma sameBefore (hb : Path (cycle r) b) (hc : Path (cycle r) c) (hn : pick r n) :
    b n ≡ c n [MOD primeAt r] := by
  exact Nat.ModEq.add_right_cancel' (cycle r (n+1))
    ((Nat.modEq_zero_iff_dvd.mpr (dvd_trans hn (hb.div n))).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_trans hn (hc.div n))).symm)

lemma decode (hr : r < 5) (hb : Path (cycle r) b) (hc : Path (cycle r) c) (hn : pick r n) :
    readout r b n ≡ readout r c n [MOD primeAt r] ↔ b (n+1) ≡ c (n+1) [MOD primeAt r] := by
  rw [readout,readout,if_pos hn,if_pos hn]
  have he := sameBefore hb hc hn
  constructor
  · intro hd
    have hs : checkDigits r (n%8) := checkedDigits ⟨r,hr⟩ ⟨n%8,by omega⟩
      (by simpa only [pick,mod_eight] using hn)
    simp only [checkDigits,Bool.and_eq_true] at hs
    have eq := List.all_eq_true.mp (List.all_eq_true.mp hs.2 _
      (member hr hb hn)) _ (member hr hc hn)
    simp only [Bool.or_eq_true,bne_iff_ne,beq_iff_eq] at eq
    refine eq.resolve_left (not_not.mpr ?_)
    rw [← Nat.pow_mod, ← Nat.pow_mod]
    change b (n+1)^exponent r ≡ c (n+1)^exponent r [MOD primeAt r]
    rw [(label hr hb n).2.2,(label hr hc n).2.2,mul_pow,mul_pow]
    exact (he.pow _).mul hd
  · intro hf
    rw [(label hr hb n).2.2,(label hr hc n).2.2] at hf
    exact (Nat.ModEq.cancel_left_of_coprime (unitB hr hb n).gcd_eq_one
      (hf.trans (he.symm.mul_right _))).pow _

end OddGreedy.PowerTest.Signal
