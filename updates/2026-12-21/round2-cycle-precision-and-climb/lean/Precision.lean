import Branch
import Metric

/-!
# Exact precision and aperiodicity of the selected power residues
-/

namespace OddGreedy.PowerTest.Signal
open Box42 Returns
set_option maxHeartbeats 1800000

variable {r n k : ℕ} {b c : ℕ → ℕ}

lemma unitSlope (hr : r < 5) (hb : Path (cycle r) b) (n : ℕ) :
    (primeAt r).Coprime (2*b n + cycle r (n+1)) := by
  have h := (pathRegular hr hb (n/8) (n%8) (by omega) (info hr).2.2.1).2
  rw [show 8*(n/8)+n%8 = n by omega, ← mod_eight r (n%8+1),
    show (n%8+1)%8 = (n+1)%8 by omega, mod_eight] at h
  exact (info hr).1.coprime_iff_not_dvd.mpr h

lemma scale_iff (hr : r < 5) (n t x y : ℕ) :
    cycle r n * x ≡ cycle r n * y [MOD primeAt r ^ (mult r n + t)] ↔
    x ≡ y [MOD primeAt r ^ t] := by
  obtain ⟨hc,he⟩ := letter hr n
  rw [he,mul_assoc,mul_assoc,pow_add,
    Nat.ModEq.mul_left_cancel_iff' (pow_ne_zero _ (info hr).1.ne_zero)]
  exact ⟨Nat.ModEq.cancel_left_of_coprime (hc.pow_left _).gcd_eq_one,fun h => h.mul_left _⟩

lemma step_iff (hr : r < 5) (hb : Path (cycle r) b) (hc : Path (cycle r) c)
    (hn : b n ≡ c n [MOD primeAt r]) (t : ℕ) :
    b n ≡ c n [MOD primeAt r ^ (mult r n + t)] ↔
    b (n+1) ≡ c (n+1) [MOD primeAt r ^ t] := by
  let z := b n + c n + cycle r (n+1)
  have hz : (primeAt r).Coprime z := by
    have hh : 2*b n + cycle r (n+1) ≡ z [MOD primeAt r] := by
      rw [two_mul]
      exact (hn.add_left _).add_right _
    exact (info hr).1.coprime_iff_not_dvd.mpr fun h =>
      ((info hr).1.coprime_iff_not_dvd.mp (unitSlope hr hb n)) ((hh.dvd_iff dvd_rfl).mpr h)
  rw [← scale_iff hr n t,hb.law,hc.law]
  have h₁ : z*b n = b n*(b n+cycle r (n+1))+b n*c n := by unfold z; ring
  have h₂ : z*c n = c n*(c n+cycle r (n+1))+b n*c n := by unfold z; ring
  constructor
  · intro hd
    have ht := hd.mul_left z
    rw [h₁,h₂] at ht
    exact Nat.ModEq.add_right_cancel' _ ht
  · intro hd
    apply Nat.ModEq.cancel_left_of_coprime (hz.pow_left _).gcd_eq_one
    rw [h₁,h₂]
    exact hd.add_right _

lemma symbol_iff (hr : r < 5) (hb : Path (cycle r) b) (hc : Path (cycle r) c)
    (hn : b n ≡ c n [MOD primeAt r]) :
    readout r b n ≡ readout r c n [MOD primeAt r] ↔ b (n+1) ≡ c (n+1) [MOD primeAt r] := by
  by_cases sel : pick r n
  · exact decode hr hb hc sel
  have h := step_iff hr hb hc hn 1
  rw [mult,if_neg sel,zero_add,pow_one] at h
  exact ⟨fun _ => h.mp hn,fun _ => by simp only [readout,if_neg sel,Nat.ModEq.refl]⟩

/-- An exact metric on paths, using only powers of selected choices. -/
theorem read_iff (hr : r < 5) (hb : Path (cycle r) b) (hc : Path (cycle r) c)
    (hn : b n ≡ c n [MOD primeAt r]) (l : ℕ) :
    b n ≡ c n [MOD primeAt r ^ (count r n l + 1)] ↔
    ∀ i, n ≤ i → i < n+l → readout r b i ≡ readout r c i [MOD primeAt r] := by
  induction l generalizing n with
  | zero =>
    simp only [count,zero_add,pow_one]
    exact iff_of_true hn (fun i hi hi' => by omega)
  | succ l ih =>
    rw [count, Nat.add_assoc (mult r n), step_iff hr hb hc hn]
    constructor
    · intro ht
      have hnext := ht.of_dvd (dvd_pow_self _ (Nat.succ_ne_zero _))
      intro i hi hi'
      rcases eq_or_lt_of_le hi with rfl|lt
      · exact (symbol_iff hr hb hc hn).mpr hnext
      · exact (ih hnext).mp ht i lt (by omega)
    · intro hv
      have hnext := (symbol_iff hr hb hc hn).mp (hv n le_rfl (by omega))
      exact (ih hnext).mpr fun i hi hi' => hv _ (by omega) (by omega)

lemma read_iff_at (hr : r < 5) (hb : Path (cycle r) b) (hc : Path (cycle r) c)
    (sel : pick r n) (l : ℕ) :
    b n ≡ c n [MOD primeAt r ^ (count r n l + 1)] ↔
    ∀ i, n ≤ i → i < n+l → readout r b i ≡ readout r c i [MOD primeAt r] :=
  read_iff hr hb hc (sameBefore hb hc sel) l

lemma many (sel : pick r n) (l : ℕ) : l ≤ count r n (8*l) := by
  induction l generalizing n with
  | zero => exact Nat.zero_le _
  | succ l ih =>
    have hp : pick r (n+8) := by
      unfold pick
      rw [show n+8 = 8*1+n by omega, Box42.phase]
      exact sel
    have ht := ih hp
    rw [Nat.mul_succ]
    simp only [count, Nat.add_assoc, Nat.reduceAdd]
    have he : mult r n = 1 := if_pos sel
    rw [he]
    omega

lemma separate (hr : r < 5) (hb : Path (cycle r) b) (hc : Path (cycle r) c)
    (sel : pick r n) (lt : b n < c n) {l : ℕ}
    (bound : c n - b n < primeAt r ^ (l+1)) :
    ∃ i, n ≤ i ∧ i < n+8*l ∧ ¬ readout r b i ≡ readout r c i [MOD primeAt r] := by
  by_contra! he
  have hh := (read_iff_at hr hb hc sel (8*l)).mpr he
  have hd := (Nat.modEq_iff_dvd' lt.le).mp
    (hh.of_dvd (pow_dvd_pow (primeAt r) (Nat.succ_le_succ (many sel l))))
  exact bound.not_ge (Nat.le_of_dvd (Nat.sub_pos_of_lt lt) hd)

lemma translate (r : ℕ) (b : ℕ → ℕ) (u i : ℕ) :
    readout r (Jets.fromTurn b u) i = readout r b (8*u+i) := by
  unfold readout
  have he : pick r (8*u+i) ↔ pick r i := by unfold pick; rw [Box42.phase]
  by_cases h : pick r i
  · rw [if_pos h, if_pos (he.mpr h)]
    simp only [choice, Jets.fromTurn, Nat.add_assoc, Box42.phase]
  · rw [if_neg h, if_neg (mt he.mp h)]

theorem mismatch (hr : r < 5) (hb : Path (cycle r) b) (N u : ℕ) (hu : 0 < u) :
    ∃ i ≥ N, pick r i ∧ ¬ (choice r b i)^exponent r ≡
      (choice r b (8*u+i))^exponent r [MOD primeAt r] := by
  let n := 8*N + offset r
  have sel : pick r n := by unfold pick n; rw [Box42.phase]; exact (info hr).2.2.2.1
  have lt : b n < Jets.fromTurn b u n := grows hr hb (by omega)
  let l := Jets.fromTurn b u n - b n
  have bd : l < primeAt r ^ (l+1) :=
    ((Nat.lt_succ_self l).trans (Nat.lt_two_pow_self (n := l+1))).trans_le
      (Nat.pow_le_pow_left (info hr).1.two_le _)
  obtain ⟨i,hi,_,ne⟩ := separate hr hb (Jets.shifted_path hb u) sel lt (l := l) bd
  rw [translate] at ne
  have hs : pick r (8*u+i) ↔ pick r i := by unfold pick; rw [Box42.phase]
  by_cases hit : pick r i
  · rw [readout,readout,if_pos hit,if_pos (hs.mpr hit)] at ne
    exact ⟨i,by unfold n at hi; omega,hit,ne⟩
  rw [readout,readout,if_neg hit,if_neg (mt hs.mp hit)] at ne
  exact False.elim (ne (Nat.ModEq.refl _))

end OddGreedy.PowerTest.Signal
