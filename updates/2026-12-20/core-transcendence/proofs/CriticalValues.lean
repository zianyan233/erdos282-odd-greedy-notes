import Growth

/-!
# Many different critical values, also for unreduced words

One even numerator in each pair suffices. Its critical value has
2-adic valuation below -2. Subsequent quadratics preserve the strict
ordering with the critical values introduced later.
-/

namespace OddGreedy.PowerTest.Moving
open Hyperreal Filter Polynomial
noncomputable section
set_option maxHeartbeats 1200000

variable {K M : Type*} [Field K] [Field M] [Algebra K M]

def quad (u : ℕ → K) (i : ℕ) (y : K) := y * (y + u (i+1)) / u i

def crit (u : ℕ → K) (i : ℕ) := -(u (i+1)) / 2

def pushed (u : ℕ → K) (j : ℕ) : ℕ → K
  | 0 => 0
  | i+1 => quad u i (if j = i then crit u i else pushed u j i)

def block (u : ℕ → K) : ℕ → K[X]
  | 0 => X
  | i+1 => C (u i)⁻¹ * block u i * (block u i + C (u (i+1)))

lemma value (u : ℕ → K) (i : ℕ) (x : M) :
    aeval x (block u (i+1)) = quad (fun j => algebraMap K M (u j)) i (aeval x (block u i)) := by
  simp only [block,map_mul,map_add,aeval_C,map_inv₀,quad,div_eq_mul_inv]
  ring

lemma onto [IsAlgClosed M] [CharZero M] (u : ℕ → K) (hu : ∀ j, u j ≠ 0)
    (i : ℕ) (y : M) : ∃ x, aeval x (block u i) = y := by
  induction i generalizing y with
  | zero => exact ⟨y,aeval_X y⟩
  | succ i ih =>
    let c := algebraMap K M (u (i+1))
    let d := algebraMap K M (u i)
    have hd : d ≠ 0 := (_root_.map_ne_zero _).mpr (hu i)
    obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (c^2 + 4*y*d) (by decide : 0 < 2)
    obtain ⟨x,hx⟩ := ih ((w-c)/2)
    refine ⟨x,?_⟩
    rw [value,hx,quad,div_eq_iff hd]
    change (w-c)/2 * ((w-c)/2+c) = y*d
    linear_combination hw/4

lemma dvalue (u : ℕ → K) (i : ℕ) (x : M) :
    aeval x (derivative (block u (i+1))) = (algebraMap K M (u i))⁻¹ *
      aeval x (derivative (block u i)) * (2*aeval x (block u i) + algebraMap K M (u (i+1))) := by
  simp only [block,derivative_mul,derivative_C,map_mul,map_add,
    aeval_C,map_inv₀,map_zero]
  ring

lemma hit [IsAlgClosed M] [CharZero M] (u : ℕ → K) (hu : ∀ j, u j ≠ 0)
    (j n : ℕ) (hj : j < n) :
    ∃ x : M, aeval x (block u n) = algebraMap K M (pushed u j n) ∧
      aeval x (derivative (block u n)) = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : j = n
    · subst j
      obtain ⟨x,hx⟩ := onto u hu n (algebraMap K M (crit u n))
      refine ⟨x,?_,?_⟩
      · rw [value,hx,pushed,if_pos rfl]
        simp only [quad,map_div₀,map_mul,map_add]
      · rw [dvalue,hx,crit,map_div₀,map_neg,map_ofNat]
        ring
    obtain ⟨x,hx,hd⟩ := ih (by omega)
    refine ⟨x,?_,?_⟩
    · rw [value,hx,pushed,if_neg he]
      simp only [quad,map_div₀,map_mul,map_add]
    rw [dvalue,hd,mul_zero,zero_mul]

variable {a b : ℕ → ℕ}

def rat (a : ℕ → ℕ) (i : ℕ) := (a i : ℚ)

lemma critical_val (ha : Word a) (i : ℕ) :
    padicValRat 2 (quad (rat a) i (crit (rat a) i)) =
      2 * (padicValNat 2 (a (i+1)) : ℤ) - (2 + (padicValNat 2 (a i) : ℤ)) := by
  have h₁ := ha.pos i
  have h₂ := ha.pos (i+1)
  have he : quad (rat a) i (crit (rat a) i) = -((a (i+1):ℚ)^2) / (4*(a i:ℚ)) := by
    unfold quad rat crit
    ring
  rw [he,padicValRat.div (neg_ne_zero.mpr (by positivity)) (by positivity),
    padicValRat.neg,padicValRat.pow,padicValRat.mul (by positivity) (by positivity)]
  norm_num [padicValRat.of_nat]
  rw [show (4:ℚ) = ((2:ℕ):ℚ)^2 by norm_num,padicValRat.pow,padicValRat.self (by decide)]
  norm_num

lemma negative (ha : Word a) (i : ℕ) {x : ℚ} (hx : padicValRat 2 x < 0) :
    padicValRat 2 (quad (rat a) i x) = 2 * padicValRat 2 x - padicValNat 2 (a i) := by
  have h₁ := ha.pos i
  have h₂ := ha.pos (i+1)
  have hx' : x ≠ 0 := by rintro rfl; simp at hx
  have hr : 0 ≤ padicValRat 2 (a (i+1):ℚ) := by rw [padicValRat.of_nat]; omega
  have hs : x + (a (i+1):ℚ) ≠ 0 := by
    intro he
    rw [eq_neg_of_add_eq_zero_left he,padicValRat.neg] at hx
    omega
  unfold quad rat
  rw [padicValRat.div (mul_ne_zero hx' hs) (by positivity),
    padicValRat.mul hx' hs,padicValRat.add_eq_of_lt hs hx' (by positivity) (hx.trans_le hr),
    padicValRat.of_nat]
  ring

lemma critical_first (ha : Word a) (i : ℕ) (hi : 2 ∣ a i) (ho : Odd (a (i+1))) :
    padicValRat 2 (quad (rat a) i (crit (rat a) i)) < -2 := by
  have hh : 1 ≤ padicValNat 2 (a i) :=
    (padicValNat_dvd_iff_le (ha.pos i).ne').mp (by rwa [pow_one])
  rw [critical_val ha,padicValNat.eq_zero_of_not_dvd
    (show ¬2 ∣ a (i+1) by have := Nat.odd_iff.mp ho; omega)]
  omega

lemma critical_late (ha : Word a) {j n : ℕ} (hj : j < n)
    (h : 2 ∣ a j) (ho : Odd (a (j+1))) :
    padicValRat 2 (pushed (rat a) j n) < -2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pushed]
    split
    · subst j
      exact critical_first ha n h ho
    have hh := ih (by omega)
    rw [negative ha _ (by omega)]
    omega

lemma separate (ha : Word a) {j k n : ℕ} (hj : j < k) (hk : k < n)
    (h : 2 ∣ a j) (ho : Odd (a (j+1))) (h' : 2 ∣ a k) (ho' : Odd (a (k+1))) :
    padicValRat 2 (pushed (rat a) j n) < padicValRat 2 (pushed (rat a) k n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hh := critical_late ha (show j < n by omega) h ho
    rw [pushed,pushed,if_neg (show j ≠ n by omega),negative ha _ (by omega)]
    split
    · subst k
      rw [critical_val ha]
      omega
    have ht := critical_late ha (show k < n by omega) h' ho'
    rw [negative ha _ (by omega)]
    have := ih (by omega)
    omega

def tail (a : ℕ → ℕ) (n i : ℕ) := a (n+i)

lemma pushed_seq (ha : Word a) (j m : ℕ) :
    algebraMap F ℝ* (pushed (letter a ha) j m) =
      ofSeq (fun n => ((pushed (rat (tail a n)) j m : ℚ) : ℝ)) := by
  induction m with
  | zero => simp [pushed]; rfl
  | succ m ih =>
    by_cases h : j = m
    · simp only [pushed,if_pos h,quad,crit,map_div₀,map_mul,map_add,map_neg,map_ofNat,
        Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_neg,Rat.cast_ofNat,rat,Rat.cast_natCast]
      rfl
    simp only [pushed,if_neg h,quad,map_div₀,map_mul,map_add,ih,
      Rat.cast_div,Rat.cast_mul,Rat.cast_add,rat,Rat.cast_natCast]
    rfl

lemma alternates (ha : Word a) (hb : Chain a b) (i : ℕ) :
    (a i + a (i+1))%2 = 1 := by
  obtain ⟨d,hd,_,he,_⟩ := (hb.path ha).label ha i
  have h := congrArg (· % 2) he
  rw [Nat.mul_mod,Nat.odd_iff.mp hd,Nat.add_mod,Nat.odd_iff.mp (hb.adm i).2.1] at h
  omega

def selected (a : ℕ → ℕ) (i : ℕ) :=
  ∀ᶠ n in U, 2 ∣ a (n+i) ∧ Odd (a (n+i+1))

lemma pair (ha : Word a) (hb : Chain a b) (i : ℕ) :
    ∃ j, 2*i ≤ j ∧ j < 2*i+2 ∧ selected a j := by
  have hh : (∀ᶠ n in U, 2 ∣ a (n+2*i)) ∨ (∀ᶠ n in U, 2 ∣ a (n+(2*i+1))) := by
    apply Ultrafilter.eventually_or.mp
    exact Eventually.of_forall fun n => by rw [← Nat.add_assoc]; have := alternates ha hb (n+2*i); omega
  have ho (j : ℕ) (h : ∀ᶠ n in U, 2 ∣ a (n+j)) : selected a j := by
    filter_upwards [h] with n hn
    exact ⟨hn,Nat.odd_iff.mpr (by have := alternates ha hb (n+j); omega)⟩
  rcases hh with h|h
  · exact ⟨_,le_rfl,by omega,ho _ h⟩
  exact ⟨_,by omega,by omega,ho _ h⟩

lemma disjoint (ha : Word a) {j k n : ℕ} (hj : j < k) (hk : k < n)
    (hs : selected a j) (ht : selected a k) :
    pushed (letter a ha) j n ≠ pushed (letter a ha) k n := by
  intro he
  have hh := congrArg (algebraMap F ℝ*) he
  rw [pushed_seq,pushed_seq,eq_seq] at hh
  obtain ⟨i,⟨hi,hj'⟩,heq⟩ := ((hs.and ht).and hh).exists
  have hw : Word (tail a i) := ⟨fun m => ha.pos _,fun m => ha.gap _⟩
  have hne := (separate hw hj hk hi.1 hi.2 hj'.1 hj'.2).ne
  exact hne (congrArg (padicValRat 2) (Rat.cast_injective (α := ℝ) heq))

lemma many (ha : Word a) (hb : Chain a b) (m : ℕ) :
    ∃ S : Finset (AlgebraicClosure F), S.card = m ∧ ∀ y ∈ S, ∃ x,
      aeval x (block (letter a ha) (2*m)) = y ∧
      aeval x (derivative (block (letter a ha) (2*m))) = 0 := by
  classical
  choose j hj hk hs using pair ha hb
  let f := algebraMap F (AlgebraicClosure F)
  let v := fun i : Fin m => f (pushed (letter a ha) (j i.val) (2*m))
  have hn (i l : Fin m) (h : i < l) : v i ≠ v l := by
    intro he
    have h₁ := hk i
    have h₂ := hj l
    have h₃ := hk l
    exact disjoint ha (by omega : j i < j l) (by omega : j l < 2*m)
      (hs i) (hs l) (f.injective he)
  have hi : Function.Injective v := by
    intro i l he
    rcases lt_trichotomy i l with h|h|h
    · exact (hn i l h he).elim
    · exact h
    · exact (hn l i h he.symm).elim
  refine ⟨Finset.univ.image v,by rw [Finset.card_image_of_injective _ hi,Finset.card_univ,
    Fintype.card_fin],?_⟩
  intro y hy
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
  exact hit (letter a ha) (letter_ne ha) (j i) (2*m) (by have := hk i; omega)

end
end OddGreedy.PowerTest.Moving
