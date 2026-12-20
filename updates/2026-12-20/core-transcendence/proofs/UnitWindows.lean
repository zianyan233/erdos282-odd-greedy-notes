import Global
import Sieve

/-!
# Large divisors of return differences disjoint from the whole orbit

The unit condition lets us telescope an integral square sum. Its first
residue is fixed by the lag. Several possible lags at a common terminal
index allow the removal of any prescribed finite set of primes.
We also measure matching windows by a product of local moduli and
bound rational approximation to the real waves at return times.
-/

namespace OddGreedy.PowerTest.Outside
open Forced OddGreedy.PowerTest.Dyadic
set_option maxHeartbeats 1000000

variable {b : ℕ → ℕ}

lemma divides (h : Chain word b) {i j : ℕ} (hij : i ≤ j) : b i ∣ b j := by
  induction j,hij using Nat.le_induction with
  | base => exact dvd_rfl
  | succ j _ ih =>
    obtain ⟨d,_,_,_,he⟩ := (h.path word_ok).label word_ok j
    exact ih.trans ⟨d,he⟩

lemma local_unit (h : Chain word b) (i : ℕ) : (b i).Coprime (word i) := by
  have hc : (word i).Coprime (word (i+1)) := by
    have test : ∀ k : Fin 8, (word k.val).Coprime (word (k.val+1)) := by decide +kernel
    have hh := test ⟨i%8,by omega⟩
    dsimp only at hh
    unfold word at hh ⊢
    rwa [Nat.mod_mod,show (i%8+1)%8 = (i+1)%8 by omega] at hh
  apply Nat.coprime_iff_gcd_eq_one.mpr
  have hl := Nat.gcd_dvd_left (b i) (word i)
  have hr := Nat.gcd_dvd_right (b i) (word i)
  have hd := (Nat.dvd_add_iff_right hl).mpr (hr.trans (h.adm i).2.2)
  exact Nat.eq_one_of_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hr hd)

lemma unit (h : Chain word b) (i : ℕ) : (b i).Coprime 2288 := by
  have hc (s : ℕ) : (b i).Coprime (word s) := by
    have hu := local_unit h (8*i+s)
    rw [phase] at hu
    exact hu.of_dvd_left (divides h (by omega))
  exact (hc 2).mul_right ((hc 1).mul_right (hc 3))

def weight (k : ℕ) := 2288 / word k
def cost (k : ℕ) := 2288 / (word k * word (k+1))

lemma tables (k : ℕ) :
    weight k * word k = 2288 ∧ cost k * word k = weight (k+1) ∧
      cost k * word (k+1) = weight k := by
  have h : ∀ i : Fin 8, weight i * word i = 2288 ∧ cost i * word i = weight (i.val+1) ∧
      cost i * word (i.val+1) = weight i := by decide +kernel
  have hh := h ⟨k%8,by omega⟩
  dsimp only at hh
  unfold weight cost word at hh ⊢
  rwa [Nat.mod_mod,show (k%8+1)%8 = (k+1)%8 by omega] at hh

lemma weight_div (k : ℕ) : word k ∣ 2288 := ⟨weight k, by rw [mul_comm,(tables k).1]⟩

def total : ℕ → ℕ
  | 0 => 0
  | k+1 => total k + cost k * word k ^ 2

lemma total_add (r k : ℕ) : total (8*r+k) = total (8*r) + total k := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [← Nat.add_assoc,total,ih,total]
    unfold cost
    simp only [Nat.add_assoc,phase]

lemma mass (r : ℕ) : total (8*r) = 19512*r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Nat.mul_succ,total_add,ih,Nat.mul_succ]
    rfl

lemma telescope (h : Chain word b) (i k : ℕ) :
    weight (k+1) * b (8*i+(k+1)) =
      weight k * b (8*i+k) + cost k * b (8*i+k)^2 := by
  rw [← (tables k).2.1,← (tables k).2.2,mul_assoc,law h]
  ring

/-- The accumulated square sum divided by the initial denominator squared. -/
lemma expansion (h : Chain word b) (i k : ℕ) :
    ∃ w, weight k * b (8*i+k) = 286*point b i + (point b i)^2 * w ∧
      64*w ≡ total k [MOD point b i] := by
  let x := point b i
  have hp : 0 < x := (h.adm _).2.1.pos
  have hu : x.Coprime 2288 := unit h _
  induction k with
  | zero => exact ⟨0,by rw [mul_zero,add_zero]; rfl,by rw [mul_zero,total]⟩
  | succ k ih =>
    obtain ⟨w,hw,hc⟩ := ih
    obtain ⟨e,he⟩ := divides h (Nat.le_add_right (8*i) k)
    change b (8*i+k) = x*e at he
    change weight k * b (8*i+k) = 286*x + x^2*w at hw
    have hn : weight k * e = 286 + x*w := by
      apply Nat.mul_left_cancel hp
      rw [he] at hw
      linear_combination (norm := ring) hw
    have hl : weight k * e ≡ 286 [MOD x] := by rw [hn]; simp [Nat.ModEq]
    have hm : 8*e ≡ word k [MOD x] := by
      apply Nat.ModEq.cancel_left_of_coprime
        (hu.of_dvd_right (show weight k ∣ 2288 from ⟨_,(tables k).1.symm⟩)).gcd_eq_one
      rw [mul_left_comm,(tables k).1]
      exact hl.mul_left 8
    refine ⟨w+cost k*e^2,?_,?_⟩
    · rw [telescope h,hw,he]
      change _ = 286*x+x^2*_
      ring
    rw [mul_add,total]
    apply hc.add
    convert (hm.pow 2).mul_left (cost k) using 1
    ring

lemma turns (h : Chain word b) (i r : ℕ) :
    ∃ w, 286 * point b (i+r) = 286 * point b i + point b i ^ 2 * w ∧
      64*w ≡ 19512*r [MOD point b i] := by
  obtain ⟨w,hw,hc⟩ := expansion h i (8*r)
  rw [weight,show 8*r = 8*r+0 from rfl,phase] at hw
  rw [mass] at hc
  refine ⟨w,?_,hc⟩
  unfold point
  rw [mul_add]
  exact hw

lemma compare (h : Chain word b) {i j t : ℕ} (ht : t.Coprime 2288)
    (he : point b i ≡ point b j [MOD t]) (k : ℕ) :
    b (8*i+k) ≡ b (8*j+k) [MOD t] := by
  induction k with
  | zero => exact he
  | succ k ih =>
    apply Nat.ModEq.cancel_left_of_coprime (ht.of_dvd_right (weight_div k)).gcd_eq_one
    rw [law h,law h]
    exact ih.mul (ih.add_right _)

/-- A factor prime to the first return and to 2288 stays prime to every
denominator, even beyond the two returns defining it. -/
lemma permanent (h : Chain word b) {i r t : ℕ} (hr : 0 < r)
    (ht : t.Coprime 2288) (hi : t.Coprime (point b i))
    (he : point b i ≡ point b (i+r) [MOD t]) (n : ℕ) : t.Coprime (b n) := by
  have hs (m : ℕ) : point b i ≡ b (8*i+8*r*m) [MOD t] := by
    induction m with
    | zero => simpa [point] using (Nat.ModEq.refl (n := t) (point b i))
    | succ m ih =>
      apply ih.trans
      rw [Nat.mul_succ,show 8*i+(8*r*m+8*r) = 8*(i+r)+8*r*m by ring]
      exact compare h ht he _
  have hh : t.Coprime (b (8*i+8*r*n)) :=
    Nat.Coprime.symm (Nat.coprime_iff_gcd_eq_one.mpr ((hs n).gcd_eq.symm.trans hi.symm.gcd_eq_one))
  exact hh.of_dvd_right (divides h (by
    have := Nat.le_mul_of_pos_left n (show 0 < 8*r by omega)
    omega))

/-- Removing all factors supported on S costs at most one bound per prime. -/
lemma strip (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p) {w L : ℕ} (hw : 0 < w)
    (hl : ∀ p ∈ S, ∀ k : ℕ, p^k ∣ w → p^k ≤ L) :
    ∃ t, t ∣ w ∧ (∀ p ∈ S, ¬p ∣ t) ∧ w ≤ L^S.card*t := by
  classical
  induction S using Finset.induction_on generalizing w with
  | empty => exact ⟨w,dvd_rfl,by simp,by simp⟩
  | @insert p S hn ih =>
    have h₁ := hp p (Finset.mem_insert_self _ _)
    obtain ⟨k,v,hv,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hw.ne' p h₁.ne_one
    have hd : v ∣ w := he.symm ▸ dvd_mul_left _ _
    have h₂ := hl p (Finset.mem_insert_self _ _) k ⟨v,he⟩
    obtain ⟨t,ht,hc,hs⟩ := ih (fun q hq => hp q (Finset.mem_insert_of_mem hq))
      (show 0 < v by rw [he] at hw; exact Nat.pos_of_mul_pos_left hw)
      (fun q hq j hh => hl q (Finset.mem_insert_of_mem hq) j (hh.trans hd))
    refine ⟨t,ht.trans hd,?_,?_⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl|h
      · exact fun h => hv (h.trans ht)
      exact hc _ h
    rw [he,Finset.card_insert_of_notMem hn,pow_succ',mul_assoc]
    exact Nat.mul_le_mul h₂ hs

lemma avoid {I : Type} [Fintype I] (S : Finset ℕ) (hc : S.card < Fintype.card I)
    (x w : I → ℕ) (hi : Function.Injective x) {y L : ℕ} (hx : ∀ i, x i ≤ L)
    (he : ∀ i, 286*y = 286*x i + x i ^ 2 * w i) :
    ∃ i, ∀ p ∈ S, ∀ k : ℕ, p^k ∣ w i → p^k ≤ 286*L := by
  classical
  by_contra! bad
  choose p hp k hk hl using bad
  obtain ⟨i,_,j,_,hn,hp'⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.univ) (t := S) (f := p) (by rwa [Finset.card_univ]) (fun i _ => hp i)
  let m := min (p i ^ k i) (p j ^ k j)
  have hd : m ∣ w i ∧ m ∣ w j := by
    rcases le_total (k i) (k j) with h|h
    · have hv : p i ^ k i ∣ p j ^ k j := by rw [hp']; exact pow_dvd_pow _ h
      have hpos := hl j
      have hm := Nat.le_of_dvd (by omega : 0 < p j ^ k j) hv
      unfold m
      rw [min_eq_left hm]
      exact ⟨hk i,hv.trans (hk j)⟩
    · have hv : p j ^ k j ∣ p i ^ k i := by rw [hp']; exact pow_dvd_pow _ h
      have hm := Nat.le_of_dvd (by have := hl i; omega : 0 < p i ^ k i) hv
      unfold m
      rw [min_eq_right hm]
      exact ⟨hv.trans (hk i),hk j⟩
  have hu (l) (h : m ∣ w l) : 286*y ≡ 286*x l [MOD m] := by
    rw [he l]
    simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h (x l ^ 2))).add_left (286*x l)
  have hb (l) : 286*x l < m := lt_of_le_of_lt (Nat.mul_le_mul_left _ (hx l))
    (lt_min (hl i) (hl j))
  exact hn (hi (Nat.mul_left_cancel (by decide : 0 < 286)
    (((hu i hd.1).symm.trans (hu j hd.2)).eq_of_lt_of_lt (hb _) (hb _))))

def bad (d : ℕ) := (2288*19512*d).primeFactors

lemma increasing (h : Chain word b) : StrictMono (point b) :=
  fun _ _ he => growth h (Nat.mul_lt_mul_of_pos_left he (by decide : 0 < 8))

lemma margin (h : Chain word b) (i : ℕ) : 286 ≤ point b i := by
  have hh := (growth h).monotone (Nat.zero_le (8*i))
  have he : 65536 ≤ b 0 := (h.adm 0).1
  unfold point
  omega

/-- Any family of distinct earlier indices works if S contains the
prime divisors of the constants and all lags. -/
lemma select {I : Type} [Fintype I] (h : Chain word b) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) (hs : S.card < Fintype.card I)
    {n l : ℕ} (i : I → ℕ) (hi : Function.Injective i) (hil : ∀ j, i j ≤ l)
    (hin : ∀ j, i j < n)
    (hpr : ∀ j (p : ℕ), p.Prime → p ∣ 2288*19512*(n-i j) → p ∈ S) :
    ∃ j, ∃ t : ℕ, 0 < t ∧ (∀ p ∈ S, ¬ p ∣ t) ∧ t.Coprime 2288 ∧
      (∀ k, t.Coprime (b k)) ∧ t ∣ point b n - point b (i j) ∧
      point b n ≤ point b l^2 * (286 * point b l)^S.card * t := by
  let r (j : I) := n - i j
  let L := point b l
  let x (j : I) := point b (i j)
  have ht (j) : i j + r j = n := Nat.add_sub_of_le (hin j).le
  have hp (j) : 0 < r j := Nat.sub_pos_of_lt (hin j)
  have hx (j) : x j ≤ L := (increasing h).monotone (hil j)
  have hex (j) : ∃ w, 286*point b n = 286*x j + x j^2*w ∧
      64*w ≡ 19512*r j [MOD x j] := by
    simpa only [ht] using turns h (i j) (r j)
  choose w hw hr using hex
  obtain ⟨j,hj⟩ := avoid S hs x w ((increasing h).injective.comp hi) hx hw
  have hlt : x j < point b n := (increasing h) (hin j)
  have hw' : 0 < w j := by
    by_contra! h₀
    have he := hw j
    rw [Nat.eq_zero_of_le_zero h₀,mul_zero] at he
    omega
  obtain ⟨t,htw,hout,hsize⟩ := strip S hS hw' hj
  have ht' : 0 < t := Nat.pos_of_dvd_of_pos htw hw'
  have cop : t.Coprime (2288*(19512*r j)) := by
    rw [← mul_assoc]
    by_contra hh
    obtain ⟨p,hp',h₁,h₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
    exact hout p (hpr j p hp' h₂) h₁
  obtain ⟨hu,hf⟩ := Nat.coprime_mul_iff_right.mp cop
  have hcop : t.Coprime (x j) := by
    by_contra hh'
    obtain ⟨p,hp',h₁,h₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh'
    have hm := ((hr j).dvd_iff h₂).mp (dvd_mul_of_dvd_right (h₁.trans htw) 64)
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp',h₁,hm⟩ hf
  have heq : x j ≡ point b n [MOD t] := by
    apply Nat.ModEq.cancel_left_of_coprime (hu.of_dvd_right (by decide : 286 ∣ 2288)).gcd_eq_one
    rw [hw j]
    exact (show 286*x j ≡ 286*x j + 0 [MOD t] by simp [Nat.ModEq]).trans
      ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right htw (x j^2))).symm.add_left _)
  have hper := permanent h (hp j) hu hcop (by rw [ht]; exact heq)
  refine ⟨j,t,ht',hout,hu,hper,(Nat.modEq_iff_dvd' hlt.le).mp heq,?_⟩
  have hb : 286 ≤ L := margin h _
  have hm : 1 ≤ (286*L)^S.card*t := Nat.mul_pos (by positivity) ht'
  have hy := Nat.mul_le_mul (Nat.pow_le_pow_left (hx j) 2) hsize
  have hz : 286*L ≤ L^2*((286*L)^S.card*t) :=
    (show 286*L ≤ L^2 by nlinarith).trans (Nat.le_mul_of_pos_right _ hm)
  change point b n ≤ L^2*(286*L)^S.card*t
  rw [mul_assoc]
  have := hw j
  have := hx j
  omega

/-- At every sufficiently late endpoint, one of a short list of power-of-two
lags gives a divisor avoiding d and all denominators. The size estimate
is uniform and uses the return at least 2^q turns before the endpoint. -/
theorem windows (h : Chain word b) {d : ℕ} (hd : 0 < d) (q n : ℕ)
    (hn : 2^(q+(bad d).card) ≤ n) :
    ∃ k ≤ (bad d).card, ∃ t : ℕ, 0 < t ∧ t.Coprime d ∧ t.Coprime 2288 ∧
      (∀ l, t.Coprime (b l)) ∧
      t ∣ point b n - point b (n-2^(q+k)) ∧
      point b n ≤ point b (n-2^q)^2 * (286 * point b (n-2^q))^(bad d).card * t := by
  let S := bad d
  let I := Fin (S.card+1)
  let r (j : I) := 2^(q+j.val)
  let i (j : I) := n - r j
  let x (j : I) := point b (i j)
  have hr (j) : r j ≤ n := (Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_left (Nat.le_of_lt_succ j.isLt) q)).trans hn
  have ht (j) : i j + r j = n := Nat.sub_add_cancel (hr _)
  have hp (j) : 0 < r j := by unfold r; positivity
  have hij : Function.Injective x := by
    intro j k he
    have hi : i j = i k := (increasing h).injective he
    have hh : r j = r k := by have := ht j; have := ht k; omega
    have := (pow_right_strictMono₀ (show (1:ℕ) < 2 by decide)).injective hh
    exact Fin.ext (Nat.add_left_cancel this)
  have hs (j : I) (p : ℕ) (hp' : p.Prime) (he : p ∣ 2288*19512*(n-i j)) : p ∈ S := by
    apply hp'.mem_primeFactors _ (show 2288*19512*d ≠ 0 by positivity)
    rw [show n-i j = r j by have := ht j; omega] at he
    apply dvd_mul_of_dvd_left _ d
    rcases hp'.dvd_mul.mp he with h₁|h₂
    · exact h₁
    exact dvd_mul_of_dvd_left ((hp'.dvd_of_dvd_pow h₂).trans (by decide : 2 ∣ 2288)) _
  obtain ⟨j,t,h₀,ho,hc,hp',hv,hw⟩ := select h S (fun _ h => (Nat.mem_primeFactors.mp h).1)
    (by simp [I]) (l := n - 2^q) i (fun _ _ he => hij (congrArg (point b) he))
    (fun j => Nat.sub_le_sub_left (Nat.pow_le_pow_right (by decide) (Nat.le_add_right q j.val)) n)
    (fun j => by have := ht j; have := hp j; omega) hs
  refine ⟨j.val,Nat.le_of_lt_succ j.isLt,t,h₀,?_,hc,hp',hv,hw⟩
  by_contra hh
  obtain ⟨p,hp'',h₁,h₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
  exact ho p (hp''.mem_primeFactors (dvd_mul_of_dvd_right h₂ _) (by positivity)) h₁

lemma square_step (h : Chain word b) (i : ℕ) : point b i ^ 2 ≤ point b (i+1) := by
  have hm : 286 ≤ b (8*i) := margin h i
  have h₁ : 16 * b (8*i) ≤ b (8*i+1) := by
    apply Nat.le_of_mul_le_mul_left _ (word_ok.pos (8*i))
    rw [h.law]
    have hl := word_cap (8*i)
    calc
      _ ≤ 16*(16*b (8*i)) := Nat.mul_le_mul_right _ hl
      _ ≤ _ := by nlinarith
  have h₂ : b (8*i)^2 ≤ b (8*i+1+1) := by
    apply Nat.le_of_mul_le_mul_left _ (word_ok.pos (8*i+1))
    rw [h.law]
    calc
      _ ≤ 16*b (8*i)^2 := Nat.mul_le_mul_right _ (word_cap _)
      _ ≤ (16*b (8*i))^2 := by nlinarith
      _ ≤ b (8*i+1)^2 := Nat.pow_le_pow_left h₁ _
      _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  exact h₂.trans ((growth h).monotone (by omega : 8*i+1+1 ≤ 8*(i+1)))

lemma grow_gap (h : Chain word b) (i r : ℕ) :
    point b i ^ (2^r) ≤ point b (i+r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ (2:ℕ) r,pow_mul,← Nat.add_assoc]
    exact (Nat.pow_le_pow_left ih _).trans (square_step h _)

/-- Uniform in the terminal index. The earlier return is at a power-of-two
lag from a fixed finite list depending only on d and m. -/
theorem large_factor (h : Chain word b) {d : ℕ} (hd : 0 < d) (m : ℕ) :
    ∃ q : ℕ, ∀ n ≥ 2^(q+(bad d).card), ∃ k ≤ (bad d).card, ∃ t : ℕ,
      0 < t ∧ t.Coprime d ∧ t.Coprime 2288 ∧ (∀ l, t.Coprime (b l)) ∧
      t ∣ point b n - point b (n-2^(q+k)) ∧ point b n ^ m ≤ t^(m+1) := by
  let s := (bad d).card
  let c := 2+2*s
  obtain ⟨q,hq⟩ : ∃ q : ℕ, c*(m+1) ≤ 2^(2^q) := by
    refine ⟨c*(m+1),?_⟩
    exact (Nat.lt_two_pow_self (n := c*(m+1))).le.trans (Nat.lt_two_pow_self (n := 2^(c*(m+1)))).le
  refine ⟨q,fun n hn => ?_⟩
  obtain ⟨k,hk,t,ht,hd',hu,hp,hv,he⟩ := windows h hd q n hn
  refine ⟨k,hk,t,ht,hd',hu,hp,hv,?_⟩
  let L := point b (n-2^q)
  have hl : 286 ≤ L := margin h _
  have hc : point b n ≤ L^c*t := by
    unfold c
    rw [pow_add,pow_mul]
    exact he.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by rw [pow_two]; exact Nat.mul_le_mul_right _ hl) _)))
  have hn' : 2^q ≤ n := (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)).trans hn
  have hh : (L^c)^(m+1) ≤ point b n := by
    rw [← pow_mul]
    refine (Nat.pow_le_pow_right (by omega : 0 < L) hq).trans ?_
    have hg := grow_gap h (n-2^q) (2^q)
    rwa [Nat.sub_add_cancel hn'] at hg
  apply Nat.le_of_mul_le_mul_left _ (show 0 < point b n by have := margin h n; omega)
  rw [← pow_succ']
  exact (Nat.pow_le_pow_left hc _).trans (by rw [mul_pow]; exact Nat.mul_le_mul_right _ hh)

/-- Application to the actual, uniquely decoded witnesses for any real t. -/
theorem test_outside {z : ℝ} (hz : Test word z) (P m : ℕ) :
    let b := witness word z
    ∃ q : ℕ, ∀ n ≥ 2^(q+(bad P.factorial).card),
      ∃ k ≤ (bad P.factorial).card, ∃ t : ℕ, 0 < t ∧
        (∀ p : ℕ, p.Prime → p ∣ t → P < p) ∧ t.Coprime 2288 ∧
        (∀ l, t.Coprime (b l)) ∧ t ∣ point b n - point b (n-2^(q+k)) ∧
        point b n ^ m ≤ t^(m+1) := by
  have h := (test_data word_ok hz).chain
  obtain ⟨q,hq⟩ := large_factor h (Nat.factorial_pos P) m
  refine ⟨q,fun n hn => ?_⟩
  obtain ⟨k,hk,t,ht,hc,hr⟩ := hq n hn
  refine ⟨k,hk,t,ht,fun p hp hd => ?_,hr⟩
  by_contra! hu
  exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hd,Nat.dvd_factorial hp.pos hu⟩ hc

def obstacles (n : ℕ) (D : Finset ℕ) :=
  ((Finset.range (n+1)).filter Nat.Prime) ∪ D.filter Nat.Prime

lemma obstacle_size (n : ℕ) (D : Finset ℕ) :
    (obstacles n D).card ≤ n/2+1+D.card := by
  apply (Finset.card_union_le _ _).trans
  refine Nat.add_le_add ?_ (Finset.card_filter_le _ _)
  rw [← Finset.card_range (n/2+1)]
  apply Finset.card_le_card_of_injOn (fun p => if p = 2 then 0 else p/2)
  · intro p hp
    simp only [Finset.mem_coe,Finset.mem_filter,Finset.mem_range] at hp ⊢
    split <;> omega
  intro p hp q hq he
  have h₁ := (Finset.mem_filter.mp hp).2
  have h₂ := (Finset.mem_filter.mp hq).2
  have := h₁.two_le
  have := h₂.two_le
  have := h₁.eq_two_or_odd
  have := h₂.eq_two_or_odd
  dsimp only at he
  split at he <;> split at he <;> omega

lemma obstacle_primes {n : ℕ} (hn : 512 ≤ n) (D : Finset ℕ) {j : ℕ} (hj : j < n)
    (p : ℕ) (hp : p.Prime) (hd : p ∣ 2288*19512*(n-j)) : p ∈ obstacles n D := by
  apply Finset.mem_union_left
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,hp⟩
  rcases hp.dvd_mul.mp hd with he|he
  · have hfac : 2288*19512 = 2^7 * 3^2 * 11 * 13 * 271 := by decide
    rw [hfac] at he
    simp only [hp.dvd_mul] at he
    rcases he with (((h|h)|h)|h)|h
    · have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow h); omega
    · have := Nat.le_of_dvd (by decide : 0 < 3) (hp.dvd_of_dvd_pow h); omega
    · have := Nat.le_of_dvd (by decide : 0 < 11) h; omega
    · have := Nat.le_of_dvd (by decide : 0 < 13) h; omega
    · have := Nat.le_of_dvd (by decide : 0 < 271) h; omega
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hj) he
  omega

lemma slack (k : ℕ) (hk : 16 ≤ k) : 50*(k+1)^2 ≤ 2^k := by
  induction k,hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ (2:ℕ) k]
    nlinarith

/-- At endpoint n, even after excluding all primes up to n and any
additional n/4 primes, there is a large permanent divisor. -/
theorem wide_factor (h : Chain word b) (n : ℕ) (hn : 512 ≤ n)
    (D : Finset ℕ) (hD : D.card ≤ n/4) :
    ∃ i ≤ n/2+1+n/4, ∃ t : ℕ, 1 < t ∧ (∀ p : ℕ, p.Prime → p ∣ t → n < p ∧ p ∉ D) ∧
      t.Coprime 2288 ∧ (∀ k, t.Coprime (b k)) ∧ t ∣ point b n - point b i ∧
      point b n ^ n ≤ t^(n+1) := by
  let S := obstacles n D
  let s := S.card
  have hs : s ≤ n/2+1+n/4 := (obstacle_size n D).trans (Nat.add_le_add_left hD _)
  have hprime (p : ℕ) (hp : p ∈ S) : p.Prime := by
    rcases Finset.mem_union.mp hp with h|h <;> exact (Finset.mem_filter.mp h).2
  let I := Fin (s+1)
  have hi (j : I) : j.val ≤ s := Nat.le_of_lt_succ j.isLt
  have hj (j : I) : j.val < n := by have := hi j; omega
  obtain ⟨j,t,ht,ho,hc,hp,hv,he⟩ := select h S hprime (by simp [I,s])
    (fun j : I => j.val) Fin.val_injective hi hj (fun j => obstacle_primes hn D (hj j))
  let L := point b s
  have hL : 286 ≤ L := margin h _
  have hl : point b n ≤ L^(2+2*s)*t := by
    rw [pow_add,pow_mul]
    exact he.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by rw [pow_two]; exact Nat.mul_le_mul_right _ hL) _)))
  have hh : (L^(2+2*s))^(n+1) ≤ point b n := by
    rw [← pow_mul]
    have ha : (2+2*s)*(n+1) ≤ 2^(n-s) := by
      apply le_trans _ (slack (n-s) (by omega))
      have h₁ : 2+2*s ≤ 10*(n-s+1) := by omega
      have h₂ : n+1 ≤ 5*(n-s+1) := by omega
      exact (Nat.mul_le_mul h₁ h₂).trans (by ring_nf; exact le_rfl)
    have hg := grow_gap h s (n-s)
    rw [Nat.add_sub_of_le (by omega : s ≤ n)] at hg
    exact (Nat.pow_le_pow_right (by omega : 0 < L) ha).trans hg
  have hy := margin h n
  have hb : point b n^n ≤ t^(n+1) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < point b n by omega)
    rw [← pow_succ']
    exact (Nat.pow_le_pow_left hl _).trans (by rw [mul_pow]; exact Nat.mul_le_mul_right _ hh)
  have ht' : 1 < t := by
    by_contra! ht'
    rw [show t = 1 by omega,one_pow] at hb
    have := le_self_pow₀ (show 1 ≤ point b n by omega) (by omega : n ≠ 0)
    omega
  refine ⟨j.val,(hi j).trans hs,t,ht',?_,hc,hp,hv,hb⟩
  intro p hpp hd
  have h₁ : p ∉ S := fun hh => ho p hh hd
  exact ⟨lt_of_not_ge (fun h => h₁ (Finset.mem_union_left _ (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h),hpp⟩))),
    fun h => h₁ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h,hpp⟩))⟩

end OddGreedy.PowerTest.Outside

/- The independent local expansion for pairs of returns. -/
namespace OddGreedy.PowerTest.LocalGain
open Forced OddGreedy.PowerTest.Dyadic Outside Sieve

variable {b : ℕ → ℕ}

def nextMod (p m k : ℕ) := if m = p*p ∧ word k = p then p else m

/-- Test the reachable residues. A second digit matters only at the
critical class at phase 6 for 11. -/
def walk (p : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | _, _, _, 0 => true
  | m, k, x, r+1 =>
    let d := nextMod p m k
    x % p != 0 && !(every (fun y =>
      word k * y % m != x * (x+word (k+1)) % m ||
      !(walk p d (k+1) y r)) d)

lemma walk_ok (h : Chain word b) (i k p m r : ℕ) (hp : p.Prime)
    (hd : p ∣ 2288) (hm : p ∣ m) (hn : 0 < m) :
    walk p m k (b (8*i+k) % m) r = true := by
  induction r generalizing m k with
  | zero => rfl
  | succ r ih =>
    let d := nextMod p m k
    have h₁ : p ∣ d ∧ 0 < d ∧ m ∣ word k * d := by
      unfold d nextMod
      split
      · rename_i he
        exact ⟨dvd_rfl,hp.pos,by rw [he.1,he.2]⟩
      exact ⟨hm,hn,dvd_mul_left _ _⟩
    have hu := hp.coprime_iff_not_dvd.mp ((Outside.unit h (8*i+k)).symm.of_dvd_left hd)
    rw [walk]
    simp only [Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true',Nat.mod_mod_of_dvd _ hm]
    refine ⟨fun hh => hu (Nat.dvd_of_mod_eq_zero hh),?_⟩
    apply Bool.eq_false_iff.mpr
    intro bad
    have ht := every_iff.mp bad _ (Nat.mod_lt (b (8*i+(k+1))) h₁.2.1)
    have hh := ((Nat.mod_modEq (b (8*i+(k+1))) d).mul_left' (word k)).of_dvd h₁.2.2
    rw [law h] at hh
    have hx := Nat.mod_modEq (b (8*i+k)) m
    have he := hh.trans (hx.mul (hx.add_right (word (k+1)))).symm
    simp only [Bool.or_eq_true,bne_iff_ne,Bool.not_eq_true'] at ht
    exact (Bool.eq_false_iff.mp (ht.resolve_left (not_not.mpr he)))
      (ih _ _ h₁.1 h₁.2.1)

def digits (p k : ℕ) := if p = 11 ∧ k = 6 then 121 else p

def check (p : ℕ) := every (fun k => every (fun x =>
  (2*x+word (k+1))%p != 0 || !(walk p (digits p k) k x 8)) (digits p k)) 8

set_option maxHeartbeats 0 in
lemma regular_table : check 11 = true ∧ check 13 = true := by decide +kernel

lemma regular (h : Chain word b) (i k p : ℕ) (hk : k < 8) (hp : p = 11 ∨ p = 13) :
    ¬ p ∣ 2*b (8*i+k)+word (k+1) := by
  have hp' : p.Prime := by rcases hp with rfl|rfl <;> decide
  have hd : p ∣ 2288 := by rcases hp with rfl|rfl <;> decide
  have hc : check p = true := by
    rcases hp with rfl|rfl
    · exact regular_table.1
    exact regular_table.2
  have hm : p ∣ digits p k ∧ 0 < digits p k := by
    unfold digits
    split
    · rename_i he
      rw [he.1]
      decide
    exact ⟨dvd_rfl,hp'.pos⟩
  have ht := every_iff.mp (every_iff.mp hc k hk) _ (Nat.mod_lt (b (8*i+k)) hm.2)
  have hw := walk_ok h i k p (digits p k) 8 hp' hd hm.1 hm.2
  simp only [hw,Bool.not_true,Bool.or_false,bne_iff_ne] at ht
  intro hh
  have he := (((Nat.mod_modEq (b (8*i+k)) (digits p k)).of_dvd hm.1).mul_left 2).add_right
    (word (k+1))
  exact ht (Nat.mod_eq_zero_of_dvd ((he.dvd_iff dvd_rfl).mpr hh))

def matchTurn (b : ℕ → ℕ) (i j : ℕ) :=
  ∀ k < 8, b (8*i+k) ≡ b (8*j+k) [MOD 572]

def chord (b : ℕ → ℕ) (i j k : ℕ) := b (8*i+k) + b (8*j+k) + word (k+1)

lemma coprime (h : Chain word b) {i j : ℕ} (hm : matchTurn b i j) (k : ℕ) (hk : k < 8) :
    (chord b i j k).Coprime 143 := by
  have hh (p : ℕ) (hp : p = 11 ∨ p = 13) : p.Coprime (chord b i j k) := by
    have hd : p ∣ 572 := by rcases hp with rfl|rfl <;> decide
    have hp' : p.Prime := by rcases hp with rfl|rfl <;> decide
    apply hp'.coprime_iff_not_dvd.mpr
    have he : 2*b (8*i+k)+word (k+1) ≡ chord b i j k [MOD p] := by
      rw [two_mul]
      exact (((hm k hk).of_dvd hd).add_left _).add_right _
    exact fun hd' => regular h i k p hk hp ((he.dvd_iff dvd_rfl).mpr hd')
  exact ((hh _ (.inl rfl)).mul_left (hh _ (.inr rfl))).symm

def gap (b : ℕ → ℕ) (i j k : ℕ) := b (8*j+k) - b (8*i+k)

lemma sec (h : Chain word b) {i j : ℕ} (hij : i < j) (k : ℕ) :
    word k * gap b i j (k+1) = chord b i j k * gap b i j k := by
  have hh (l : ℕ) := Nat.sub_add_cancel (growth h (by omega : 8*i+l < 8*j+l)).le
  unfold gap chord
  linear_combination (norm := ring) law h j k - law h i k +
    word k * hh (k+1) - (b (8*i+k)+b (8*j+k)+word (k+1)) * hh k

def Scale (d x y : ℕ) := ∃ u, u.Coprime 2288 ∧ d*y = u*x

lemma Scale.trans {d e x y z : ℕ} (h : Scale d x y) (g : Scale e y z) :
    Scale (d*e) x z := by
  obtain ⟨s,hs,he⟩ := h
  obtain ⟨t,ht,hf⟩ := g
  exact ⟨s*t,hs.mul_left ht,by rw [mul_assoc,hf,mul_left_comm,he]; ring⟩

lemma lift_unit {u : ℕ} (ho : Odd u) (hc : u.Coprime 143) : u.Coprime 2288 :=
  ((Nat.coprime_two_left.mpr ho).symm.pow_right 4).mul_right hc

lemma double (h : Chain word b) {i j : ℕ} (hij : i < j) (hm : matchTurn b i j)
    (k : ℕ) (hk : k+1 < 8) (ha : 2 ∣ word k) (hc : Odd (word (k+1)))
    (hd : 4 ∣ word (k+2)) :
    Scale (word k / 2 * word (k+1)) (gap b i j k) (gap b i j (k+2)) := by
  have hodd (i k : ℕ) := Nat.odd_iff.mp (h.adm (8*i+k)).2.1
  have ho : Odd (chord b i j k) := by
    have := hodd i k
    have := hodd j k
    have := Nat.odd_iff.mp hc
    rw [Nat.odd_iff,chord]
    omega
  have hh : chord b i j (k+1)%4 = 2 := by
    have := hodd i (k+1)
    have hx := (hm _ hk).of_dvd (by decide : 4 ∣ 572)
    unfold Nat.ModEq at hx
    change 4 ∣ word (k+1+1) at hd
    unfold chord
    omega
  have hu := lift_unit ho (coprime h hm k (by omega))
  have hv := lift_unit (show Odd (chord b i j (k+1)/2) from Nat.odd_iff.mpr (by omega))
    ((coprime h hm _ hk).of_dvd_left (by
      refine ⟨2,?_⟩
      omega))
  refine ⟨chord b i j k * (chord b i j (k+1)/2),hu.mul_left hv,?_⟩
  apply Nat.mul_left_cancel (by decide : 0 < 2)
  rw [← mul_assoc 2,← mul_assoc 2, Nat.mul_div_cancel' ha,mul_assoc,sec h hij,
    mul_left_comm (word k),sec h hij]
  have he : 2 * (chord b i j (k+1)/2) = chord b i j (k+1) := by omega
  nth_rw 1 [← he]
  ring


def gain : ℕ := 20939776

lemma one_turn (h : Chain word b) {i j : ℕ} (hij : i < j) (hm : matchTurn b i j) :
    Scale gain (point b j - point b i) (point b (j+1) - point b (i+1)) := by
  have hh := double h hij hm
  have he := (((hh 0 (by decide) (by decide) (by decide) (by decide)).trans
    (hh 2 (by decide) (by decide) (by decide) (by decide))).trans
    (hh 4 (by decide) (by decide) (by decide) (by decide))).trans
    (hh 6 (by decide) (by decide) (by decide) (by decide))
  exact he

lemma turns_scale (h : Chain word b) {i j : ℕ} (hij : i < j) (k : ℕ)
    (hm : ∀ r < k, matchTurn b (i+r) (j+r)) :
    Scale (gain^k) (point b j - point b i) (point b (j+k) - point b (i+k)) := by
  induction k with
  | zero => exact ⟨1,by decide,by simp⟩
  | succ k ih =>
    rw [pow_succ]
    exact (ih fun r hr => hm r (by omega)).trans (one_turn h (by omega) (hm k (by omega)))

lemma cop_gain {v : ℕ} (hv : v.Coprime 2288) (k : ℕ) : v.Coprime (gain^k) :=
  ((hv.pow_right 4).of_dvd_right (by decide : gain ∣ 2288^4)).pow_right _

theorem exact_gain (h : Chain word b) {i j : ℕ} (hij : i < j) (k : ℕ)
    (hm : ∀ r < k, matchTurn b (i+r) (j+r)) (m : ℕ) :
    gain^(k+m) ∣ point b j - point b i ↔
      gain^m ∣ point b (j+k) - point b (i+k) := by
  obtain ⟨u,hu,he⟩ := turns_scale h hij k hm
  rw [← (cop_gain hu (k+m)).symm.dvd_mul_left (n := point b j - point b i),
    ← he,pow_add]
  exact Nat.mul_dvd_mul_iff_left (show 0 < gain^k by unfold gain; positivity)

lemma chord_even (h : Chain word b) (i j k : ℕ) (he : 2 ∣ word (k+1)) :
    2 ∣ chord b i j k :=
  dvd_add ((h.adm (8*i+k)).2.1.add_odd (h.adm (8*j+k)).2.1).two_dvd he

lemma transfer (h : Chain word b) {i j : ℕ} (hij : i < j) (k : ℕ)
    {d : ℕ} (hd : d ∣ gap b i j k) {u : ℕ} (hu : u ∣ chord b i j k)
    (e : ℕ) (he : word k * e = u*d) : e ∣ gap b i j (k+1) := by
  apply (Nat.mul_dvd_mul_iff_left (word_ok.pos k)).mp
  rw [sec h hij,he]
  exact Nat.mul_dvd_mul hu hd

lemma last_digit (h : Chain word b) {i j : ℕ} (hij : i < j) :
    matchTurn b i j ↔ 88*gain ∣ point b j - point b i := by
  have hgap (k) : b (8*i+k) ≡ b (8*j+k) [MOD 572] ↔ 572 ∣ gap b i j k :=
    Nat.modEq_iff_dvd' (growth h (by omega : 8*i+k < 8*j+k)).le
  constructor
  · intro hm
    have hv : 88 ∣ gap b i j 8 := by
      apply (Nat.mul_dvd_mul_iff_left (word_ok.pos 7)).mp
      rw [sec h hij,show word 7 * 88 = 2*572 by decide]
      exact Nat.mul_dvd_mul (chord_even h i j 7 (by decide)) ((hgap 7).mp (hm 7 (by decide)))
    obtain ⟨u,hu,he⟩ := one_turn h hij hm
    have hg : u.Coprime gain := by simpa using cop_gain hu 1
    apply ((hu.of_dvd_right (by decide : 88 ∣ 2288)).mul_right hg).symm.dvd_of_dvd_mul_left
    rw [← he,mul_comm 88]
    exact Nat.mul_dvd_mul_left _ hv
  intro h₀ k hk
  change 1842700288 ∣ gap b i j 0 at h₀
  have h₁ := transfer h hij 0 h₀ (one_dvd _) 230337536 (by decide)
  have h₂ := transfer h hij 1 h₁ (chord_even h i j 1 (by decide)) 41879552 (by decide)
  have h₃ := transfer h hij 2 h₂ (one_dvd _) 2617472 (by decide)
  have h₄ := transfer h hij 3 h₃ (chord_even h i j 3 (by decide)) 402688 (by decide)
  have h₅ := transfer h hij 4 h₄ (one_dvd _) 25168 (by decide)
  have h₆ := transfer h hij 5 h₅ (chord_even h i j 5 (by decide)) 4576 (by decide)
  have h₇ := transfer h hij 6 h₆ (one_dvd _) 572 (by decide)
  apply (hgap k).mpr
  interval_cases k
  · exact dvd_trans (by decide : 572 ∣ 1842700288) h₀
  · exact dvd_trans (by decide : 572 ∣ 230337536) h₁
  · exact dvd_trans (by decide : 572 ∣ 41879552) h₂
  · exact dvd_trans (by decide : 572 ∣ 2617472) h₃
  · exact dvd_trans (by decide : 572 ∣ 402688) h₄
  · exact dvd_trans (by decide : 572 ∣ 25168) h₅
  · exact dvd_trans (by decide : 572 ∣ 4576) h₆
  · exact h₇

/-- The complete phase code of k+1 turns agrees exactly when this single
return congruence holds. There is one fixed factor at the final phase. -/
theorem prefix_iff (h : Chain word b) {i j : ℕ} (hij : i < j) (k : ℕ) :
    (∀ r < k+1, matchTurn b (i+r) (j+r)) ↔
      88*gain^(k+1) ∣ point b j - point b i := by
  induction k with
  | zero => simp [last_digit h hij]
  | succ k ih =>
    have hs (hh : ∀ r < k+1, matchTurn b (i+r) (j+r)) :
        matchTurn b (i+(k+1)) (j+(k+1)) ↔ 88*gain^(k+1+1) ∣ point b j - point b i := by
      obtain ⟨u,hu,he⟩ := turns_scale h hij (k+1) hh
      have hc := (hu.of_dvd_right (by decide : 88 ∣ 2288)).mul_right (cop_gain hu (k+1+1))
      rw [last_digit h (by omega),← hc.symm.dvd_mul_left (n := point b j - point b i),← he,
        show 88*gain^(k+1+1) = gain^(k+1)*(88*gain) by rw [pow_succ _ (k+1)]; ring]
      exact (Nat.mul_dvd_mul_iff_left (show 0 < gain^(k+1) by unfold gain; positivity)).symm
    constructor
    · intro hh
      exact (hs (fun r hr => hh r (by omega))).mp (hh _ (by omega))
    intro hd
    have hh := ih.mpr ((Nat.mul_dvd_mul_left 88 (pow_dvd_pow gain (Nat.le_succ (k+1)))).trans hd)
    intro r hr
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr|rfl
    · exact hh _ hr
    exact (hs hh).mpr hd

lemma square_dvd (h : Chain word b) {i j : ℕ} (hij : i < j) :
    point b i ^ 2 ∣ point b j - point b i := by
  obtain ⟨w,he,_⟩ := turns h i (j-i)
  rw [Nat.add_sub_of_le hij.le] at he
  have hu := ((Outside.unit h (8*i)).of_dvd_right (by decide : 286 ∣ 2288)).pow_left 2
  apply hu.dvd_of_dvd_mul_left
  rw [Nat.mul_sub,he,Nat.add_sub_cancel_left]
  exact dvd_mul_right _ _

/-- Combine the full local gain with the initial square and any divisor
disjoint from the orbit and from the primes at which the maps divide. -/
theorem bound (h : Chain word b) {i j : ℕ} (hij : i < j) (k : ℕ)
    (hm : ∀ r < k, matchTurn b (i+r) (j+r)) {t : ℕ}
    (ht : t ∣ point b j - point b i) (hc : t.Coprime 2288) (hu : t.Coprime (point b i)) :
    point b i + t * (point b i ^ 2 * gain^k) ≤ point b j := by
  have hg : gain^k ∣ point b j - point b i :=
    (exact_gain h hij k hm 0).mpr (by rw [pow_zero]; exact one_dvd _)
  have hd := ((cop_gain (Outside.unit h (8*i)) k).pow_left 2).mul_dvd_of_dvd_of_dvd
    (square_dvd h hij) hg
  have hj := ((hu.pow_right 2).mul_right (cop_gain hc k)).mul_dvd_of_dvd_of_dvd ht hd
  have hl := increasing h hij
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) hj
  omega

/-- Every two distinct returns of a passing real parameter have
a finite first mismatch. This includes the missing square factor. -/
theorem test_mismatch {z : ℝ} (hz : Test word z) (i j : ℕ) (hij : i < j) :
    let b := witness word z
    ∃ k, (∀ r < k, matchTurn b (i+r) (j+r)) ∧ ¬matchTurn b (i+k) (j+k) ∧
      point b i + point b i ^ 2 * 20939776^k ≤ point b j := by
  classical
  let b := witness word z
  have h : Chain word b := (test_data word_ok hz).chain
  have hl (k) (hm : ∀ r < k, matchTurn b (i+r) (j+r)) :
      point b i + point b i ^ 2 * gain^k ≤ point b j := by
    simpa using bound h hij k hm (one_dvd _) (by decide) (Nat.coprime_one_left _)
  have hex : ∃ k, ¬ matchTurn b (i+k) (j+k) := by
    by_contra! hall
    let n := point b j
    have h₁ := hl n (fun r _ => hall r)
    have h₂ := (Nat.lt_two_pow_self (n := n)).trans_le
      (Nat.pow_le_pow_left (by decide : 2 ≤ gain) _)
    have h₃ := Nat.le_mul_of_pos_left (gain^n) (pow_pos (show 0 < point b i from
      (h.adm _).2.1.pos) 2)
    omega
  have hp (r) (hr : r < Nat.find hex) := not_not.mp (Nat.find_min hex hr)
  exact ⟨_,hp,Nat.find_spec hex,hl _ hp⟩

/-- Coupling at a single endpoint. Every prime of T is outside the
orbit, even after the chosen return. The first mismatch is measured
exactly by divisibility at the three local primes. -/
theorem test_joint {z : ℝ} (hz : Test word z) (n : ℕ) (hn : 512 ≤ n)
    (D : Finset ℕ) (hD : D.card ≤ n/4) :
    let b := witness word z
    ∃ i ≤ n/2+1+n/4, ∃ T : ℕ, 1 < T ∧
      (∀ p : ℕ, p.Prime → p ∣ T → n < p ∧ p ∉ D) ∧
      T.Coprime 2288 ∧ (∀ l, T.Coprime (b l)) ∧
      T ∣ point b n - point b i ∧ point b n ^ n ≤ T^(n+1) ∧
      ∃ k, (∀ r < k, matchTurn b (i+r) (n+r)) ∧ ¬matchTurn b (i+k) (n+k) ∧
        (k = 0 ∨ 88*gain^k ∣ point b n - point b i) ∧
        ¬ 88*gain^(k+1) ∣ point b n - point b i ∧
        point b i + T * (point b i ^ 2 * gain^k) ≤ point b n := by
  have h := (test_data word_ok hz).chain
  obtain ⟨i,hi,T,ht,hp,hc,hu,hd,hl⟩ := wide_factor h n hn D hD
  have hij : i < n := by omega
  have hm := test_mismatch hz i n hij
  dsimp only at hm
  obtain ⟨k,hk,hk',_⟩ := hm
  refine ⟨i,hi,T,ht,hp,hc,hu,hd,hl,k,hk,hk',?_,?_,bound h hij k hk hd hc (hu _)⟩
  · cases k with
    | zero => exact .inl rfl
    | succ k => exact .inr ((prefix_iff h hij k).mp hk)
  exact fun hd => hk' ((prefix_iff h hij k).mpr hd k (by omega))

/-- A growing set of distinct primes dividing differences at one
endpoint but absent from all the denominators. -/
theorem test_many_primes {z : ℝ} (hz : Test word z) (n : ℕ) (hn : 512 ≤ n) :
    let b := witness word z
    ∃ S : Finset ℕ, S.card = n/4+1 ∧ ∀ p ∈ S, Nat.Prime p ∧ n < p ∧
      (∀ l, ¬p ∣ b l) ∧ ∃ i ≤ n/2+1+n/4, p ∣ point b n - point b i := by
  let b := witness word z
  let ok (p : ℕ) := p.Prime ∧ n < p ∧ (∀ l, ¬p ∣ b l) ∧
    ∃ i ≤ n/2+1+n/4, p ∣ point b n - point b i
  suffices hh : ∀ k ≤ n/4+1, ∃ S : Finset ℕ, S.card = k ∧ ∀ p ∈ S, ok p from hh _ le_rfl
  intro k
  induction k with
  | zero => exact fun _ => ⟨∅,by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨D,hD,ho⟩ := ih (by omega)
    obtain ⟨i,hi,T,ht,hp,_,hu,hd,_⟩ := test_joint hz n hn D (by omega)
    obtain ⟨p,hp',hv⟩ := Nat.exists_prime_and_dvd (show T ≠ 1 by omega)
    obtain ⟨hl,he⟩ := hp p hp' hv
    refine ⟨insert p D,by rw [Finset.card_insert_of_notMem he,hD],?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl|hh
    · exact ⟨hp',hl,fun l => hp'.coprime_iff_not_dvd.mp ((hu l).of_dvd_left hv),i,hi,hv.trans hd⟩
    exact ho q hh

end OddGreedy.PowerTest.LocalGain

namespace OddGreedy.PowerTest.RationalWindows
open Filter Hyperreal Forced Moving OddGreedy.PowerTest.Dyadic
noncomputable section
set_option maxHeartbeats 1200000

variable {b : ℕ → ℕ}

def denom (q k : ℕ) := q^(2^k) * scale word k

lemma denom_bound (h : Chain word b) {i q C : ℕ} (hq : q ≤ point b i ^ C)
    (k : ℕ) : denom q k ≤ b (8*i+k)^(2*C+2) := by
  let r := 2*C+2
  let A := 32*16^r
  have ha : 0 < A := by unfold A; positivity
  have hb : A ≤ point b i ^ (C+2) := by
    have h₀ : 256 ≤ point b i := le_trans (by decide) (Outside.margin h i)
    refine le_trans ?_ (Nat.pow_le_pow_left h₀ _)
    unfold A r
    rw [show (32:ℕ) = 2^5 by decide,show (16:ℕ) = 2^4 by decide,show (256:ℕ) = 2^8 by decide,
      ← pow_mul,← pow_add,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply (Nat.le_mul_of_pos_left _ ha).trans
  change A * denom q k ≤ b (8*i+k)^r
  induction k with
  | zero =>
    rw [denom,pow_zero,pow_one,scale,mul_one,Nat.add_zero,show r = C+2+C by unfold r; omega,pow_add]
    exact Nat.mul_le_mul hb hq
  | succ k ih =>
    have hx : b (8*i+k)^2 ≤ 16*b (8*i+(k+1)) := by
      rw [pow_two]
      apply le_trans _ (Nat.mul_le_mul_right _ (word_cap k))
      rw [Dyadic.law h]
      exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    have hd : denom q (k+1) = 2*word k * denom q k ^ 2 := by
      rw [denom,denom,pow_succ (2:ℕ) k,pow_mul,scale,mul_pow]
      ring
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 16^r by positivity)
    rw [hd]
    calc
      _ ≤ 16^r * (A * (2*16 * denom q k^2)) := by gcongr; exact word_cap _
      _ = (A * denom q k)^2 := by unfold A; ring
      _ ≤ (b (8*i+k)^r)^2 := Nat.pow_le_pow_left ih _
      _ = (b (8*i+k)^2)^r := by rw [← pow_mul,← pow_mul,mul_comm r]
      _ ≤ _ := by rw [← mul_pow]; exact Nat.pow_le_pow_left hx _

def tracks (b : ℕ → ℕ) (i : ℕ) (x : ℝ) (n : ℕ) :=
  ∀ j ≤ n, |wave word j x - 2*(b (8*i+j):ℝ)| ≤ 18

/-- One window length works for every chain and every starting return,
including the initial return. -/
theorem finite_window (C : ℕ) :
    ∃ N, ∀ b, Chain word b → ∀ i (p : ℤ) (q : ℕ), 0 < q → q ≤ point b i ^ C →
      ¬ tracks b i ((p:ℝ)/q) N := by
  by_contra! bad
  choose b h i p q hq hq' he using fun n : ℕ => bad (2*n)
  let f (s : ℕ) := ofSeq fun n => (b n (8*i n+(n+s)):ℝ)
  let y (n : ℕ) := (p n:ℝ)/q n
  let g (s : ℕ) := ofSeq fun n => wave word (n+s) (y n)
  have hF : Frame word f g := by
    refine ⟨word_ok,?_,?_,?_,?_,?_⟩
    · intro s
      apply (ofSeq_le_ofSeq (f := fun _ => 1)).mpr
      exact Eventually.of_forall fun n => by exact_mod_cast ((h n).adm (8*i n+(n+s))).2.1.pos
    · rintro s ⟨k,hk⟩
      apply (le_trans (le_abs_self _) hk).not_gt
      apply (ofSeq_lt_ofSeq (f := fun n => ((2:ℝ)^n)^k)).mpr
      apply Eventually.filter_mono Nat.hyperfilter_le_atTop
      filter_upwards [eventually_ge_atTop (2*(k+1))] with n hn
      rw [← pow_mul]
      have hg := (Nat.le_mul_of_pos_left (2^(2^(8*i n+(n+s)))) (by decide : 0 < 16)).trans
        (Mahler.height (h n) _)
      exact_mod_cast (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ))
        ((exponent k n hn).trans_le (Nat.pow_le_pow_right (by decide)
          (by omega : n ≤ 8*i n+(n+s))))).trans_le hg
    · intro s
      apply (slow_nat 18).down
      change |ofSeq (fun n => wave word (n+s) (y n) - 2*(b n (8*i n+(n+s)):ℝ))| ≤ 18
      rw [abs_seq]
      apply (ofSeq_le_ofSeq (g := fun _ => 18)).mpr
      apply Eventually.filter_mono Nat.hyperfilter_le_atTop
      filter_upwards [eventually_ge_atTop s] with n hn
      exact he n (n+s) (by omega)
    · intro s
      change ofSeq (fun n => (word (n+s):ℝ)*b n (8*i n+(n+s+1))) =
        ofSeq (fun n => (b n (8*i n+(n+s)):ℝ)*(b n (8*i n+(n+s))+(word (n+s+1):ℝ)))
      exact eq_seq.mpr (Eventually.of_forall fun n => by exact_mod_cast Dyadic.law (h n) (i n) (n+s))
    · intro s
      change ofSeq (fun n => wave word (n+s) (y n) ^ 2) =
        ofSeq (fun n => 2*(word (n+s):ℝ)*wave word (n+s+1) (y n))
      exact eq_seq.mpr (Eventually.of_forall fun n => word_ok.squaring (n+s) (y n))
  apply hF.no_rational (h 0) (2*C+2) (fun s => whole_nat (fun n => b n (8*i n+(n+s))))
  intro s
  let d n := denom (q n) (n+s)
  refine ⟨ofSeq (fun n => (d n:ℝ)),whole_nat d,?_,?_,?_⟩
  · apply (ofSeq_lt_ofSeq (f := fun _ => 0)).mpr
    exact Eventually.of_forall fun n => by
      exact_mod_cast Nat.mul_pos (pow_pos (hq n) (2^(n+s))) (word_ok.scale_pos (n+s))
  · apply (ofSeq_le_ofSeq (g := fun n => (b n (8*i n+(n+s)):ℝ)^(2*C+2))).mpr
    exact Eventually.of_forall fun n => by
      exact_mod_cast denom_bound (h n) (hq' n) (n+s)
  refine ⟨fun n => p n ^ (2^(n+s)),?_⟩
  change ofSeq _ = ofSeq (fun n => (d n:ℝ)*wave word (n+s) (y n))
  apply eq_seq.mpr
  apply Eventually.of_forall
  intro n
  have h₁ : (q n:ℝ) ≠ 0 := by exact_mod_cast (hq n).ne'
  have h₂ : (scale word (n+s):ℝ) ≠ 0 := by exact_mod_cast (word_ok.scale_pos _).ne'
  simp only [wave,d,y,denom,Int.cast_pow,Nat.cast_mul,Nat.cast_pow,div_pow]
  field_simp

set_option maxHeartbeats 1400000

lemma stability {x y R : ℝ} (hx : |x|+1 ≤ R) (hy : |y| ≤ R) (n : ℕ) :
    |x^n-y^n| ≤ |x-y| * R^n := by
  have hR := (abs_nonneg y).trans hy
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = |x*(x^n-y^n)+(x-y)*y^n| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ |x| * (|x-y| * R^n) + |x-y| * R^n := by
        rw [abs_mul,abs_mul (x-y),abs_pow]
        exact add_le_add (mul_le_mul_of_nonneg_left ih (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy _) (abs_nonneg _))
      _ = (|x|+1)*(|x-y| * R^n) := by ring
      _ ≤ R*(|x-y| * R^n) := mul_le_mul_of_nonneg_right hx (by positivity)
      _ = _ := by ring

lemma offset_bound {b : ℕ → ℕ} {t : ℝ} (h : Data word b t) (u : ℕ) :
    |wave word u t - 2*(b u:ℝ)| ≤ 17 := by
  have hu := abs_le.mp (h.center u)
  have hw : (word (u+1):ℝ) ≤ 16 := by exact_mod_cast word_cap _
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (word (u+1))]

lemma close_tracks {b : ℕ → ℕ} {t : ℝ} (h : Data word b t) (i N : ℕ) {y : ℝ}
    (hy : |wave word (8*i) t - y| * (point b i:ℝ)^(2*2^N) ≤ 1) :
    tracks b i y N := by
  let x := wave word (8*i) t
  let X := (point b i:ℝ)
  have hx : 286 ≤ X := by unfold X; exact_mod_cast Outside.margin h.chain i
  have ho : |x - 2*X| ≤ 17 := offset_bound h _
  have h₀ : |x-y| ≤ 1 := (le_mul_of_one_le_right (abs_nonneg _)
    (one_le_pow₀ (by linarith : 1 ≤ X) (n := 2*2^N))).trans hy
  have h₁ : |x|+1 ≤ X^2 := by
    rw [abs_le] at ho
    rcases le_total 0 x with ht|ht
    · rw [abs_of_nonneg ht]; nlinarith
    rw [abs_of_nonpos ht]; nlinarith
  have h₂ : |y| ≤ X^2 := by
    have := abs_sub_abs_le_abs_sub y x
    rw [abs_sub_comm y x] at this
    linarith
  intro j hj
  have h₃ : |x^(2^j)-y^(2^j)| ≤ 1 := by
    rw [pow_mul] at hy
    exact (stability h₁ h₂ (2^j)).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by nlinarith : 1 ≤ X^2) (Nat.pow_le_pow_right (by decide) hj))
      (abs_nonneg _)).trans hy)
  have hd : 1 ≤ (scale word j:ℝ) := by exact_mod_cast word_ok.scale_pos j
  have ha : |wave word j y - wave word (8*i+j) t| ≤ 1 := by
    change |y^(2^j)/(scale word j:ℝ) - _| ≤ 1
    have hs : x^(2^j) = (scale word j:ℝ)*wave word (8*i+j) t := Mahler.shift t i j
    have e : y^(2^j)/(scale word j:ℝ) - wave word (8*i+j) t =
        (y^(2^j)-x^(2^j))/(scale word j:ℝ) := by
      have hp : (scale word j:ℝ) ≠ 0 := by linarith
      rw [hs]
      field_simp
    rw [e,abs_div,abs_of_pos (by linarith : 0 < (scale word j:ℝ)),abs_sub_comm]
    exact div_le_one_of_le₀ (h₃.trans hd) (by linarith)
  exact (abs_sub_le _ (wave word (8*i+j) t) _).trans
    ((add_le_add ha (offset_bound h _)).trans (by norm_num))

/-- Uniform lower bound at every return, also uniform across chains. -/
theorem measure (C : ℕ) :
    ∃ N : ℕ, ∀ {b t}, Data word b t → ∀ i (p : ℤ) (q : ℕ), 0 < q → q ≤ point b i ^ C →
      1 < |wave word (8*i) t - (p:ℝ)/q| * (point b i:ℝ)^(2*2^N) := by
  obtain ⟨N,hN⟩ := finite_window C
  refine ⟨N,?_⟩
  intro b t h i p q hq hq'
  exact lt_of_not_ge fun he => hN b h.chain i p q hq hq' (close_tracks h i N he)

theorem test_wave_measure (C : ℕ) :
    ∃ N : ℕ, ∀ t, Test word t →
      let b := witness word t
      ∀ i (p : ℤ) (q : ℕ), 0 < q → q ≤ point b i ^ C →
        1 < |wave word (8*i) t - (p:ℝ)/q| * (point b i:ℝ)^(2*2^N) := by
  obtain ⟨N,hN⟩ := measure C
  refine ⟨N,?_⟩
  intro t ht
  exact hN (test_data word_ok ht)

variable {t : ℝ}

lemma scale_five (h : Chain word b) (n : ℕ) : scale word n ≤ b n ^ 5 := by
  have hp : 0 < 4*cap word n := Nat.mul_pos (by decide)
    ((word_ok.pos _).trans_le (word_ok.bound _))
  have hh : 2^(2^n) ≤ b n := (Nat.le_mul_of_pos_left _ (by decide : 0 < 16)).trans
    (Mahler.height h n)
  refine ((Nat.le_mul_of_pos_left _ hp).trans (scale_bound word_ok n)).trans ?_
  rw [show 4*word 0 = 2^5 by decide,← pow_mul,mul_comm 5,pow_mul]
  exact Nat.pow_le_pow_left hh _

lemma power_range (h : Data word b t) (n : ℕ) :
    286 ≤ t^(2^n) ∧ t^(2^n) ≤ (b n:ℝ)^7 := by
  have hb : 286 ≤ b n := (Outside.margin h.chain 0).trans
    ((Dyadic.growth h.chain).monotone (Nat.zero_le n))
  have hx : 286 ≤ (b n:ℝ) := by exact_mod_cast hb
  have hz : wave word n t ≤ (b n:ℝ)^2 := by
    have hh := (abs_le.mp (offset_bound h n)).2
    nlinarith
  refine ⟨hx.trans (h.upper n),?_⟩
  calc
    t^(2^n) = wave word n t * scale word n := by
      rw [wave,div_mul_cancel₀ _ (by exact_mod_cast (word_ok.scale_pos n).ne')]
    _ ≤ (b n:ℝ)^2*(b n:ℝ)^5 := mul_le_mul hz (by exact_mod_cast scale_five h.chain n)
      (by positivity) (by positivity)
    _ = _ := by ring

lemma return_measure (C : ℕ) :
    ∃ D : ℕ, ∀ {b t}, Data word b t → ∀ i (p : ℤ) (q : ℕ), 0 < q →
      (q:ℝ) ≤ (t^(2^(8*i)))^C →
      1 < |t^(2^(8*i)) - (p:ℝ)/q| * (t^(2^(8*i)))^D := by
  obtain ⟨N,hN⟩ := measure (7*C+5)
  refine ⟨2*2^N,?_⟩
  intro b t h i p q hq hq'
  have hv := power_range h (8*i)
  have hs : 1 ≤ (scale word (8*i):ℝ) := by exact_mod_cast word_ok.scale_pos _
  have hc : q ≤ b (8*i)^(7*C) := by
    rw [pow_mul]
    exact_mod_cast hq'.trans (pow_le_pow_left₀ (by linarith [hv.1]) hv.2 C)
  have hd : q * scale word (8*i) ≤ point b i ^ (7*C+5) := by
    rw [pow_add]
    exact Nat.mul_le_mul hc (scale_five h.chain _)
  have hh := hN h i p _ (Nat.mul_pos hq (word_ok.scale_pos _)) hd
  rw [wave,Nat.cast_mul,div_mul_eq_div_div,← sub_div,abs_div,
    abs_of_pos (by linarith : 0 < (scale word (8*i):ℝ))] at hh
  exact hh.trans_le (mul_le_mul (div_le_self (abs_nonneg _) hs)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (h.upper _) _) (by positivity) (abs_nonneg _))

/-- A restriction on the parameter alone. One exponent D works at
all dyadic powers of every passing t, including t itself. -/
theorem test_dyadic_measure (C : ℕ) :
    ∃ D : ℕ, ∀ t, Test word t → ∀ n : ℕ, ∀ (p : ℤ) (q : ℕ), 0 < q → (q:ℝ) ≤ (t^(2^n))^C →
      1 < |t^(2^n) - (p:ℝ)/q| * (t^(2^n))^D := by
  obtain ⟨D,hN⟩ := return_measure C
  refine ⟨(2+D)*256,?_⟩
  intro t ht n p q hq hq'
  have h := test_data word_ok ht
  let i := n/8+1
  let k := 2^(8*i-n)
  let x := t^(2^n)
  let y := (p:ℝ)/q
  have hx : 286 ≤ x := (power_range h n).1
  have h₁ : 1 ≤ x := by linarith
  have h₀ : 0 ≤ x := by linarith
  have hk : k ≤ 256 := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 8*i-n ≤ 8 by unfold i; omega)
  have hf : x^k = t^(2^(8*i)) := by
    unfold x k
    rw [← pow_mul,← pow_add,Nat.add_sub_of_le (by unfold i; omega : n ≤ 8*i)]
  have hqk : (↑(q^k):ℝ) ≤ (t^(2^(8*i)))^C := by
    rw [Nat.cast_pow,← hf,← pow_mul,mul_comm k,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hq' _
  have hh := hN h i (p^k) (q^k) (pow_pos hq _) hqk
  rw [Int.cast_pow,Nat.cast_pow,← div_pow,← hf] at hh
  change 1 < |x-y| * x^((2+D)*256)
  by_contra! hu
  have hl : |x-y| ≤ 1 :=
    (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ h₁)).trans hu
  have hy : |y| ≤ x^2 := by
    have := abs_sub_abs_le_abs_sub y x
    rw [abs_sub_comm y x,abs_of_nonneg h₀] at this
    nlinarith
  have ha := stability (by rw [abs_of_nonneg h₀]; nlinarith : |x|+1 ≤ x^2) hy k
  apply hh.not_ge
  calc
    _ ≤ |x-y| * (x^2)^k * (x^k)^D := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = |x-y| * x^((2+D)*k) := by
      rw [mul_assoc,← pow_mul x 2 k,← pow_mul x k D,← pow_add x,add_mul,mul_comm D k]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ (Nat.mul_le_mul_left _ hk))
      (abs_nonneg _)).trans hu

end
end OddGreedy.PowerTest.RationalWindows
