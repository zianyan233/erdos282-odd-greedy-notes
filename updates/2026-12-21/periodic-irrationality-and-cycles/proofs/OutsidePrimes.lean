import CycleArithmetic

/-! # Large factors which avoid every witness on each of the three cycles -/

namespace OddGreedy.PowerTest.Returns
open Wide OddGreedy.PowerTest.Dyadic
open Outside (avoid strip obstacles obstacle_size slack)
set_option maxHeartbeats 1400000
variable {r : ℕ} {b : ℕ → ℕ}

lemma compare (hr : r < 3) (h : Chain (cycle r) b) {i j t : ℕ} (ht : t.Coprime (modulus r))
    (he : point b i ≡ point b j [MOD t]) (k : ℕ) :
    b (8*i+k) ≡ b (8*j+k) [MOD t] := by
  induction k with
  | zero => exact he
  | succ k ih =>
    apply Nat.ModEq.cancel_left_of_coprime (ht.of_dvd_right (letter_dvd hr k)).gcd_eq_one
    rw [law h,law h]
    exact ih.mul (ih.add_right _)

/-- A factor prime to the first return and to the symbol primes stays prime to every
denominator, even beyond the two returns defining it. -/
lemma permanent (hr : r < 3) (h : Chain (cycle r) b) {i l t : ℕ} (hl : 0 < l)
    (ht : t.Coprime (modulus r)) (hi : t.Coprime (point b i))
    (he : point b i ≡ point b (i+l) [MOD t]) (n : ℕ) : t.Coprime (b n) := by
  have hs (m : ℕ) : point b i ≡ b (8*i+8*l*m) [MOD t] := by
    induction m with
    | zero => simpa [point] using (Nat.ModEq.refl (n := t) (point b i))
    | succ m ih =>
      apply ih.trans
      rw [Nat.mul_succ,show 8*i+(8*l*m+8*l) = 8*(i+l)+8*l*m by ring]
      exact compare hr h ht he _
  have hh : t.Coprime (b (8*i+8*l*n)) :=
    Nat.Coprime.symm (Nat.coprime_iff_gcd_eq_one.mpr ((hs n).gcd_eq.symm.trans hi.symm.gcd_eq_one))
  exact hh.of_dvd_right (divides hr h (by
    have := Nat.le_mul_of_pos_left n (show 0 < 8*l by omega)
    omega))

/-- Any family of distinct earlier indices works if S contains the
prime divisors of the constants and all lags. -/
lemma select {I : Type} [Fintype I] (hr : r < 3) (h : Chain (cycle r) b) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) (hs : S.card < Fintype.card I)
    {n l : ℕ} (i : I → ℕ) (hi : Function.Injective i) (hil : ∀ j, i j ≤ l)
    (hin : ∀ j, i j < n)
    (hpr : ∀ j (p : ℕ), p.Prime → p ∣ modulus r*mass r*(n-i j) → p ∈ S) :
    ∃ j, ∃ t : ℕ, 0 < t ∧ (∀ p ∈ S, ¬ p ∣ t) ∧ t.Coprime (modulus r) ∧
      (∀ k, t.Coprime (b k)) ∧ t ∣ point b n - point b (i j) ∧
      point b n ≤ point b l^3 * (286 * point b l)^S.card * t := by
  let lag (j : I) := n - i j
  let L := point b l
  let x (j : I) := point b (i j)
  have ht (j) : i j + lag j = n := Nat.add_sub_of_le (hin j).le
  have hp (j) : 0 < lag j := Nat.sub_pos_of_lt (hin j)
  have hx (j) : x j ≤ L := (increasing hr h).monotone (hil j)
  have hex (j) : ∃ w, point b n = x j + x j^2*w ∧
      cycle r 0 ^ 2 * (weight r 0 * w) ≡ mass r*lag j [MOD x j] := by
    simpa only [ht] using turns hr h (i j) (lag j)
  choose w hw hres using hex
  obtain ⟨j,hj⟩ := avoid S hs x (fun j => 286*w j) ((increasing hr h).injective.comp hi)
    (y := point b n) hx (fun j => by rw [hw j]; ring)
  have hlt : x j < point b n := (increasing hr h) (hin j)
  have hw' : 0 < w j := by
    by_contra! h₀
    have he := hw j
    rw [Nat.eq_zero_of_le_zero h₀,mul_zero] at he
    omega
  obtain ⟨t,htw,hout,hsize⟩ := strip S hS hw'
    (fun p hp k hk => hj p hp k (dvd_mul_of_dvd_right hk 286))
  have ht' : 0 < t := Nat.pos_of_dvd_of_pos htw hw'
  have cop : t.Coprime (modulus r*(mass r*lag j)) := by
    rw [← mul_assoc]
    by_contra hh
    obtain ⟨p,hp',h₁,h₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
    exact hout p (hpr j p hp' h₂) h₁
  obtain ⟨hu,hf⟩ := Nat.coprime_mul_iff_right.mp cop
  have hcop : t.Coprime (x j) := by
    by_contra hh'
    obtain ⟨p,hp',h₁,h₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh'
    have hm := ((hres j).dvd_iff h₂).mp (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (h₁.trans htw) _) _)
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp',h₁,hm⟩ hf
  have heq : x j ≡ point b n [MOD t] := by
    rw [hw j]
    exact (show x j ≡ x j + 0 [MOD t] by simp [Nat.ModEq]).trans
      ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right htw (x j^2))).symm.add_left _)
  have hper := permanent hr h (hp j) hu hcop (by rw [ht]; exact heq)
  refine ⟨j,t,ht',hout,hu,hper,(Nat.modEq_iff_dvd' hlt.le).mp heq,?_⟩
  have hb : 286 ≤ L := margin hr h _
  have hm : 1 ≤ (286*L)^S.card*t := Nat.mul_pos (by positivity) ht'
  have hy := Nat.mul_le_mul (Nat.pow_le_pow_left (hx j) 2) hsize
  have hz : L ≤ L^2*((286*L)^S.card*t) :=
    (show L ≤ L^2 by nlinarith).trans (Nat.le_mul_of_pos_right _ hm)
  have heq : point b n ≤ L^2*((286*L)^S.card*t) + L^2*((286*L)^S.card*t) := by
    rw [hw j]
    exact Nat.add_le_add ((hx j).trans hz) hy
  rw [← two_mul] at heq
  change point b n ≤ L^3*(286*L)^S.card*t
  rw [mul_assoc,pow_succ',mul_assoc]
  exact heq.trans (Nat.mul_le_mul_right _ (by omega))

lemma square_step (hr : r < 3) (h : Chain (cycle r) b) (i : ℕ) :
    point b i ^ 2 ≤ point b (i+1) := by
  obtain ⟨w,hw,_⟩ := turns hr h i 1
  have hx := increasing hr h (Nat.lt_succ_self i)
  have hp : 0 < w := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,mul_zero,add_zero] at hw
    exact hx.ne hw.symm
  rw [hw]
  exact (Nat.le_mul_of_pos_right _ hp).trans (Nat.le_add_left _ _)

lemma grow_gap (hr : r < 3) (h : Chain (cycle r) b) (i k : ℕ) :
    point b i ^ (2^k) ≤ point b (i+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (2:ℕ) k,pow_mul,← Nat.add_assoc]
    exact (Nat.pow_le_pow_left ih _).trans (square_step hr h _)

/-- Two extra prime divisors of the square sums. -/
def extras : Finset ℕ := {32429,252335059}

lemma obstacle_primes (hr : r < 3) {n : ℕ} (hn : 512 ≤ n) (D : Finset ℕ) {j : ℕ} (hj : j < n)
    (p : ℕ) (hp : p.Prime) (hd : p ∣ modulus r*mass r*(n-j)) :
    p ∈ obstacles n (D ∪ extras) := by
  have hmem (h : p ≤ n) : p ∈ obstacles n (D ∪ extras) :=
    Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp⟩)
  rcases hp.dvd_mul.mp hd with h|h
  · rcases hp.dvd_mul.mp h with h|h
    · apply hmem
      have hd : modulus r ∣ 2^5*5^2*11*13*17*19*23*29 := by interval_cases r <;> decide +kernel
      have hv := h.trans hd
      simp only [hp.dvd_mul] at hv
      rcases hv with ((((((hh|hh)|hh)|hh)|hh)|hh)|hh)|hh
      · have := Nat.le_of_dvd (by decide : 0 < 2^5) hh; omega
      · have := Nat.le_of_dvd (by decide : 0 < 5^2) hh; omega
      all_goals have := Nat.le_of_dvd (by decide) hh; omega
    have he : mass r ∣ 8*9*271*31*32429*252335059 := by interval_cases r <;> decide +kernel
    have hv := h.trans he
    simp only [hp.dvd_mul] at hv
    rcases hv with ((((hh|hh)|hh)|hh)|hh)|hh
    · exact hmem ((Nat.le_of_dvd (by decide : 0 < 8) hh).trans (by omega))
    · exact hmem ((Nat.le_of_dvd (by decide : 0 < 9) hh).trans (by omega))
    · exact hmem ((Nat.le_of_dvd (by decide : 0 < 271) hh).trans (by omega))
    · exact hmem ((Nat.le_of_dvd (by decide : 0 < 31) hh).trans (by omega))
    · have heq := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 32429)).mp hh
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_union_right _
        (by simp [extras,heq]),hp⟩)
    have heq := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 252335059)).mp hh
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_union_right _
      (by simp [extras,heq]),hp⟩)
  exact hmem ((Nat.le_of_dvd (Nat.sub_pos_of_lt hj) h).trans (Nat.sub_le _ _))

/-- At endpoint n, even after excluding all primes up to n and any
additional n/4 primes, there is a large permanent divisor. -/
theorem wide_factor (hr : r < 3) (h : Chain (cycle r) b) (n : ℕ) (hn : 512 ≤ n)
    (D : Finset ℕ) (hD : D.card ≤ n/4) :
    ∃ i ≤ n/2+3+n/4, ∃ t : ℕ, 1 < t ∧ (∀ p : ℕ, p.Prime → p ∣ t → n < p ∧ p ∉ D) ∧
      t.Coprime (modulus r) ∧ (∀ k, t.Coprime (b k)) ∧ t ∣ point b n - point b i ∧
      point b n ^ n ≤ t^(n+1) := by
  let S := obstacles n (D ∪ extras)
  let s := S.card
  have hs : s ≤ n/2+3+n/4 := by
    have h₁ := obstacle_size n (D ∪ extras)
    have h₂ := Finset.card_union_le D extras
    have h₃ : extras.card = 2 := by decide
    unfold s S
    omega
  have hprime (p : ℕ) (hp : p ∈ S) : p.Prime := by
    rcases Finset.mem_union.mp hp with h|h <;> exact (Finset.mem_filter.mp h).2
  let I := Fin (s+1)
  have hi (j : I) : j.val ≤ s := Nat.le_of_lt_succ j.isLt
  have hj (j : I) : j.val < n := by have := hi j; omega
  obtain ⟨j,t,ht,ho,hc,hp,hv,he⟩ := select hr h S hprime (by simp [I,s])
    (fun j : I => j.val) Fin.val_injective hi hj (fun j => obstacle_primes hr hn D (hj j))
  let L := point b s
  have hL : 286 ≤ L := margin hr h _
  have hl : point b n ≤ L^(3+2*s)*t := by
    rw [pow_add,pow_mul]
    exact he.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by rw [pow_two]; exact Nat.mul_le_mul_right _ hL) _)))
  have hh : (L^(3+2*s))^(n+1) ≤ point b n := by
    rw [← pow_mul]
    have ha : (3+2*s)*(n+1) ≤ 2^(n-s) := by
      apply le_trans _ (slack (n-s) (by omega))
      have h₁ : 3+2*s ≤ 10*(n-s+1) := by omega
      have h₂ : n+1 ≤ 5*(n-s+1) := by omega
      exact (Nat.mul_le_mul h₁ h₂).trans (by ring_nf; exact le_rfl)
    have hg := grow_gap hr h s (n-s)
    rw [Nat.add_sub_of_le (by omega : s ≤ n)] at hg
    exact (Nat.pow_le_pow_right (by omega : 0 < L) ha).trans hg
  have hy := margin hr h n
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
    fun h => h₁ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ h,hpp⟩))⟩

/-- A growing set of distinct primes dividing differences at one
endpoint but absent from all the denominators. -/
theorem test_many_primes (hr : r < 3) {z : ℝ} (hz : Test (cycle r) z) (n : ℕ) (hn : 512 ≤ n) :
    let b := witness (cycle r) z
    ∃ S : Finset ℕ, S.card = n/4+1 ∧ ∀ p ∈ S, Nat.Prime p ∧ n < p ∧
      (∀ l, ¬p ∣ b l) ∧ ∃ i ≤ n/2+3+n/4, p ∣ point b n - point b i := by
  let b := witness (cycle r) z
  let ok (p : ℕ) := p.Prime ∧ n < p ∧ (∀ l, ¬p ∣ b l) ∧
    ∃ i ≤ n/2+3+n/4, p ∣ point b n - point b i
  suffices hh : ∀ k ≤ n/4+1, ∃ S : Finset ℕ, S.card = k ∧ ∀ p ∈ S, ok p from hh _ le_rfl
  intro k
  induction k with
  | zero => exact fun _ => ⟨∅,by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨D,hD,ho⟩ := ih (by omega)
    obtain ⟨i,hi,T,ht,hp,_,hu,hd,_⟩ := wide_factor hr (test_data (properties _ hr).1 hz).chain n hn D (by omega)
    obtain ⟨p,hp',hv⟩ := Nat.exists_prime_and_dvd (show T ≠ 1 by omega)
    obtain ⟨hl,he⟩ := hp p hp' hv
    refine ⟨insert p D,by rw [Finset.card_insert_of_notMem he,hD],?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl|hh
    · exact ⟨hp',hl,fun l => hp'.coprime_iff_not_dvd.mp ((hu l).of_dvd_left hv),i,hi,hv.trans hd⟩
    exact ho q hh

end OddGreedy.PowerTest.Returns
