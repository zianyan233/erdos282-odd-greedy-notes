import Alternative

/-!
# Counting the distinct primes present under a prefix height bound

The cutoff for a large prime power in a choice is the maximum height,
independently of the number of cancellations in the prefix.
-/

namespace OddGreedy.PowerTest.Signal
open OddAudit OddSynthesis Burn Pressure Finset
set_option maxHeartbeats 2400000
variable {a b d g : ℕ → ℕ} {p q k n i j l m C N t : ℕ}

lemma carry_power (h : Trace a b d g) (hp : p.Prime)
    (init : p^k ∣ b i ∨ p^k ∣ d i) (cost : g i < p^(k+1)) : p^k ∣ b (i+1) := by
  have tr := prefixTrace h (i+1)
  rw [hp.pow_dvd_iff_le_factorization (tr.bpos _ le_rfl).ne']
  apply tr.preserve (Nat.lt_succ_self _) hp
  · rwa [← hp.pow_dvd_iff_le_factorization (tr.bpos _ (Nat.le_succ i)).ne',
      ← hp.pow_dvd_iff_le_factorization (tr.dpos _ (Nat.lt_succ_self i)).ne']
  by_contra! high
  exact cost.not_ge (Nat.le_of_dvd (h.gpos i)
    ((hp.pow_dvd_iff_le_factorization (h.gpos i).ne').mpr high))

lemma large_part {D : ℕ} (pos : 0 < p) (big : (p^2)^(p^2) < D) :
    ∃ q ∈ D.primeFactors, p^2 < q^D.factorization q := by
  by_contra! all
  have hd : D ≠ 0 := by omega
  have sub : D.primeFactors ⊆ Icc 1 (p^2) := by
    intro q hq
    have h := Nat.mem_primeFactors.mp hq
    have hv := (h.1.dvd_iff_one_le_factorization hd).mp h.2.1
    exact mem_Icc.mpr ⟨h.1.pos,by simpa using
      (Nat.pow_le_pow_right h.1.pos hv).trans (all q hq)⟩
  have size := card_le_card sub
  rw [Nat.card_Icc] at size
  have hf : ∏ q ∈ D.primeFactors, q^D.factorization q = D := by
    simpa only [Finsupp.prod,Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hd
  have le : (∏ q ∈ D.primeFactors, q^D.factorization q) ≤ ∏ _q ∈ D.primeFactors, p^2 :=
    prod_le_prod' all
  rw [hf,prod_const] at le
  have pp : 0 < p^2 := by positivity
  exact big.not_ge (le.trans (Nat.pow_le_pow_right pp (by omega)))

lemma tall_part (h : Trace a b d g) (hd : 5 ≤ d 0) (pos : 0 < p) (pp : p ≤ 2^t) (hi : 4*t+1 ≤ i) :
    ∃ q ∈ (d i).primeFactors, p^2 < q^(d i).factorization q := by
  apply large_part pos
  have ht := (prefixTrace h (i+1)).label_growth (i := i-1) hd (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at ht
  have sqp : p^2 ≤ 2^(t+t) := by rw [sq,pow_add]; exact Nat.mul_le_mul pp pp
  have hv : (p^2)^(p^2) ≤ 2^(2^(i-1)) := by
    calc
      _ ≤ (2^(t+t))^(p^2) := Nat.pow_le_pow_left sqp _
      _ = 2^((t+t)*p^2) := (pow_mul _ _ _).symm
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by decide)
        have hs := Nat.mul_le_mul (Nat.lt_two_pow_self (n := t+t)).le sqp
        rw [← pow_add] at hs
        exact hs.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have : 0 < (2:ℕ)^(2^(i-1)) := by positivity
  omega

lemma small_fee (h : Trace a b d g) (cap : ∀ i < n, a i ≤ p^2) (hi : i < n) :
    g i < p^2 := by
  have := (h.step i).gap
  have := Nat.mul_le_mul_left (g i) (h.two (i+1))
  have := cap i hi
  omega

lemma keep_power (h : Trace a b d g) (cap : ∀ i < n, a i ≤ p^2)
    (hq : q.Prime) (dv : q^k ∣ d i) (large : p^2 < q^k)
    (lt : i < j) (le : j ≤ n) : q^k ∣ b j := by
  induction j with
  | zero => omega
  | succ j ih =>
    apply carry_power h hq
    · rcases eq_or_lt_of_le (show i ≤ j by omega) with rfl|ht
      · exact Or.inr dv
      · exact Or.inl (ih ht (by omega))
    exact ((small_fee h cap le).trans large).trans_le
      (Nat.pow_le_pow_right hq.pos (Nat.le_succ _))

lemma no_repeat (h : Trace a b d g) (cap : ∀ i < n, a i ≤ p^2) (hq : q.Prime)
    (hi : p^2 < q^(d i).factorization q) (hj : p^2 < q^(d j).factorization q)
    (lt : i < j) (le : j < n) : False := by
  let k := min ((d i).factorization q) ((d j).factorization q)
  have big : p^2 < q^k := by
    unfold k
    rcases min_choice ((d i).factorization q) ((d j).factorization q) with e|e <;> rw [e] <;> assumption
  have divides (u : ℕ) (hu : k ≤ (d u).factorization q) : q^k ∣ d u :=
    (pow_dvd_pow q hu).trans (Nat.ordProj_dvd _ _)
  have db := keep_power h cap hq (divides i (min_le_left _ _)) big lt le.le
  have dd := divides j (min_le_right _ _)
  have da : q^k ∣ g j * a (j+1) :=
    (Nat.dvd_add_iff_right db).mpr (by rw [← (h.step j).eq]; exact dvd_mul_of_dvd_right dd _)
  have de : q^k ∣ g j * b (j+1) := by
    rw [← (h.step j).eq']
    exact dvd_mul_of_dvd_left db _
  have both := Nat.dvd_gcd da de
  rw [Nat.gcd_mul_left,(h.step j).ce.gcd_eq_one,mul_one] at both
  exact (small_fee h cap le).not_ge (big.le.trans (Nat.le_of_dvd (h.gpos j) both))

/-- Even if the prefix lasts much longer than p squared, at most
4t+1 labels when p is at most 2^t need be discarded to obtain a distinct prime per label. -/
theorem stock_lower (h : Trace a b d g) (hd : 5 ≤ d 0) (pos : 0 < p) (pp : p ≤ 2^t)
    (cap : ∀ i < n, a i ≤ p^2) :
    n ≤ (b n).primeFactors.card + (4*t+1) := by
  choose! f mem big using fun i (hi : 4*t+1 ≤ i) => tall_part h hd pos pp hi
  have inj : Set.InjOn f ↑(Ico (4*t+1) n) := by
    intro i hi j hj eq
    obtain ⟨li,ui⟩ := mem_Ico.mp hi
    obtain ⟨lj,uj⟩ := mem_Ico.mp hj
    rcases lt_trichotomy i j with lt|he|lt
    · exact False.elim (no_repeat h cap (Nat.prime_of_mem_primeFactors (mem i li))
        (big i li) (eq.symm ▸ big j lj : p^2 < f i^(d j).factorization (f i)) lt uj)
    · exact he
    · exact False.elim (no_repeat h cap (Nat.prime_of_mem_primeFactors (mem j lj))
        (big j lj) (eq ▸ big i li : p^2 < f j^(d i).factorization (f j)) lt ui)
  have sub : (Ico (4*t+1) n).image f ⊆ (b n).primeFactors := by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    obtain ⟨li,ui⟩ := mem_Ico.mp hi
    obtain ⟨pr,dv,ne⟩ := Nat.mem_primeFactors.mp (mem i li)
    have hdv := keep_power h cap pr (Nat.ordProj_dvd (d i) _) (big i li) ui le_rfl
    have hp := (pr.dvd_iff_one_le_factorization ne).mp dv
    exact Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self _ (by omega : (d i).factorization (f i) ≠ 0)).trans
      hdv,((h.apos n).trans (h.proper n)).ne'⟩
  have num := card_le_card sub
  rw [card_image_of_injOn inj,Nat.card_Ico] at num
  omega

end OddGreedy.PowerTest.Signal
