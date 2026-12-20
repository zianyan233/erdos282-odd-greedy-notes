import Pressure
import PincerLoss
import Rounded

/-!
# Distinct split choices at the forced drops

A matched loss pays a square but less than a fourth power. Its prime
therefore occurs exactly once in both the current denominator and the
label. The label has another prime. This holds for the actual upstream
choices at distinct times, without any assumed label distribution.
-/

open Finset Filter Erdos282 OddAudit OddSynthesis
open OddGreedy.Source.Pincer
namespace OddGreedy.Pressure

variable {a b d g : ℕ → ℕ} {j p : ℕ}

/-- The measured choice has more than one prime divisor, and the
indicated small prime occurs exactly once. -/
def SimplePart (a d : ℕ → ℕ) (j p : ℕ) : Prop :=
  2 ≤ (d j).primeFactors.card ∧ (d j).factorization p = 1 ∧ p^2 < a j

theorem simple_of_wipe (h : Trace a b d g) (hp : p.Prime)
    (wipe : Wipe b g j p) (small : g j < p^4) (tall : a j ≤ d j) :
    SimplePart a d j p ∧ (b j).factorization p = 1 ∧ (g j).factorization p = 2 := by
  obtain ⟨hsq,hin,hout⟩ := wipe
  have pr := prefixTrace h (j+1)
  have he := erased pr (Nat.lt_succ_self j) (h.two _) tall hp hin hout
  obtain ⟨pm,hc,lt⟩ := mem_filter.mp he
  obtain ⟨_,hd,hd'⟩ := Nat.mem_primeFactors.mp pm
  have hb := (pr.bpos j (by omega)).ne'
  have hg := (h.gpos j).ne'
  have hn := (pr.bpos (j+1) le_rfl).ne'
  have tv := (hp.dvd_iff_one_le_factorization hb).mp hin
  have th := (hp.dvd_iff_one_le_factorization hd').mp hd
  have tz := mt (hp.dvd_iff_one_le_factorization hn).mpr hout
  have tl : ¬ 4 ≤ (g j).factorization p := fun e => small.not_ge
    (Nat.le_of_dvd (h.gpos j) ((hp.pow_dvd_iff_le_factorization hg).mpr e))
  have eq := congrArg (fun y : ℕ => y.factorization p) (h.step j).eq'
  simp only [Nat.factorization_mul hb hd', Nat.factorization_mul hg hn,
    Finsupp.add_apply] at eq
  have h₂ : ¬ 2 ≤ (d j).factorization p := by
    intro hd₂
    have hdvd := (hp.pow_dvd_iff_le_factorization hd').mpr hd₂
    have hbvd : p^2 ∣ b j := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hsq (a (j+1)))).mpr
      (by rw [← (h.step j).eq]; exact dvd_mul_of_dvd_right hdvd _)
    have := (hp.pow_dvd_iff_le_factorization hb).mp hbvd
    omega
  have h₁ : ¬ 2 ≤ (b j).factorization p := by
    intro hb₂
    have := Budget.loss_price pr (Nat.lt_succ_self j) hp hb₂ (by omega)
    omega
  have ed : (d j).factorization p = 1 := by omega
  rw [ed] at lt
  exact ⟨⟨hc,ed,lt⟩,by omega,by omega⟩

variable {x : ℚ} {n T m l k r v C M L : ℕ}

/-- The same old prime appears at the cut and on its own distinct
large drop. All terms here are obtained from the given rational. -/
def SplitAt (x : ℚ) (n T L C v r p j : ℕ) : Prop :=
  p ∈ (B x 8 n).primeFactors ∧ L ≤ p ∧
  j ∈ drops (A x 8) n T L C v r ∧
  SimplePart (A x 8) (labels x) j p ∧
  (B x 8 j).factorization p = 1 ∧ ¬p ∣ B x 8 (j+1)

theorem upstream_matching (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den)
    (bad : ¬ (greedyUnitFractionRem {j | Odd j} x =ᶠ[atTop] 0))
    (rise : ∀ j, n ≤ j → j < T → A x 8 (j+1) ≤ A x 8 j + 3)
    (late : A x 8 0 + 5 ≤ n)
    (time : n ≤ T) (high : A x 8 n + 3*B x 8 n ≤ A x 8 T)
    (hL : 3 < L) (ha : A x 8 n ≤ L^2) (base : (B x 8 0 + 1)*M ≤ L)
    (hr : r ≤ v) (hv : 0 < v) (hC : 0 < C) (hM : 0 < M)
    (scale : C * 2^(v+r) * 4^v ≤ M^(2*r))
    (rate : 2^l * v^m ≤ (v+2*r)^m) (hn : n ≤ l*k) :
    ∃ (U : Finset ℕ) (f : ℕ → ℕ),
      (B x 8 n).primeFactors.card ≤ L + m*k + U.card ∧
      Set.InjOn f U ∧ ∀ p ∈ U, SplitAt x n T L C v r p (f p) := by
  obtain ⟨g,h,_⟩ := upstream_rounded hx ho (by decide : 6 ≤ 8) bad
  obtain ⟨_,hd,_,_⟩ := actual hx ho bad
  obtain ⟨U,f,hc,inj,hf⟩ := matching h rise time high hL ha base hr hv hC hM scale rate hn
  refine ⟨U,f,?_,inj,?_⟩
  · have hs : (B x 8 n).primeFactors ⊆ range L ∪ (B x 8 n).primeFactors.filter (L ≤ ·) := by
      intro p hp
      rcases lt_or_ge p L with hh|hh
      · exact mem_union.mpr (.inl (mem_range.mpr hh))
      · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hp,hh⟩))
    have := (card_le_card hs).trans (card_union_le _ _)
    rw [card_range] at this
    omega
  · intro p hp
    obtain ⟨hp',hl,hm,hw,hg⟩ := hf p hp
    obtain ⟨hj,hj'⟩ := mem_Ico.mp (mem_filter.mp hm).1
    have ht := tall_label (prefixTrace h T) hd hj' (late.trans hj)
    obtain ⟨hs,hb,_⟩ := simple_of_wipe h (Nat.prime_of_mem_primeFactors hp') hw hg ht
    exact ⟨hp',hl,hm,hs,hb,hw.2.2⟩

/-- The number of distinct primes and distinct later steps is linear
in the index of the initial cut. There is no upper bound here on T. -/
theorem many_splits (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den)
    (bad : ¬ (greedyUnitFractionRem {j | Odd j} x =ᶠ[atTop] 0))
    (rise : ∀ j, n ≤ j → j < T → A x 8 (j+1) ≤ A x 8 j + 3)
    (time : n ≤ T) (high : A x 8 n + 3*B x 8 n ≤ A x 8 T)
    (hC : 0 < C) (large : 4000 ≤ n/1000) (ha : A x 8 0 ≤ n/1000)
    (base : (B x 8 0 + 1)*(4*C) ≤ n/1000) (cut : A x 8 n ≤ (n/1000)^2) :
    ∃ (U : Finset ℕ) (f : ℕ → ℕ),
      367*n ≤ 1000*U.card ∧ Set.InjOn f U ∧
      ∀ p ∈ U, SplitAt x n T (n/1000) C 1 1 p (f p) := by
  have late : A x 8 0 + 5 ≤ n := by omega
  have hs : n + A x 8 0 ≤ 2^(n/1000) := by
    apply le_trans _ (Source.square_le_pow (by omega : 4 ≤ n/1000))
    have := Nat.mul_le_mul_left (n/1000) large
    rw [sq]
    omega
  have hl : n ≤ (B x 8 n).primeFactors.card + (n/1000+1) :=
    (upstream_loss hx ho bad late hs rise time high).1
  have scale : C*2^(1+1)*4^1 ≤ (4*C)^(2*1) := by
    rw [mul_pow,mul_assoc,mul_comm C]
    exact Nat.mul_le_mul (by decide) (Nat.le_self_pow (by decide) C)
  obtain ⟨U,f,hc,inj,hm⟩ := upstream_matching (m := 53) (l := 84) (k := n/84+1)
    (r := 1) (v := 1) hx ho bad rise late time high (by omega) cut base (by decide)
    (by decide) hC (by positivity) scale (by decide) (by omega)
  exact ⟨U,f,by omega,inj,hm⟩

/-- A lower floor is needed only on split choices with a sufficiently
large prime occurring once and furnishing a small component. -/
theorem bounded_of_split_floor (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den)
    (N : ℕ) (rise : ∀ j ≥ N, A x 8 (j+1) ≤ A x 8 j + 3)
    (hC : 0 < C)
    (floor : ∀ j ≥ N, ∀ p ≥ N, p.Prime → SimplePart (A x 8) (labels x) j p →
      A x 8 j ≤ C*A x 8 (j+1)^2) :
    ∃ H, ∀ i, A x 8 i ≤ H := by
  have h : ¬ (∀ N H, ∃ j ≥ N, H ≤ A x 8 j) := by
    intro grow
    have bad : ¬ (greedyUnitFractionRem {j | Odd j} x =ᶠ[atTop] 0) := by
      intro hz
      obtain ⟨k,hk⟩ := eventually_atTop.mp hz
      obtain ⟨j,hj,hp⟩ := grow k 1
      have he : greedyUnitFractionRem {i | Odd i} x (8+j) = 0 := hk (8+j) (by omega)
      simp [A,Forced.U,Forced.num,he] at hp
    let n := 1000*(N+4000+A x 8 0+A x 8 N+(B x 8 0 + 1)*(4*C))
    have large : 4000 ≤ n/1000 := by unfold n; omega
    have ha : A x 8 0 ≤ n/1000 := by unfold n; omega
    have hb : (B x 8 0+1)*(4*C) ≤ n/1000 := by unfold n; omega
    have hn : N ≤ n/1000 := by unfold n; omega
    have cum (j : ℕ) : A x 8 (N+j) ≤ A x 8 N + 3*j := by
      induction j with
      | zero => simp
      | succ j ih =>
        have hh := rise (N+j) (by omega)
        rw [← Nat.add_assoc]
        omega
    have cut : A x 8 n ≤ (n/1000)^2 := by
      have hN : A x 8 N ≤ n/1000 := by unfold n; omega
      have hh := cum (n-N)
      rw [Nat.add_sub_of_le (show N ≤ n by omega)] at hh
      have := Nat.mul_le_mul_left (n/1000) large
      rw [sq]
      omega
    obtain ⟨T,ht,hh⟩ := grow n (A x 8 n + 3*B x 8 n)
    obtain ⟨U,f,hc,_,hm⟩ := many_splits hx ho bad (fun j hj _ => rise j (by omega))
      ht hh hC large ha hb cut
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < U.card by omega)
    obtain ⟨hp',hl,hm,hs,_⟩ := hm p hp
    have hj := (mem_Ico.mp (mem_filter.mp hm).1).1
    have hf := floor (f p) (by omega) p (by omega) (Nat.prime_of_mem_primeFactors hp') hs
    have ht := (mem_filter.mp hm).2.2
    rw [pow_one] at ht
    exact ht.not_ge hf
  push Not at h
  obtain ⟨k,K,hk⟩ := h
  refine ⟨K + ∑ j ∈ range k, A x 8 j,fun i => ?_⟩
  rcases lt_or_ge i k with hi|hi
  · exact le_trans (single_le_sum (f := A x 8) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi))
      (Nat.le_add_left _ _)
  · exact (hk i hi).le.trans (Nat.le_add_right _ _)

/-- Prime powers may alternate arbitrarily with powerful numbers.
A fixed set of small primes may even occur to the first power. -/
theorem bounded_of_powers_or_powerful (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den)
    (N : ℕ) (rise : ∀ j ≥ N, A x 8 (j+1) ≤ A x 8 j + 3)
    (control : ∀ j ≥ N, IsPrimePow (labels x j) ∨
      ∀ p ≥ N, p.Prime → (labels x j).factorization p ≠ 1) :
    ∃ H, ∀ i, A x 8 i ≤ H := by
  apply bounded_of_split_floor hx ho N rise (by decide : 0 < 1)
  intro j hj p hp pp hs
  rcases control j hj with h|h
  · have := isPrimePow_iff_card_primeFactors_eq_one.mp h
    have := hs.1
    omega
  · exact (h p hp pp hs.2.1).elim

#print axioms simple_of_wipe
#print axioms upstream_matching
#print axioms many_splits
#print axioms bounded_of_split_floor
#print axioms bounded_of_powers_or_powerful
end OddGreedy.Pressure
