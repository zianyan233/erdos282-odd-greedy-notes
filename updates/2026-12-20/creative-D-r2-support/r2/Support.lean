-- EXTENDS Shadows.lean
/-
# Ownership of prime powers along the odd recursion

We select one supplying denominator per prime of the reduced remainder.
All labels outside the selection are paid for by a single integer.
-/
namespace OMA.Support
open OMA.Shadows Erdos282 Finset

def total (F : Finset ℕ) : ℚ := ∑ d ∈ F, 1/(d:ℚ)
def mass (F : Finset ℕ) : ℕ := ∏ d ∈ F, d

theorem pos {F : Finset ℕ} (hp : ∀ d ∈ F, 0 < d) : 0 < mass F :=
  Finset.prod_pos hp

theorem mem_mass {F : Finset ℕ} {d : ℕ} (hd : d ∈ F) : d ∣ mass F :=
  Finset.dvd_prod_of_mem (fun z => z) hd

theorem at_prime (p : ℕ) (x : ℚ) {F : Finset ℕ} (hp : ∀ d ∈ F, 0 < d) :
    (x-total F).den.factorization p ≤ x.den.factorization p ∨
    ∃ d ∈ F, (x-total F).den.factorization p ≤ d.factorization p := by
  induction F using Finset.induction_on with
  | empty => simp [total]
  | @insert d F hd ih =>
    have he : x-total (insert d F) = x-total F - 1/(d:ℚ) := by
      unfold total; rw [sum_insert hd]; ring
    rw [he]
    have hf := hp d (mem_insert_self d F)
    have h := (Nat.factorization_le_iff_dvd
      (Rat.den_pos _).ne' (Nat.lcm_ne_zero (Rat.den_pos _).ne' (Rat.den_pos _).ne')).mpr
        (Rat.sub_den_dvd_lcm (x-total F) (1/(d:ℚ))) p
    rw [Nat.factorization_lcm (Rat.den_pos _).ne' (Rat.den_pos _).ne',
      Finsupp.sup_apply, one_div, Rat.inv_natCast_den_of_pos hf] at h
    rw [one_div]
    rcases le_max_iff.mp h with hl|hr
    · rcases ih (fun i hi => hp i (mem_insert_of_mem hi)) with h'|⟨a,ha,h'⟩
      · exact Or.inl (hl.trans h')
      · exact Or.inr ⟨a,mem_insert_of_mem ha,hl.trans h'⟩
    · exact Or.inr ⟨d,mem_insert_self _ _,hr⟩

theorem cover (x r : ℚ) {F : Finset ℕ} (hp : ∀ d ∈ F, 0 < d)
    (he : r = x-total F) :
    ∃ T ⊆ F, T.card ≤ r.den.primeFactors.card ∧ r.den ∣ x.den * mass T := by
  classical
  let P := r.den.primeFactors.filter fun p => x.den.factorization p < r.den.factorization p
  have source : ∀ p ∈ P, ∃ d ∈ F, r.den.factorization p ≤ d.factorization p := by
    intro p h
    have hlt := (mem_filter.mp h).2
    rw [he] at hlt ⊢
    exact (at_prime p x hp).resolve_left hlt.not_ge
  choose! d hd hq using source
  have hsub : P.image d ⊆ F := by
    intro i hi
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hi
    exact hd p hp'
  refine ⟨P.image d,hsub,card_image_le.trans (card_le_card (filter_subset _ _)),?_⟩
  have hm := pos (fun a ha => hp a (hsub ha))
  have hr := r.den_pos
  have hx := x.den_pos
  apply (Nat.factorization_prime_le_iff_dvd hr.ne' (by positivity)).mp
  intro p hpr
  rw [Nat.factorization_mul hx.ne' hm.ne', Finsupp.add_apply]
  by_cases h : x.den.factorization p < r.den.factorization p
  · have hi : p ∈ P := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hpr,(hpr.dvd_iff_one_le_factorization hr.ne').mpr (by omega),hr.ne'⟩,h⟩
    have hdiv := mem_mass (mem_image_of_mem d hi)
    have hk := (Nat.factorization_le_iff_dvd (hp _ (hd p hi)).ne' hm.ne').mpr hdiv p
    exact (hq p hi).trans (hk.trans (Nat.le_add_left _ _))
  · omega

/-- The product of all unassigned labels divides the global integer of cancellation. -/
theorem charge (x r : ℚ) {F : Finset ℕ} (hp : ∀ d ∈ F, 0 < d)
    (he : r = x-total F) :
    ∃ T ⊆ F, ∃ J : ℕ, T.card ≤ r.den.primeFactors.card ∧
      x.den * mass F = r.den * J ∧ mass (F \ T) ∣ J := by
  obtain ⟨T,hs,ht,a,ha⟩ := cover x r hp he
  refine ⟨T,hs,a * mass (F \ T),ht,?_,dvd_mul_left _ _⟩
  have hj : mass (F \ T) * mass T = mass F := Finset.prod_sdiff hs
  rw [← hj,← mul_assoc r.den,← ha]
  ring

theorem factorial_mass {F : Finset ℕ} (hp : ∀ d ∈ F, 0 < d) :
    F.card.factorial ≤ mass F := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with h|h
    · simp [h,mass]
    let a := F.max' h
    have ha : a ∈ F := F.max'_mem h
    have hm : F.card ≤ a := by
      have ht : F ⊆ Icc 1 a := fun d hd => mem_Icc.mpr ⟨hp _ hd,F.le_max' d hd⟩
      simpa using card_le_card ht
    have hx := ih (F.erase a) (erase_ssubset ha)
      (fun d hd => hp d (mem_of_mem_erase hd))
    calc
      _ = F.card * (F.erase a).card.factorial := by
        conv => lhs; rw [← card_erase_add_one ha, Nat.factorial_succ]
        rw [card_erase_add_one ha]
      _ ≤ a * mass (F.erase a) := Nat.mul_le_mul hm hx
      _ = _ := Finset.mul_prod_erase F (fun z => z) ha

/-- Ten times a lower bound for the inverse remainder. -/
def initial (j : ℕ) : ℕ :=
    match j with
    | 0 => 10
    | 1 => 15
    | 2 => 20
    | 3 => 26
    | 4 => 34
    | 5 => 45
    | 6 => 61
    | 7 => 87
    | 8 => 134
    | 9 => 233
    | _ => 504

def lower (j : ℕ) : ℕ :=
  if j < 11 then initial j else 40*(j+1)*2^(2^(j-11))

theorem schedule (j : ℕ) :
    10 ≤ lower j ∧ 20*(j+1)*lower (j+1) ≤ lower j*(lower j+20*(j+1)) := by
  by_cases hj : j < 11
  · interval_cases j <;> decide
  have ha : j+1-11 = j-11+1 := by omega
  rw [lower, if_neg hj, lower, if_neg (by omega),ha,pow_succ 2 (j-11),pow_mul]
  generalize he : 2^2^(j-11) = b
  have hb : 0 < b := he ▸ by positivity
  constructor
  · nlinarith
  · nlinarith only [Nat.zero_le ((j+1)^2*b), Nat.zero_le (j*(j+1)*b^2)]

theorem advance {x : ℚ} {j d : ℕ} (hx : 0 < x)
    (hl : (lower j:ℚ)*x ≤ 10) (hd : 0 < d)
    (hc : (d:ℚ) < 1/x + 2*j + 2) :
    (lower (j+1):ℚ)*(x-1/(d:ℚ)) ≤ 10 := by
  obtain ⟨h0,h1⟩ := schedule j
  have h2 : (0:ℚ) < lower j := by exact_mod_cast (show 0 < lower j by omega)
  have hw : (20:ℚ)*(j+1)*lower (j+1) ≤ lower j*((lower j:ℚ)+20*(j+1)) := by
    exact_mod_cast h1
  have hh : 1/x + 2*j + 2 ≤ (1/x) + 2*(j+1) := by linarith
  have hinv := one_div_lt_one_div_of_lt (show (0:ℚ) < d by positivity) (hc.trans_le hh)
  have h3 : x - 1/(1/x + 2*(j+1)) = 2*(j+1)*x^2/(1+2*(j+1)*x) := by
    field_simp
    ring
  have h4 : (lower (j+1):ℚ)*(x-1/(1/x + 2*(j+1))) ≤ 10 := by
    rw [h3, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have hz := mul_le_mul_of_nonneg_right hw (sq_nonneg x)
    have h5 := mul_le_mul_of_nonneg_right hl
      (show 0 ≤ ((lower j:ℚ)+20*(j+1))*x by positivity)
    linarith
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hinv.le _) (by positivity)) h4

theorem reset {x : ℚ} {j d : ℕ} (hj : 11 ≤ j) (hx : 0 < x)
    (hl : (lower j:ℚ)*x ≤ 10) (hd : 0 < d) (hc : (d:ℚ) < 1/x + 2*j + 2)
    (hy : 0 < x - 1/(d:ℚ)) : 1/x + 2*(j+1) ≤ 1/(x-1/(d:ℚ)) := by
  have ht : 40*(j+1) ≤ lower j := by
    rw [lower,if_neg (by omega)]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have ht' : (40:ℚ)*(j+1) ≤ lower j := by exact_mod_cast ht
  have h1 : (2*(j:ℚ)+2)*x ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_right ht' hx.le]
  have h2 := mul_lt_mul_of_pos_right hc hx
  rw [add_mul,add_mul,div_mul_cancel₀ _ hx.ne'] at h2
  have hd' : (0:ℚ) < d := by positivity
  have h3 : x-1/(d:ℚ) ≤ x/2 := by
    have hh : x/2 ≤ 1/(d:ℚ) := (le_div_iff₀ hd').mpr (by linarith)
    linarith
  apply le_trans _ (one_div_le_one_div_of_le hy h3)
  have h4 : 2*((j:ℚ)+1) ≤ 1/x := (le_div_iff₀ hx).mpr (by linarith)
  rw [div_div_eq_mul_div, mul_div_right_comm]
  linarith

def budget (j n : ℕ) : ℕ := 2^(n+4*(12-j))

theorem factor {x : ℚ} {j n d : ℕ} (hx : 0 < x) (hd : 0 < d)
    (hc : (d:ℚ) < 1/x + 2*j + 2)
    (hf : 12 ≤ j → (d:ℚ) < 1/x+2) :
    (budget (j+1) n:ℚ)*(x-1/(d:ℚ))*d ≤ (budget j (n+1):ℚ)*x := by
  rw [mul_assoc,sub_mul,div_mul_cancel₀ _ (by positivity)]
  by_cases hj : 12 ≤ j
  · have he : budget j (n+1) = budget (j+1) n * 2 := by
      unfold budget; rw [show 12-j=0 by omega,show 12-(j+1)=0 by omega]; simp [pow_succ]
    have h := mul_lt_mul_of_pos_right (hf hj) hx
    rw [add_mul,div_mul_cancel₀ _ hx.ne'] at h
    rw [he,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have he : budget j (n+1) = budget (j+1) n * 2^5 := by
      unfold budget; rw [← pow_add]; congr 1; omega
    have h := mul_lt_mul_of_pos_right hc hx
    rw [add_mul,add_mul,div_mul_cancel₀ _ hx.ne'] at h
    rw [he,Nat.cast_mul,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    norm_num
    have hj' : (j:ℚ) ≤ 11 := by exact_mod_cast (show j ≤ 11 by omega)
    nlinarith

theorem tall {j t K d : ℕ} {x : ℚ} (hj : t+11 ≤ j)
    (hk : K ≤ 2^(2^t)) (hx : 0 < x) (hl : (lower j:ℚ)*x ≤ 10)
    (hd : 1/x ≤ (d:ℚ)) : K < d := by
  have h1 : 10*K < lower j := by
    rw [lower,if_neg (by omega)]
    have h2 : 2^(2^t) ≤ (2:ℕ)^(2^(j-11)) := by gcongr <;> omega
    have h3 : 0 < (2:ℕ)^(2^(j-11)) := by positivity
    nlinarith [Nat.mul_le_mul_right (2^(2^(j-11))) (show 1 ≤ j+1 by omega)]
  have h2 : (10:ℚ)*K < lower j := by exact_mod_cast h1
  have h3 : (K:ℚ) < 1/x := by
    rw [lt_div_iff₀ hx]
    linarith [mul_lt_mul_of_pos_right h2 hx]
  exact_mod_cast h3.trans_le hd

theorem history {j n t K : ℕ} {A : Set ℕ} {x : ℚ}
    (ha : Available A x j) (hs : Supply A 1) (hfresh : 12 ≤ j → Available A x 0)
    (hu : ((j:ℚ)+2)*x ≤ 2) (hl : (lower j:ℚ)*x ≤ 10)
    (hr : 0 < R A x n) (hk : K ≤ 2^2^t) :
    ∃ F : Finset ℕ, F.card = n ∧ (∀ d ∈ F, d ∈ A ∧ 0 < d) ∧
      R A x n = x-total F ∧ R A x n * (mass F:ℚ) ≤ (budget j n:ℚ)*x ∧
      (F.filter (· ≤ K)).card ≤ t+11-j := by
  induction n generalizing A x j with
  | zero =>
    have hx := R.pos hr
    have h1 : 1 ≤ budget j 0 := Nat.succ_le_of_lt (by unfold budget; positivity)
    refine ⟨∅,by simp,by simp,by simp [total,R],?_,by simp⟩
    simp only [R,mass,prod_empty,Nat.cast_one,mul_one]
    exact le_mul_of_one_le_left hx.le (by exact_mod_cast h1)
  | succ n ih =>
    have hx := R.pos hr
    have hu' : x ≤ 1 := by nlinarith
    let d := digit A x
    have he : digit A x = d := rfl
    obtain ⟨hd,hc⟩ := ha.bound hx hu'
    rw [he] at hc hd
    obtain ⟨hmem,hmin⟩ := hs.chosen (by decide) x
    rw [he] at hmem hmin
    rw [onward hx he] at hr ⊢
    have hy := R.pos hr
    have hlt : x-1/(d:ℚ) < x := sub_lt_self _ (by positivity)
    have hinv := one_div_lt_one_div_of_lt hy hlt
    have ha' : Available (A \ {d}) (x-1/(d:ℚ)) (j+1) := by
      intro k ho hb
      push_cast at hb
      refine ⟨ha k ho (by linarith),?_⟩
      change k ≠ d
      intro ee
      rw [ee] at hb
      linarith
    have hn : (((j+1:ℕ):ℚ)+2)*(x-1/(d:ℚ)) ≤ 2 := by
      push_cast
      linarith [one_step hx hu hd hc]
    have hfresh' : 12 ≤ j+1 → Available (A \ {d}) (x-1/(d:ℚ)) 0 := by
      intro hj k ho h
      have hrst := reset (by omega : 11 ≤ j) hx hl hd hc hy
      push_cast at h
      refine ⟨ha k ho (by linarith),?_⟩
      change k ≠ d
      intro heq
      rw [heq] at h
      linarith
    obtain ⟨F,hf,hpos,hr',hp,hlow⟩ :=
      ih ha' (hs.erase (by decide) d) hfresh' hn (advance hx hl hd hc) hr
    have hnot : d ∉ F := fun h => (hpos d h).1.2 rfl
    refine ⟨insert d F,by rw [card_insert_of_notMem hnot,hf],?_,?_,?_,?_⟩
    · intro a h
      rcases mem_insert.mp h with h|h
      · subst a; exact ⟨hmem,hd⟩
      · exact ⟨(hpos a h).1.1,(hpos a h).2⟩
    · unfold total at *
      rw [hr',sum_insert hnot]
      ring
    · have hfac := factor (n:=n) hx hd hc (fun hj => by
        simpa only [he,Nat.cast_zero,mul_zero,add_zero] using ((hfresh hj).bound hx hu').2)
      unfold mass at *
      rw [prod_insert hnot,Nat.cast_mul]
      calc
        _ = (R (A \ {d}) (x-1/(d:ℚ)) n * (↑(∏ i ∈ F,i):ℚ)) * d := by ring
        _ ≤ (budget (j+1) n:ℚ)*(x-1/(d:ℚ))*d := mul_le_mul_of_nonneg_right hp (by positivity)
        _ ≤ _ := hfac
    · rw [filter_insert]
      split
      · next h =>
          have hj : j < t+11 := by
            by_contra! hbad
            exact (tall hbad hk hx hl hmin).not_ge h
          rw [card_insert_of_notMem (fun hm => hnot (mem_filter.mp hm).1)]
          omega
      · omega

theorem pay {r x : ℚ} {m J W : ℕ} (hr : 0 < r) (hx : 0 < x)
    (he : x.den*m = r.den*J) (hw : r*m ≤ W*x) :
    J ≤ W*x.num.toNat := by
  have hb := x.den_pos
  have hd := r.den_pos
  have hx' : (x.num.toNat:ℚ) = x*x.den := by
    exact ((eq_div_iff (by positivity : (x.den:ℚ) ≠ 0)).mp (numerator hx)).symm
  have hr' : (1:ℚ) ≤ r*r.den := by
    have hu : 1 ≤ r.num.toNat := by have := Rat.num_pos.mpr hr; omega
    rw [(eq_div_iff (by positivity : (r.den:ℚ) ≠ 0)).mp (numerator hr)]
    exact_mod_cast hu
  have hn : (x.den:ℚ)*m = r.den*(J:ℚ) := by exact_mod_cast he
  have hk : (J:ℚ) ≤ W*(x.num.toNat:ℚ) := by
    calc
      _ ≤ r*r.den*J := le_mul_of_one_le_left (by positivity) hr'
      _ = r*m*x.den := by rw [mul_assoc,← hn]; ring
      _ ≤ W*x*x.den := mul_le_mul_of_nonneg_right hw (by positivity)
      _ = _ := by rw [hx']; ring
  exact_mod_cast hk

/-- Any positive odd greedy trajectory must acquire nearly one distinct
denominator prime per subtraction. This includes the initial forced steps. -/
theorem rank {x : ℚ} {n t : ℕ} (hx : x ∈ Set.Ioo 0 1)
    (hr : 0 < R {d | Odd d} x n) (hk : 2^(n+48)*x.num.toNat ≤ 2^2^t) :
    let w := (R {d | Odd d} x n).den.primeFactors.card
    n ≤ w + t + 11 ∧ (n-w).factorial ≤ 2^(n+48)*x.num.toNat := by
  let A := {d : ℕ | Odd d}
  have ha : Available A x 0 := fun _ ho _ => ho
  have hs : Supply A 1 := ⟨0, fun _ _ ho => by simpa [A] using (ho.pow (n:=2))⟩
  obtain ⟨F,hF,hpos,he,hp,hl⟩ := history ha hs (fun _ => ha)
    (by norm_num; linarith [hx.2]) (by rw [show lower 0 = 10 by decide]; norm_num; linarith [hx.2])
    hr hk
  have hpf : ∀ d ∈ F, 0 < d := fun d h => (hpos d h).2
  obtain ⟨T,hT,J,ht,hj,hd⟩ := charge x _ hpf he
  have hle := pay hr hx.1 hj hp
  have hj' : 0 < J := by
    have hz := Nat.mul_pos x.den_pos (pos hpf)
    rw [hj] at hz
    exact Nat.pos_of_ne_zero (by rintro rfl; simp at hz)
  have hm : mass (F \ T) ≤ 2^(n+48)*x.num.toNat :=
    (Nat.le_of_dvd hj' hd).trans hle
  have hsub : F \ T ⊆ F.filter (· ≤ 2^(n+48)*x.num.toNat) := by
    intro a ha'
    have h1 := pos (F:=F \ T) (fun d h => hpf d (mem_sdiff.mp h).1)
    exact mem_filter.mpr ⟨(mem_sdiff.mp ha').1,(Nat.le_of_dvd h1 (mem_mass ha')).trans hm⟩
  have hlen := (card_le_card hsub).trans hl
  have hcard := card_sdiff_add_card_eq_card hT
  unfold A at ht
  dsimp
  constructor
  · omega
  · have hb := factorial_mass (F:=F \ T) (fun d h => hpf d (mem_sdiff.mp h).1)
    exact (Nat.factorial_le (by omega)).trans (hb.trans hm)

/-- After a nonpositive cut every later upstream remainder is zero. -/
theorem freeze {A : Set ℕ} {x : ℚ} {n : ℕ} (h : R A x n ≤ 0) :
    ∀ i ≥ n, greedyUnitFractionRem A x i = 0 := by
  induction n generalizing A x with
  | zero =>
    rw [R] at h
    intro i _
    rw [greedyUnitFractionRem,if_pos h]
  | succ n ih =>
    intro i hi
    by_cases hx : 0 < x
    · rw [onward hx rfl] at h
      cases i with
      | zero => omega
      | succ i =>
        change R A x (i+1+1) = 0
        rw [onward hx rfl,R]
        exact ih h i (by omega)
    · rw [greedyUnitFractionRem,if_pos (not_lt.mp hx)]

def Sparse (x : ℚ) : Prop :=
  ∃ n t : ℕ, 2^(n+48)*x.num.toNat ≤ 2^2^t ∧
    (R {d | Odd d} x n).den.primeFactors.card + t + 11 < n

theorem twice_le (t : ℕ) : 2*t ≤ 2^t := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [pow_succ]
    by_cases h : t = 0
    · subst t; decide
    · omega

open Filter
theorem sparse_iff {x : ℚ} (hx : x ∈ Set.Ioo 0 1) :
    Sparse x ↔ greedyUnitFractionRem {d | Odd d} x =ᶠ[atTop] 0 := by
  constructor
  · rintro ⟨n,t,hb,hw⟩
    have hr : R {d | Odd d} x n ≤ 0 := by
      by_contra! h
      exact hw.not_ge (rank hx h hb).1
    exact eventually_atTop.2 ⟨n,freeze hr⟩
  · intro he
    obtain ⟨k,hk⟩ := eventually_atTop.1 he
    let t := k+60+x.num.toNat
    refine ⟨t+12,t,?_,?_⟩
    · calc
        _ ≤ 2^(t+12+48)*2^x.num.toNat :=
          Nat.mul_le_mul_left _ (Nat.lt_two_pow_self).le
        _ ≤ _ := by
          rw [← pow_add]
          exact Nat.pow_le_pow_right (by decide) (le_trans (by unfold t; omega) (twice_le t))
    · have h0 : R {d | Odd d} x (t+12) = 0 :=
        hk (t+11) (by unfold t; omega)
      rw [h0]
      simp

theorem reduction : (type_of% @Erdos282.erdos_282) ↔
    ∀ x : ℚ, x ∈ Set.Ioo 0 1 → Odd x.den → Sparse x :=
  ⟨fun h _x hx hd => (sparse_iff hx).mpr (h hx hd),fun h _ hx hd => (sparse_iff hx).mp (h _ hx hd)⟩

end OMA.Support
#print axioms OMA.Support.rank
#print axioms OMA.Support.reduction
