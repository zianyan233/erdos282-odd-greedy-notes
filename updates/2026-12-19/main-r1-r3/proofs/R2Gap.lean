import R2Budget
import growth_core

/-!
# The two-prime gap and a product theorem without a gap hypothesis

A forbidden multiple with residues 1 mod 3 and 2 mod 5 forces divisibility
of the denominator by three before a large prime can lose an exponent.
This supplies the low-height case of the earlier paper estimate (G8)
needed for the simultaneous product argument.
-/

open OddGreedy.Source OddGreedy.Crossing OddGreedy.Growth
namespace OddGreedy.Budget

set_option maxHeartbeats 1500000

variable {S : Finset ℕ} {a b d g e : ℕ → ℕ} {p q i j k m n H L A B C D E : ℕ}

theorem level (hp : p.Prime) (hl : 64 ≤ p) (hh : p^2 ≤ H) :
    ∃ x, H + 12 < 2*x ∧ x ≤ H ∧ p ∣ x ∧ x%3=1 ∧ x%5=2 := by
  have h15 : Nat.Coprime 15 p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < 15) hd
    omega
  let r := Nat.chineseRemainder h15 7 0
  have hr : r.val < 15*p := Nat.chineseRemainder_lt_mul h15 _ _ (by decide) hp.ne_zero
  let T := H/2+7+15*p
  let x := r.val+((T-r.val)/(15*p))*(15*p)
  have h15p : 0 < 15*p := by omega
  have hdiv := Nat.mod_add_div (T-r.val) (15*p)
  have hmod := Nat.mod_lt (T-r.val) h15p
  have hx : x ≡ r.val [MOD 15*p] := by
    unfold x Nat.ModEq
    simp
  have hx15 := (hx.of_dvd (dvd_mul_right 15 p)).trans r.property.1
  have hpx := (hx.of_dvd (dvd_mul_left p 15)).trans r.property.2
  have hu := Nat.mul_le_mul_right p hl
  rw [sq] at hh
  refine ⟨x,?_,?_,Nat.modEq_zero_iff_dvd.mp hpx,
    hx15.of_dvd (by decide : 3 ∣ 15),hx15.of_dvd (by decide : 5 ∣ 15)⟩
  all_goals
    unfold x
    rw [mul_comm ((T-r.val)/(15*p))]
    unfold T at *
    omega

/-- A rise through a multiple of five cannot be preceded by a change
of either sign of size one. -/
theorem five (he : A*D^2+C=B*(D+E)) (hb : B%5=0) (hc : B+3=C)
    (ha : B ≤ A+3) (ha' : A < B+2) (hpar : (A+B)%2=1) : A+3=B := by
  have hm := congrArg (fun x => x%5) he
  change (A*D^2+C)%5=(B*(D+E))%5 at hm
  rw [Nat.add_mod,Nat.mul_mod,Nat.pow_mod,Nat.mul_mod B,hb] at hm
  by_contra hn
  have hh : A%5=1 ∨ A%5=4 := by
    rcases (show A=B+1 ∨ B=A+1 by omega) with h|h <;> omega
  have h3 : C%5=3 := by omega
  have hd : D%5=0 ∨ D%5=1 ∨ D%5=2 ∨ D%5=3 ∨ D%5=4 := by omega
  rcases hh with hh|hh <;> rcases hd with hd|hd|hd|hd|hd <;>
    rw [hh,hd,h3] at hm <;> norm_num at hm

theorem Orbit.one (h : Orbit a b d g) (hi : 2*a i ≤ 3*a (i+1)) : g i=1 := by
  have hs := h.tr (i+1)
  have hh := Nat.odd_iff.mp (hs.oddG i (by omega))
  have hh' := hs.gap i (by omega)
  by_contra hn
  have := Nat.mul_le_mul_right (a (i+1)) (show 3 ≤ g i by omega)
  omega

theorem Orbit.double_rise (h : Orbit a b d g) (hp : p.Prime)
    (hpl : p ∣ L) (h3 : L%3=1) (h5 : L%5=2)
    (ha : a i < L) (hb : a (i+1) < L) (hc : L ≤ a (i+2)) (hp' : p ∣ b (i+2)) :
    3 ∣ b (i+2) := by
  have hs := h.tr (i+2)
  have h₁ := hs.up i (by omega)
  have h₂ := hs.up (i+1) (by omega)
  have hpar := hs.parity i (by omega)
  have hpar' := hs.parity (i+1) (by omega)
  change (a (i+1)+a (i+2))%2=1 at hpar'
  change a (i+2) ≤ a (i+1)+3 at h₂
  have hn := avoid hp (hs.red (i+2) le_rfl) hp' hpl
  have hj : a (i+2) ≠ L+2 := by
    intro he
    have hd := Nat.dvd_gcd (by omega : 3 ∣ a (i+1)) (by omega : 3 ∣ a (i+2))
    rw [(hs.consecutive (Nat.lt_succ_self (i+1))).gcd_eq_one] at hd
    omega
  have hv : a (i+1)+3=a (i+2) := by omega
  have hg : g i=1 := h.one (by omega)
  have hg' : g (i+1)=1 := h.one (by change 2*a (i+1) ≤ 3*a (i+2); omega)
  have hu := five (pair_equation hs.toPrefix (Nat.lt_succ_self (i+1)) hg hg')
    (by omega) hv h₁ (by omega) hpar
  have hcl : Climb a b i 2 := by
    apply hs.climb le_rfl
    intro j hj hj'
    rcases (show j=i ∨ j=i+1 by omega) with rfl|rfl
    · exact ⟨hg,by omega⟩
    · exact ⟨hg',by change a (i+1) < a (i+2); omega⟩
  exact hcl.arrive i le_rfl (by omega) hu hv

theorem Orbit.keep (h : Orbit a b d g) (hp : p.Prime)
    (hk : p^k ∣ b i) (hg : ¬ p^(k+1) ∣ g i) : p^k ∣ b (i+1) := by
  have hs := h.tr (i+1)
  have hb := (hp.pow_dvd_iff_le_factorization (hs.bpos _ (Nat.le_succ i)).ne').mp hk
  have hc := mt (hp.pow_dvd_iff_le_factorization
    (hs.gpos _ (Nat.lt_succ_self i)).ne').mpr hg
  exact (hp.pow_dvd_iff_le_factorization (hs.bpos _ le_rfl).ne').mpr
    (hs.preserve (Nat.lt_succ_self i) hp (.inl hb) (by omega))

theorem Orbit.three (h : Orbit a b d g) (hb : 3 ∣ b i) (hg : g i < 9) : 3 ∣ b (i+1) := by
  have hs := h.tr (i+1)
  have hn : ¬ 3^(1+1) ∣ g i := fun hd => hg.not_ge
    (Nat.le_of_dvd (hs.gpos _ (Nat.lt_succ_self i)) hd)
  simpa using h.keep Nat.prime_three (k:=1) (by simpa using hb) hn


theorem Orbit.arrive (h : Orbit a b d g) (hp : p.Prime) (hl : 64 ≤ p)
    (hh : p^2 ≤ H) (hs : n ≤ i) (h0 : a n < p) (hi : H < a i)
    (hprior : ∀ j, n ≤ j → j ≤ i → a j < 2*H ∧ p ∣ b j) : 3 ∣ b i := by
  obtain ⟨L,hL,hL',hpL,h3,h5⟩ := level hp hl hh
  have h64 := Nat.mul_le_mul_right p hl
  rw [sq] at hh
  have hstart : 2*a n ≤ H := by omega
  let s := Nat.findGreatest (fun j => 2*a j ≤ H) i
  have hsi : s ≤ i := Nat.findGreatest_le _
  have hns : n ≤ s := Nat.le_findGreatest hs hstart
  have hsmall : 2*a s ≤ H := Nat.findGreatest_spec (P := fun j => 2*a j ≤ H) hs hstart
  have high (j : ℕ) (hl : s < j) (hu : j ≤ i) : H < 2*a j :=
    lt_of_not_ge (Nat.findGreatest_is_greatest (P := fun j => 2*a j ≤ H)
      (n:=i) (k:=j) hl hu)
  have hex : ∃ j, s ≤ j ∧ L ≤ a j := ⟨i,hsi,by omega⟩
  let u := Nat.find hex
  have hu : s ≤ u ∧ L ≤ a u := Nat.find_spec hex
  have hui : u ≤ i := Nat.find_min' hex ⟨hsi,by omega⟩
  have hsu : s+2 ≤ u := by
    have hne : u ≠ s := fun hEq => by rw [hEq] at hu; omega
    have hne' : u ≠ s+1 := fun hEq => by
      rw [hEq] at hu
      have := (h.tr (s+1)).up s (Nat.lt_succ_self s)
      omega
    omega
  have hprev (j : ℕ) (hj : s ≤ j) (hju : j < u) : a j < L :=
    lt_of_not_ge fun he => Nat.find_min hex hju ⟨hj,he⟩
  have harr : 3 ∣ b u := by
    have heq : u-2+2=u := by omega
    have ha₁ := hprev (u-2) (by omega) (by omega)
    have ha₂ := hprev (u-2+1) (by omega) (by omega)
    have hb' := (hprior u (by omega) hui).2
    have hc' := hu.2
    rw [← heq] at hb' hc' ⊢
    exact h.double_rise hp hpL h3 h5 ha₁ ha₂ hc' hb'
  have persist (j : ℕ) (huj : u ≤ j) (hji : j ≤ i) : 3 ∣ b j := by
    induction j,huj using Nat.le_induction with
    | base => exact harr
    | succ j hj ih =>
      have ht := (hprior j (by omega) (by omega)).1
      have hh' := high (j+1) (by omega) hji
      apply h.three (ih (by omega))
      by_contra! hn
      have hh'' := (h.tr (j+1)).gap j (Nat.lt_succ_self j)
      have := Nat.mul_le_mul_right (a (j+1)) hn
      omega
  exact persist i hui le_rfl

theorem Orbit.no_small (h : Orbit a b d g) (hb : 3 ∣ b i) : 4 ≤ a i := by
  have hn (j : ℕ) (hj : 3 ∣ b j) : a j ≠ 3 :=
    avoid Nat.prime_three ((h.tr j).red j le_rfl) hj (dvd_refl 3)
  have hne := hn i hb
  have ha := h.low i
  by_contra! hh
  have tr := h.tr (i+1)
  have hp := tr.parity i (Nat.lt_succ_self i)
  have hv := tr.gap i (Nat.lt_succ_self i)
  have hgp := tr.gpos i (Nat.lt_succ_self i)
  have hh' := h.low (i+1)
  have hu := Nat.le_mul_of_pos_left (a (i+1)) hgp
  have hg := Nat.le_mul_of_pos_right (g i) (by omega : 0 < a (i+1))
  exact hn (i+1) (h.three hb (by omega)) (by omega)


theorem Orbit.gap (h : Orbit a b d g) (hp : p.Prime) (hq : q.Prime)
    (hl : 64 ≤ p) (hpq : p < q) (ha : a n < p) (hk : 0 < k)
    (hbp : p^k ∣ b n) (hbq : q ∣ b n) : 2*p^k < q := by
  by_contra! hbad
  let H := p^(k+1)
  have hH : p^2 ≤ H := Nat.pow_le_pow_right hp.pos (by omega)
  have hu : p*q ≤ 2*H := by
    have hh := Nat.mul_le_mul_left p hbad
    unfold H
    rw [pow_succ]
    exact hh.trans (by apply le_of_eq; ring)
  obtain ⟨x,r,hx,hM,hr,hm,hd⟩ := crt_pair hp hq (by omega) (by omega) hpq.ne
  have hstart : a n < x := by
    rcases hd with hh|hh
    · exact ha.trans_le (Nat.le_of_dvd hx hh.1)
    · exact (ha.trans hpq).trans_le (Nat.le_of_dvd hx hh.1)
  have inv (i : ℕ) (hi : n ≤ i) : a i < x ∧ p^k ∣ b i ∧ q ∣ b i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      rcases hi.eq_or_lt with he|hlt
      · rw [← he]
        exact ⟨hstart,hbp,hbq⟩
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      have prev (r : ℕ) (hnr : n ≤ r) (hrj : r ≤ j) := ih r (by omega) hnr
      obtain ⟨hx',hb',hq'⟩ := prev j (by omega) le_rfl
      have tr := h.tr (j+1)
      have hpos := tr.gpos j (Nat.lt_succ_self j)
      have ht := tr.gap j (Nat.lt_succ_self j)
      have hg : g j < a j := by
        have := Nat.mul_le_mul_left (g j) (h.low (j+1))
        omega
      have hq'' : q ∣ b (j+1) := by
        have hsq : g j < q^2 := by
          rw [sq]
          exact ((hg.trans hx').trans_le hM).trans_le (Nat.mul_le_mul_right q hpq.le)
        have hh : ¬ q^(1+1) ∣ g j := fun hd => hsq.not_ge (Nat.le_of_dvd hpos hd)
        simpa using h.keep hq (k:=1) (by simpa using hq') hh
      have hp'' : p^k ∣ b (j+1) := by
        apply h.keep hp hb'
        change ¬ H ∣ g j
        intro hdiv
        have hgH := Nat.le_of_dvd hpos hdiv
        have heq : g j = H := by
          obtain ⟨u,he⟩ := hdiv
          have hh' : H*u < H*2 := by omega
          have hpH : 0 < H := pow_pos hp.pos _
          have hlt' := (Nat.mul_lt_mul_left hpH).mp hh'
          have hu : u=1 := by
            rcases (show u=0 ∨ u=1 by omega) with hz|hz
            · rw [hz,mul_zero] at he
              omega
            · exact hz
          rwa [hu,mul_one] at he
        have harr : 3 ∣ b j := by
          apply h.arrive hp hl hH (by omega : n ≤ j) ha (by omega)
          intro r hnr hrj
          obtain ⟨h₁,h₂,_⟩ := prev r hnr hrj
          exact ⟨(h₁.trans_le hM).trans_le hu,(dvd_pow_self p hk.ne').trans h₂⟩
        have hnext : 3 ∣ b (j+1) := by
          have hd' : 3 ∣ g j*b (j+1) := by
            rw [← tr.den j (by omega)]
            exact dvd_mul_of_dvd_left harr _
          rcases Nat.prime_three.dvd_mul.mp hd' with hh|hh
          · rw [heq] at hh
            have hp3 := Nat.prime_three.dvd_of_dvd_pow hh
            have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hp3
            omega
          · exact hh
        have := Nat.mul_le_mul_left (g j) (h.no_small hnext)
        omega
      refine ⟨?_,hp'',hq''⟩
      have hs : Growth.Step (a j) (b j) (a (j+1)) (b (j+1)) (d j) (g j) :=
        ⟨tr.red _ (by omega),tr.red _ le_rfl,(tr.bpos _ (by omega)).ne',
          (tr.dpos _ (by omega)).ne',hpos.ne',(tr.bpos _ le_rfl).ne',
          tr.num _ (by omega),tr.den _ (by omega),tr.parity _ (by omega)⟩
      have hpv := (dvd_pow_self p hk.ne').trans hp''
      refine no_jump hs (tr.up _ (by omega)) hx' hr hm ?_ ?_
      · exact hd.elim (fun hh => avoid hp hs.ce hpv hh.1)
          (fun hh => avoid hq hs.ce hq'' hh.1)
      · exact hd.elim (fun hh => avoid hq hs.ce hq'' hh.2)
          (fun hh => avoid hp hs.ce hpv hh.2)
  obtain ⟨i,hi,hix⟩ := h.grow n x
  exact hix.not_gt (inv i hi).1

/-- Concrete large-prime version of the simultaneous bound. The choice
of m gives a rational exponent m/(2m−1) tending to one half. -/
theorem Orbit.unconditional (h : Orbit a b d g) (hl : Large S m) (hm : 2 ≤ m)
    (n : ℕ) (hv : ∀ p ∈ S, e p ≤ (b n).factorization p) :
    ∃ R E f, (∏ p ∈ S, p^(e p)) = R*E*(∏ p ∈ S, p^(f p)) ∧
      R^(2*m-1) ≤ (a n)^m ∧ (E=1 ∨ (E ∈ S ∧ E.Prime)) ∧ f ≤ e ∧
      ∀ p ∈ S, ∀ q ∈ S, p < q → 0 < f p → 0 < f q → 2*p^(f p) < q := by
  apply h.product hl (by omega) _ n hv
  intro i hi p hp q hq hpq hbp hbq
  have h64 : 64 ≤ p :=
    (show 64 ≤ 14^2 by decide).trans
      ((Nat.pow_le_pow_right (by decide : 0 < 14) hm).trans (hl p hp).2)
  have hpos := (h.tr i).bpos i le_rfl
  exact h.gap (hl p hp).1 (hl q hq).1 h64 hpq (by omega) hbp (Nat.ordProj_dvd _ _)
    (((hl q hq).1.dvd_iff_one_le_factorization hpos.ne').mpr hbq)

end OddGreedy.Budget

#print axioms OddGreedy.Budget.level
#print axioms OddGreedy.Budget.five
#print axioms OddGreedy.Budget.Orbit.double_rise
#print axioms OddGreedy.Budget.Orbit.arrive
#print axioms OddGreedy.Budget.Orbit.no_small
#print axioms OddGreedy.Budget.Orbit.gap
#print axioms OddGreedy.Budget.Orbit.unconditional
