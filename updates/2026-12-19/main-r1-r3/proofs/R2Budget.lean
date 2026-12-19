import R2Gain

/-!
# A simultaneous product estimate for conflicts between prime powers

The dynamics satisfy the reduced step equations, unboundedness, and a rise
bound of three. The only additional input in the main theorem is a
two-prime gap at cuts of height below fourteen. This is the small-height
case of (G8) in the preceding paper work.
-/

open Finset OddGreedy.Source OddGreedy.Crossing

namespace OddGreedy.Budget

set_option maxHeartbeats 1200000

variable {S : Finset ℕ} {a b d g e f : ℕ → ℕ} {p q i j k m n D C : ℕ}

/-- At any drop below k the cancellation really pays for both k
and the decrement, regardless of the exact initial power. -/
theorem loss_price (h : Prefix a b d g n) (hi : i  <  n) (hp : p.Prime)
    (hk : k  ≤  (b i).factorization p) (ht : (b (i+1)).factorization p  <  k) :
    k + (k - (b (i+1)).factorization p)  ≤  (g i).factorization p := by
  have hb := (h.bpos i hi.le).ne'
  have hd := (h.dpos i hi).ne'
  have hg := (h.gpos i hi).ne'
  have he := (h.bpos (i+1) hi).ne'
  have hg' : k  <  (g i).factorization p := by
    by_contra! hh
    exact ht.not_ge (h.preserve hi hp (.inl hk) hh)
  have hb' := (hp.pow_dvd_iff_le_factorization hb).mpr hk
  have hs : p^k ∣ d i := by
    apply (Nat.Coprime.of_dvd_left hb' (h.red _ hi.le).symm).dvd_of_dvd_mul_left
    rw [h.num i hi]
    exact dvd_add hb' (dvd_mul_of_dvd_left
      ((hp.pow_dvd_iff_le_factorization hg).mpr hg'.le) _)
  have hv := (hp.pow_dvd_iff_le_factorization hd).mp hs
  have eq := congrArg (fun x : ℕ => x.factorization p) (h.den i hi)
  simp only [Nat.factorization_mul hb hd, Nat.factorization_mul hg he, Finsupp.add_apply] at eq
  omega

theorem shifted (A : ℕ) (hp : p.Prime) (hq : q.Prime) (hl : 3 < p) (hpq : p < q) :
    ∃ z : ℕ, A < z ∧ z  ≤  A + 3*p*q ∧ p ∣ z ∧ q ∣ z+1 ∧ z%3=1 := by
  let m := 3*p*q
  have hm : 0  <  m := Nat.mul_pos (Nat.mul_pos (by decide) hp.pos) hq.pos
  let h₁ := (Nat.coprime_primes Nat.prime_three hp).mpr hl.ne
  let h₂ := ((Nat.coprime_primes Nat.prime_three hq).mpr (by omega)).mul_left
    ((Nat.coprime_primes hp hq).mpr hpq.ne)
  let r := Nat.chineseRemainder h₁ 1 0
  let s := Nat.chineseRemainder h₂ r (q-1)
  have hs : s.val  <  m := Nat.chineseRemainder_lt_mul h₂ _ _ (by positivity) hq.ne_zero
  let z := s.val + ((A+m-s.val)/m)*m
  have hdiv := Nat.mod_add_div (A+m-s.val) m
  have hmod := Nat.mod_lt (A+m-s.val) hm
  have hz : z ≡ s.val [MOD m] := by
    unfold z Nat.ModEq
    simp
  have h3 : z ≡ r.val [MOD 3*p] :=
    (hz.of_dvd (dvd_mul_right _ _)).trans s.property.1
  have hq' : z ≡ q-1 [MOD q] :=
    (hz.of_dvd (dvd_mul_left _ _)).trans s.property.2
  have hq'' : z+1 ≡ q [MOD q] := by
    simpa [Nat.sub_add_cancel hq.pos] using hq'.add (Nat.ModEq.refl 1)
  refine ⟨z,?_,?_,Nat.modEq_zero_iff_dvd.mp
    ((h3.of_dvd (dvd_mul_left _ _)).trans r.property.2),
    (hq''.dvd_iff dvd_rfl).mpr dvd_rfl,?_⟩
  · unfold z
    rw [mul_comm ((A+m-s.val)/m)]
    omega
  · change z  ≤  A+m
    unfold z
    rw [mul_comm ((A+m-s.val)/m)]
    omega
  · exact (h3.of_dvd (dvd_mul_right _ _)).trans r.property.1

/-- The only dynamical facts used before the low-height gap test. -/
structure Orbit (a b d g : ℕ → ℕ) : Prop where
  tr : ∀ n, Trace a b d g n 3
  low : ∀ n, 2  ≤  a n
  grow : ∀ n A, ∃ j, n ≤ j ∧ A ≤ a j

theorem Orbit.hit (h : Orbit a b d g) (hp : p.Prime) (hq : q.Prime)
    (hl : 3 < p) (hpq : p < q) (n : ℕ) :
    ∃ t  ≥  n, (¬ p ∣ b (t+1) ∨ ¬ q ∣ b (t+1)) ∧
      ∀ i, n ≤ i → i  ≤  t → a i  <  a n + 3*p*q := by
  obtain ⟨z,ha,hz,hpz,hqz,h3⟩ := shifted (a n) hp hq hl hpq
  have he : ∃ j, n ≤ j ∧ z ≤ a j := h.grow n z
  let t := Nat.find he - 1
  have hs := Nat.find_spec he
  have ht : t+1=Nat.find he := by
    have hn : n≠Nat.find he := by
      intro hh
      rw [← hh] at hs
      omega
    unfold t
    omega
  rw [← ht] at hs
  have hn : n ≠ t+1 := by
    intro hh
    rw [← hh] at hs
    omega
  have prior (i : ℕ) (hi : n ≤ i) (hi' : i  ≤  t) : a i  <  z :=
    lt_of_not_ge fun hh => (Nat.find_min he (by omega : i < Nat.find he)) ⟨hi,hh⟩
  refine ⟨t,by omega,?_,fun i hi hi' => (prior i hi hi').trans_le hz⟩
  have tr := h.tr (t+1)
  have hpv := prior t (by omega) le_rfl
  have hu := tr.up t (Nat.lt_succ_self t)
  by_contra! hh
  obtain ⟨hb,hb'⟩ := hh
  have hnp : a (t+1) ≠ z := by
    intro heq
    have hd := Nat.dvd_gcd (heq.symm ▸ hpz : p ∣ a (t+1)) hb
    rw [(tr.red _ le_rfl).gcd_eq_one] at hd
    exact hp.not_dvd_one hd
  have hnq : a (t+1) ≠ z+1 := by
    intro heq
    have hd := Nat.dvd_gcd (heq.symm ▸ hqz : q ∣ a (t+1)) hb'
    rw [(tr.red _ le_rfl).gcd_eq_one] at hd
    exact hq.not_dvd_one hd
  have hd := Nat.dvd_gcd (by omega : 3 ∣ a t) (by omega : 3 ∣ a (t+1))
  rw [(tr.consecutive (Nat.lt_succ_self t)).gcd_eq_one] at hd
  omega


def Conflict (e : ℕ → ℕ) (p q : ℕ) : Prop :=
  p < q ∧ 0 < e p ∧ 0 < e q ∧ q ≤ 2*p^(e p)

def Active (S : Finset ℕ) (e : ℕ → ℕ) (p : ℕ) : Prop :=
  p ∈ S ∧ ∃ q ∈ S, Conflict e p q ∨ Conflict e q p

def Free (S : Finset ℕ) (e : ℕ → ℕ) : Prop := ∀ p, ¬Active S e p

def Live (S : Finset ℕ) (e : ℕ → ℕ) (x : ℕ) : Prop :=
  ∀ p, Active S e p → e p ≤ x.factorization p

def price (e : ℕ → ℕ) (p : ℕ) : ℕ := p^(e p+1)

def mass (S : Finset ℕ) (e : ℕ → ℕ) : ℕ := ∏ p ∈ S, p^(e p)

def Large (S : Finset ℕ) (m : ℕ) : Prop :=
  ∀ p ∈ S, p.Prime ∧ 14^m ≤ p

theorem Large.lower (hl : Large S m) (hm : 1 ≤ m) (hp : p ∈ S) : 14 ≤ p :=
  (Nat.le_self_pow (by omega : m≠0) 14).trans (hl p hp).2

theorem Active.mono (ha : Active S f p) (hle : f ≤ e) : Active S e p := by
  have mono {x y : ℕ} (hc : Conflict f x y) : Conflict e x y :=
    ⟨hc.1,hc.2.1.trans_le (hle x),hc.2.2.1.trans_le (hle y),hc.2.2.2.trans
      (Nat.mul_le_mul_left 2 (by
        by_cases hx : x=0
        · subst x
          rw [zero_pow hc.2.1.ne',zero_pow (hc.2.1.trans_le (hle 0)).ne']
        · exact Nat.pow_le_pow_right (by omega) (hle x)))⟩
  obtain ⟨hs,q,hq,hh⟩ := ha
  exact ⟨hs,q,hq,hh.imp mono mono⟩

theorem Active.pos (ha : Active S e p) : 0 < e p := by
  obtain ⟨_,_,_,hh|hh⟩ := ha
  · exact hh.2.1
  · exact hh.2.2.1

theorem Orbit.loss (h : Orbit a b d g) (hl : Large S m) (hm : 1 ≤ m)
    (hf : ¬ Free S e) (hv : Live S e (b n)) :
    ∃ D t, a t < a n + 6*D ∧ (∀ p, Active S e p → D ≤ price e p) ∧
      Live S e (b t) ∧ ¬ Live S e (b (t+1)) := by
  classical
  let T := S.filter (Active S e)
  have hT : T.Nonempty := by
    unfold Free at hf
    push Not at hf
    obtain ⟨p,hp⟩ := hf
    exact ⟨p,mem_filter.mpr ⟨hp.1,hp⟩⟩
  obtain ⟨x,hx,hmin⟩ := T.exists_min_image (price e) hT
  have hactive := (mem_filter.mp hx).2
  let D := price e x
  have hD (p : ℕ) (hp : Active S e p) : D ≤ price e p :=
    hmin p (mem_filter.mpr ⟨hp.1,hp⟩)
  obtain ⟨hxs,y,hys,hxy⟩ := hactive
  have pair : ∃ p q, p ∈ S ∧ q ∈ S ∧ Conflict e p q ∧ p*q ≤ 2*D := by
    rcases hxy with hh|hh
    · refine ⟨x,y,hxs,hys,hh,?_⟩
      have hh' := Nat.mul_le_mul_left x hh.2.2.2
      unfold D price
      rw [pow_succ]
      exact hh'.trans (by apply le_of_eq; ring)
    · refine ⟨y,x,hys,hxs,hh,?_⟩
      have hh' := Nat.le_self_pow (by have := hh.2.2.1; omega : e x ≠ 0) x
      unfold D price
      rw [pow_succ]
      have := Nat.mul_le_mul_right x (hh.1.le.trans hh')
      omega
  obtain ⟨p,q,hp,hq,hc,hd⟩ := pair
  have hap : Active S e p := ⟨hp,q,hq,.inl hc⟩
  have haq : Active S e q := ⟨hq,p,hp,.inr hc⟩
  obtain ⟨r,hr,hbad,hprior⟩ := h.hit (hl p hp).1 (hl q hq).1
    (by have := hl.lower hm hp; omega) hc.1 n
  have he : ∃ t, n ≤ t ∧ ¬ Live S e (b (t+1)) := by
    refine ⟨r,hr,fun ht => ?_⟩
    have hb := (h.tr (r+1)).bpos (r+1) le_rfl
    rcases hbad with hh|hh
    · exact hh (((hl p hp).1.dvd_iff_one_le_factorization hb.ne').mpr
        (hap.pos.trans_le (ht p hap)))
    · exact hh (((hl q hq).1.dvd_iff_one_le_factorization hb.ne').mpr
        (haq.pos.trans_le (ht q haq)))
  let t := Nat.find he
  have ht : n ≤ t ∧ ¬ Live S e (b (t+1)) := Nat.find_spec he
  have htr : t ≤ r := Nat.find_min' he ⟨hr,fun hv' => by
    have hb := (h.tr (r+1)).bpos (r+1) le_rfl
    rcases hbad with hh|hh
    · exact hh (((hl p hp).1.dvd_iff_one_le_factorization hb.ne').mpr
        (hap.pos.trans_le (hv' p hap)))
    · exact hh (((hl q hq).1.dvd_iff_one_le_factorization hb.ne').mpr
        (haq.pos.trans_le (hv' q haq)))⟩
  refine ⟨D,t,?_,hD,?_,ht.2⟩
  · have := hprior t ht.1 htr
    rw [mul_assoc 3 p q] at this
    omega
  · rcases ht.1.eq_or_lt with heq|hlt
    · rwa [← heq]
    · by_contra hc'
      apply Nat.find_min he (show t-1 < t by omega)
      exact ⟨by omega,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ t)]⟩


theorem Orbit.reduce (h : Orbit a b d g) (hl : Large S m) (hm : 1 ≤ m)
    (hf : ¬ Free S e) (hv : Live S e (b n)) :
    ∃ D t C f p, a t < a n + 6*D ∧ D ≤ price e p ∧ p ∈ S ∧ p ∣ C ∧ 0 < C ∧
      C*C ≤ g t ∧ C*p^(e p) ≤ g t ∧ f ≤ e ∧ Live S f (b (t+1)) ∧
      mass S e = C*mass S f ∧ (∀ q, q.Prime → q ∣ C → q ∈ S) := by
  classical
  obtain ⟨D,t,ht,hD,hlive,hdead⟩ := h.loss hl hm hf hv
  let y (p : ℕ) := (b (t+1)).factorization p
  let f (p : ℕ) := if Active S e p then min (e p) (y p) else e p
  let w (p : ℕ) := e p - f p
  let l (p : ℕ) := if f p < e p then e p else 0
  let C := mass S w
  let L := mass S l
  have hle : f ≤ e := by
    intro p
    dsimp [f]
    split <;> omega
  have hf' : Live S f (b (t+1)) := by
    intro p hp
    change f p ≤ y p
    simp [f,hp.mono hle]
  have hc : C*L ≤ g t := by
    have hs := h.tr (t+1)
    have hgt := hs.gpos t (by omega)
    apply le_trans _ (part_le S hgt.ne')
    unfold C L mass part
    rw [← prod_mul_distrib]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hp
    have hp' := (hl p hp).1
    rw [← pow_add]
    apply Nat.pow_le_pow_right hp'.pos
    dsimp [l,w]
    by_cases he : f p < e p
    · have ha : Active S e p := by
        by_contra hn
        simp [f,hn] at he
      have hy : y p < e p := by
        simp [f,ha] at he
        exact he
      have hfq : f p = y p := by simp [f,ha,min_eq_right hy.le]
      have hv' := loss_price hs.toPrefix (Nat.lt_succ_self t) hp' (hlive p ha) hy
      rw [if_pos he,hfq,add_comm]
      exact hv'
    · have := hle p
      rw [if_neg he]
      omega
  have hcl : C ≤ L := by
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hp
    apply Nat.pow_le_pow_right (hl p hp).1.pos
    dsimp [w,l]
    split <;> omega
  have hcpos : 0 < C := prod_pos (fun p hp => pow_pos (hl p hp).1.pos _)
  unfold Live at hdead
  push Not at hdead
  obtain ⟨p,hp,hfail⟩ := hdead
  have hf'lt : f p < e p := by
    have hy : y p < e p := hfail
    simp [f,hp,hy]
  have hpC : p ∣ C :=
    (dvd_pow_self p (by unfold w; omega : w p ≠ 0)).trans
      (dvd_prod_of_mem (fun q => q^(w q)) hp.1)
  have hpL : p^(e p) ≤ L := by
    have hd := dvd_prod_of_mem (fun q => q^(l q)) hp.1
    rw [show l p=e p by simp [l,hf'lt]] at hd
    exact Nat.le_of_dvd (hcpos.trans_le hcl) hd
  refine ⟨D,t,C,f,p,ht,hD p hp,hp.1,hpC,hcpos,(Nat.mul_le_mul_left _ hcl).trans hc,
    (Nat.mul_le_mul_left _ hpL).trans hc,hle,hf',?_,?_⟩
  · unfold C mass
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun p _ => (pow_sub_mul_pow p (hle p)).symm
  · intro q hq hd
    obtain ⟨r,hr,hr'⟩ := (hq.prime.dvd_finsetProd_iff (fun p => p^(w p))).mp hd
    have heq := (Nat.prime_dvd_prime_iff_eq hq (hl r hr).1).mp
      (hq.dvd_of_dvd_pow hr')
    exact heq.symm ▸ hr


/-- The post-loss input required of the earlier two-prime theorem.
It is invoked only when a single exceptional prime has been removed. -/
def SmallGap (a b : ℕ → ℕ) (S : Finset ℕ) : Prop :=
  ∀ n, a n < 14 → ∀ p ∈ S, ∀ q ∈ S, p < q →
    0 < (b n).factorization p → 0 < (b n).factorization q →
      2*p^((b n).factorization p) < q

theorem SmallGap.finish (hs : SmallGap a b S) (hl : Large S m)
    (ha : a n < 14) (hv : Live S f (b n)) : Free S f := by
  have no (p q : ℕ) (hp : p ∈ S) (hq : q ∈ S) (hc : Conflict f p q) : False := by
    have hp' := hv p ⟨hp,q,hq,.inl hc⟩
    have hq' := hv q ⟨hq,p,hp,.inr hc⟩
    have hb := hs n ha p hp q hq hc.1 (hc.2.1.trans_le hp') (hc.2.2.1.trans_le hq')
    exact hb.not_ge (hc.2.2.2.trans
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (hl p hp).1.pos hp')))
  rintro p ⟨hp,q,hq,hh|hh⟩
  · exact no p q hp hq hh
  · exact no q p hq hp hh

theorem single (hl : Large S m) (hm : 1 ≤ m) (hp : p ∈ S) (hd : p ∣ C) (hc : 0 < C)
    (hr : ∀ q, q.Prime → q ∣ C → q ∈ S) (h : C*p^k < 7*p^(k+1)) : C=p := by
  have hp' := (hl p hp).1.pos
  have he : C < 7*p := by
    apply (Nat.mul_lt_mul_left (pow_pos hp' k)).mp
    rw [pow_succ] at h
    convert h using 1 <;> ring
  obtain ⟨u,rfl⟩ := hd
  have hu : u=1 := by
    by_contra hn
    obtain ⟨q,hq,hqu⟩ := Nat.exists_prime_and_dvd hn
    have hqs := hr q hq (hqu.trans (dvd_mul_left u p))
    have hu' : 0 < u := Nat.pos_of_mul_pos_left hc
    have hu'' := (hl.lower hm hqs).trans (Nat.le_of_dvd hu' hqu)
    rw [mul_comm 7 p] at he
    have := (Nat.mul_lt_mul_left hp').mp he
    omega
  rw [hu,mul_one]

theorem charged {A B : ℕ} (hm : 1 ≤ m) (hC : 14^m ≤ C)
    (hc : C*C*B < 14*A) : C^(2*m-1)*B^m ≤ A^m := by
  have hh : (C*C*B)^m ≤ (14*A)^m := Nat.pow_le_pow_left hc.le m
  have hu : C^(2*m-1)*B^m*C ≤ 14^m*A^m := by
    rw [← mul_pow]
    refine le_trans (le_of_eq ?_) hh
    rw [mul_pow,show C*C=C^2 by ring,← pow_mul,mul_right_comm,
      ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2*m)]
  have hp : 0 < 14^m := by positivity
  exact Nat.le_of_mul_le_mul_left (calc
    14^m*(C^(2*m-1)*B^m) ≤ C*(C^(2*m-1)*B^m) := Nat.mul_le_mul_right _ hC
    _ ≤ 14^m*A^m := by rwa [mul_comm C]) hp

def Decomposition (S : Finset ℕ) (e : ℕ → ℕ) (m A : ℕ) : Prop :=
  ∃ R E f, mass S e = R*E*mass S f ∧ R^(2*m-1) ≤ A^m ∧
    (E=1 ∨ E ∈ S) ∧ f ≤ e ∧ Free S f


theorem Orbit.peel (h : Orbit a b d g) (hl : Large S m) (hm : 1 ≤ m)
    (hs : SmallGap a b S) (n : ℕ) (hv : Live S e (b n)) :
    Decomposition S e m (a n) := by
  suffices ∀ A, ∀ i, a i=A → ∀ w, Live S w (b i) → Decomposition S w m A from
    this _ n rfl e hv
  intro A
  induction A using Nat.strong_induction_on with
  | h A ih =>
    intro i hi w hw
    have hA : 0 < A := by have := h.low i; omega
    have hA' : 1 ≤ A^m := pow_pos hA _
    by_cases hfree : Free S w
    · refine ⟨1,1,w,by simp,by simpa,.inl rfl,le_rfl,hfree⟩
    obtain ⟨D,t,C,f,p,ht,hd,hp,hpc,hc,hcc,hcp,hfw,hf,hprod,hsupp⟩ :=
      h.reduce hl hm hfree hw
    have hcp' := Nat.le_of_dvd hc hpc
    have hpow : 14^m ≤ C := (hl p hp).2.trans hcp'
    have hc14 := (hl.lower hm hp).trans hcp'
    have hgt : D ≤ g t := by
      unfold price at hd
      rw [pow_succ,mul_comm] at hd
      exact (hd.trans (Nat.mul_le_mul_right _ hcp')).trans hcp
    have htr := h.tr (t+1)
    have hnext := htr.gap t (Nat.lt_succ_self t)
    have hglt : g t < a t := by
      have := Nat.mul_le_mul_left (g t) (h.low (t+1))
      omega
    by_cases he : D ≤ A
    · have hlt : C*C*a (t+1) < 14*A :=
        (Nat.mul_le_mul_right _ hcc).trans_lt (hnext.trans_le (by omega))
      have hlt' : a (t+1) < A := by
        have h14 : 14 ≤ C*C := hc14.trans (Nat.le_mul_of_pos_right _ hc)
        exact (Nat.mul_lt_mul_left (by decide : 0 < 14)).mp
          ((Nat.mul_le_mul_right _ h14).trans_lt hlt)
      obtain ⟨R,E,v,hr,hrb,he',hv',hfree'⟩ := ih _ hlt' _ rfl f hf
      refine ⟨C*R,E,v,?_,?_,he',hv'.trans hfw,hfree'⟩
      · rw [hprod,hr]
        ring
      · rw [mul_pow]
        exact (Nat.mul_le_mul_left _ hrb).trans (charged hm hpow hlt)
    · have h14 : a (t+1) < 14 := by
        have hpD : 0 < D := by omega
        apply (Nat.mul_lt_mul_left hpD).mp
        have := (Nat.mul_le_mul_right (a (t+1)) hgt).trans_lt hnext
        omega
      have hc' : C=p := single hl hm hp hpc hc hsupp
        (hcp.trans_lt (lt_of_lt_of_le (show g t < 7*D by omega)
          (Nat.mul_le_mul_left _ hd)))
      exact ⟨1,C,f,by simpa using hprod,by simpa,.inr (hc'.symm ▸ hp),
        hfw,hs.finish hl h14 hf⟩

/-- For every divisor represented by e, the only uncharged loss is
a single prime, and powers left at distinct bases have the required gap. -/
theorem Orbit.product (h : Orbit a b d g) (hl : Large S m) (hm : 1 ≤ m)
    (hs : SmallGap a b S) (n : ℕ) (hv : ∀ p ∈ S, e p ≤ (b n).factorization p) :
    ∃ R E f, (∏ p ∈ S, p^(e p)) = R*E*(∏ p ∈ S, p^(f p)) ∧
      R^(2*m-1) ≤ (a n)^m ∧ (E=1 ∨ (E ∈ S ∧ E.Prime)) ∧ f ≤ e ∧
      ∀ p ∈ S, ∀ q ∈ S, p < q → 0 < f p → 0 < f q → 2*p^(f p) < q := by
  obtain ⟨R,E,f,hprod,hr,he,hf,hfree⟩ := h.peel hl hm hs n (e:=e) (fun p hp => hv p hp.1)
  refine ⟨R,E,f,hprod,hr,he.imp_right (fun hE => ⟨hE,(hl E hE).1⟩),hf,?_⟩
  intro p hp q hq hpq hep heq
  exact lt_of_not_ge fun hn => hfree p ⟨hp,q,hq,.inl ⟨hpq,hep,heq,hn⟩⟩

end OddGreedy.Budget

#print axioms OddGreedy.Budget.loss_price
#print axioms OddGreedy.Budget.shifted
#print axioms OddGreedy.Budget.Orbit.hit
#print axioms OddGreedy.Budget.Orbit.loss
#print axioms OddGreedy.Budget.Orbit.reduce
#print axioms OddGreedy.Budget.Orbit.product
