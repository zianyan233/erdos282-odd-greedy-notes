import Source

/-!
# A common multiple forcing all last jumps to be positive

At a downward jump followed by a rise, the negative product of the two
jump sizes would be a square modulo a divisor of the middle height.
-/

namespace OddGreedy.Crossing

set_option maxHeartbeats 900000

theorem negative_symbol {w n : ℕ} (hw : 0 < w) (hn : 4*w ∣ n+1) :
    jacobiSym (-(w:ℤ)) n = -1 := by
  have h4 : 4 ∣ n+1 := dvd_trans (dvd_mul_right _ w) hn
  have ho := Nat.odd_iff.mpr (show n%2=1 by omega)
  have hm : n % (4*w) = 4*w-1 := by
    have hh := Nat.mod_lt n (by omega : 0 < 4*w)
    have he := Nat.mod_eq_zero_of_dvd hn
    by_cases hc : n % (4*w)+1 < 4*w
    · rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < 4*w by omega), Nat.mod_eq_of_lt hc] at he
      omega
    omega
  have h₁ : jacobiSym (-1) n = -1 := by
    rw [jacobiSym.mod_right _ ho]
    norm_num [show n % 4 = 3 by omega]
  have h₂ : jacobiSym (w:ℤ) n = 1 := by
    rw [jacobiSym.mod_right' w ho, hm]
    have odd := Nat.odd_iff.mpr (show (4*w-1)%2=1 by omega)
    have h₃ : jacobiSym (4*(w:ℤ)) (4*w-1) = 1 := by
      rw [jacobiSym.mod_left, show (4*(w:ℤ)) % ((4*w-1:ℕ):ℤ) = 1 by
        rw [show (4*(w:ℤ)) = 1+((4*w-1:ℕ):ℤ) by omega, Int.add_emod_right,
          Int.emod_eq_of_lt (by omega) (by omega)], jacobiSym.one_left]
    rw [jacobiSym.mul_left, jacobiSym.at_four odd, one_mul] at h₃
    exact h₃
  rw [show -(w:ℤ) = (-1)*(w:ℤ) by ring, jacobiSym.mul_left, h₁, h₂, mul_one]

def period (r : ℕ) := 4 * (Nat.lcmUpto r)^3

theorem divides_lcm {u r : ℕ} (hu : 0 < u) (hr : u ≤ r) : u ∣ r.lcmUpto := by
  exact Finset.dvd_lcm (s := Finset.Icc 1 r) (f := id) (b := u)
    (Finset.mem_Icc.mpr ⟨hu,hr⟩)

theorem log_period (r : ℕ) :
    Real.log (period r) ≤ Real.log 4 + 3 * (Real.log 4 + 4) * r := by
  have hp : (0:ℝ) < r.lcmUpto := by exact_mod_cast Nat.lcmUpto_pos r
  have h := Chebyshev.psi_le_const_mul_self (x := r) (by positivity)
  rw [Chebyshev.psi_eq_log_lcmUpto] at h
  unfold period
  push_cast
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast
  linarith

theorem forbidden_turn {u v y t x r d : ℕ} (hx : period r ∣ x)
    (he : y+t=x) (ht : 0<t) (ht' : t≤r)
    (hu : 0<u) (hu' : u≤r) (hv : 0<v) (hv' : v≤r)
    (hd : y ∣ u*d^2+v) : False := by
  have hh : t * (4*(u*v)) ∣ x := by
    apply dvd_trans _ hx
    unfold period
    rw [show 4*r.lcmUpto^3 = r.lcmUpto*(4*(r.lcmUpto*r.lcmUpto)) by ring]
    exact Nat.mul_dvd_mul (divides_lcm ht ht') (Nat.mul_dvd_mul (dvd_refl _)
      (Nat.mul_dvd_mul (divides_lcm hu hu') (divides_lcm hv hv')))
  obtain ⟨k,hk⟩ := hh
  have hw := Nat.mul_pos hu hv
  have htq : 0 < 4*(u*v)*k := by
    by_contra! hn
    rw [mul_assoc] at hk
    rw [show 4*(u*v)*k = 0 by omega, mul_zero] at hk
    omega
  let n := 4*(u*v)*k-1
  have hn : n+1=4*(u*v)*k := by unfold n; omega
  have hy : y=t*n := by
    rw [mul_assoc, ← hn, Nat.mul_add, mul_one] at hk
    omega
  have hdn : n ∣ u*d^2+v := (dvd_mul_left n t).trans (hy ▸ hd)
  have hz := (ZMod.natCast_eq_zero_iff _ n).mpr hdn
  push_cast at hz
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one (negative_symbol hw ⟨k,hn⟩)
  refine ⟨(u:ZMod n)*d,?_⟩
  push_cast
  linear_combination -(u:ZMod n) * hz

open OddGreedy.Source

variable {a b d g : ℕ → ℕ} {n i r x L : ℕ}

theorem pair_equation (h : Prefix a b d g n) (hi : i+1<n)
    (h₁ : g i = 1) (h₂ : g (i+1) = 1) :
    a i*d i^2+a (i+2) = a (i+1)*(d i+d (i+1)) := by
  have ha := h.num i (by omega)
  have hb := h.den i (by omega)
  have hc := h.num (i+1) hi
  rw [h₁,one_mul] at ha hb
  rw [h₂,one_mul] at hc
  change a (i+1)*d (i+1) = b (i+1) + a (i+2) at hc
  calc
    _ = (a i*d i)*d i + a (i+2) := by ring
    _ = _ := by rw [ha,add_mul,hb,mul_add,hc]; omega

/-- At every final middle height below a multiple of the period,
a preceding drop followed by a rise is impossible. -/
theorem rise_back {z y f D E : ℕ}
    (hx : period r ∣ x) (hy : x ≤ y+r)
    (hz' : z < x) (hy' : y < x) (hf : y < f) (hh : f ≤ y+r)
    (hne : z ≠ y) (he : z*D^2+f = y*(D+E)) : z < y := by
  by_contra! h
  have hd : y ∣ (z-y)*D^2+(f-y) := by
    have eq : z*D^2+f = y*(D^2+1)+((z-y)*D^2+(f-y)) := by
      rw [Nat.sub_mul, mul_add, mul_one]
      have := Nat.mul_le_mul_right (D^2) h
      omega
    rw [eq] at he
    exact (Nat.dvd_add_iff_right (dvd_mul_right y (D^2+1))).mpr ⟨_,he⟩
  exact forbidden_turn (d := D) (t := x-y) (y := y) (u := z-y) (v := f-y) hx
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd

structure Trace (a b d g : ℕ → ℕ) (n J : ℕ) : Prop extends Prefix a b d g n where
  up : ∀ i < n, a (i+1) ≤ a i+J
  oddD : ∀ i < n, Odd (d i)
  oddG : ∀ i < n, Odd (g i)
  parity : ∀ i < n, (a i+a (i+1))%2 = 1

variable {J p k : ℕ}

theorem Trace.rich (h : Trace a b d g n J)
    {s t : ℕ} (hst : s≤t) (ht : t≤n) : a t ≤ a s+(t-s)*J := by
  induction t, hst using Nat.le_induction with
  | base => simp
  | succ t hst ih =>
    rw [show t+1-s=t-s+1 by omega, add_mul,one_mul]
    have := h.up t (by omega)
    have := ih (by omega)
    omega

/-- The last L steps before a first crossing have no cancellation and
are all rises. This works for any fixed rise cap J. -/
theorem Trace.ascending (h : Trace a b d g n J)
    (hl : 0 < L) (_hJ : 0<J) (hn : L≤n)
    (hx : period (L*J) ∣ x) (ht : 3*(L*J) ≤ x)
    (hb : ∀ j < n, a j < x) (he : x ≤ a n) :
    ∀ j, n-L ≤ j → j<n → g j=1 ∧ a j < a (j+1) := by
  have near (i : ℕ) (h₁ : n-L≤ i) (h₂ : i≤n) : x ≤ a i+L*J := by
    have := h.rich h₂ le_rfl
    have := Nat.mul_le_mul_right J (show n-i≤L by omega)
    omega
  have one (i : ℕ) (h₁ : n-L≤ i) (h₂ : i<n) : g i = 1 := by
    have := near (i+1) (by omega) (by omega)
    have := Nat.odd_iff.mp (h.oddG i h₂)
    have := h.gap i h₂
    have := hb i h₂
    by_contra hne
    have := Nat.mul_le_mul_right (a (i+1)) (show 3≤g i by omega)
    omega
  intro j hs hn'
  refine ⟨one j hs hn',?_⟩
  have last : a (n-1) < a n := (hb (n-1) (by omega)).trans_le he
  have hJ' : J ≤ L*J := by simpa using Nat.mul_le_mul_right J hl
  have hj₀ : j ≤ n-1 := by omega
  induction hj₀ using Nat.decreasingInduction with
  | self => simpa [Nat.sub_add_cancel (show 1≤n by omega)] using last
  | of_succ j hj ih =>
    have hh := h.parity j (by omega)
    have step := ih (by omega) (by omega)
    exact rise_back hx (near (j+1) (by omega) (by omega)) (hb _ (by omega))
      (hb _ (by omega)) step (by have := h.up (j+1) (by omega); omega)
      (by omega) (pair_equation h.toPrefix (by omega : j+1<n)
        (one _ hs (by omega)) (one _ (by omega) (by omega)))

theorem Trace.positive_window (h : Trace a b d g n J)
    (hl : 0 < L) (hJ : 0<J) (ha : a 0 + 4*period (L*J) ≤ a n) :
    ∃ s, s+L ≤ n ∧ ∀ j, s≤j → j<s+L → g j=1 ∧ a j < a (j+1) := by
  let M := period (L*J)
  have hp : 0 < M := by unfold M period; have := Nat.lcmUpto_pos (L*J); positivity
  have hu : L*J ≤ M := by
    apply Nat.le_of_dvd hp
    exact dvd_mul_of_dvd_right (dvd_pow (divides_lcm (Nat.mul_pos hl hJ) le_rfl) (by decide : 3≠0)) _
  let x := M * (a 0 / M + 4)
  have hd := Nat.mod_add_div (a 0) M
  have hr := Nat.mod_lt (a 0) hp
  have hxx : x = M*(a 0 / M) + 4*M := by unfold x; ring
  have ex : ∃ t : ℕ, x ≤ a t := ⟨n,by change a 0 + 4*M ≤ a n at ha; omega⟩
  let t := Nat.find ex
  have he : x ≤ a t := Nat.find_spec ex
  have ht : t ≤ n := Nat.find_min' ex (by change a 0 + 4*M ≤ a n at ha; omega)
  have lb : L ≤ t := by
    by_contra! hn
    have hh := h.rich (Nat.zero_le t) ht
    rw [Nat.sub_zero] at hh
    have := Nat.mul_le_mul_right J hn.le
    omega
  have ht' : ∀ j < t, a j < x := fun j hj => lt_of_not_ge (Nat.find_min ex hj)
  have ht₀ : Trace a b d g t J :=
    ⟨h.toPrefix.take ht,fun i hi => h.up i (by omega),fun i hi => h.oddD i (by omega),
      fun i hi => h.oddG i (by omega),fun i hi => h.parity i (by omega)⟩
  refine ⟨t-L,by omega,?_⟩
  rw [Nat.sub_add_cancel lb]
  exact ht₀.ascending hl hJ lb (dvd_mul_right M _) (by omega) ht' he


private theorem modThree :
    ∀ A < 3, ∀ B < 3, ∀ D < 3, ∀ E < 3,
    (A*D)%3=(B+A)%3 → (A*E)%3=(B*D+A)%3 → (B*D*E)%3=0 := by
  intro A ha B hb D hd E he
  interval_cases A <;> interval_cases B <;> interval_cases D <;> interval_cases E <;> decide

private theorem force3 {A B D E : ℕ}
    (h₁ : A*D=B+(A+3)) (h₂ : (A+3)*E=B*D+(A+3+3)) : 3 ∣ B*D*E := by
  have ha := congrArg (fun x => x%3) h₁
  have hb := congrArg (fun x => x%3) h₂
  have T := modThree (A%3) (by omega) (B%3) (by omega) (D%3) (by omega) (E%3) (by omega)
  simp only [Nat.mul_mod,Nat.add_mod, Nat.mod_mod, Nat.mod_self,Nat.add_zero] at ha hb T
  exact Nat.dvd_of_mod_eq_zero (by simpa only [Nat.mul_mod, Nat.mod_mod] using T ha hb)

private theorem even_pair {A C F D E : ℕ} (h : A*D^2+F=C*(D+E))
    (hc : C%2=0) (ha : A+1=C ∨ A+3=C) (hf : C+1=F ∨ C+3=F)
    (hd : Odd D) (he : Odd E) : (A+1=C ∧ C+1=F) ∨ (A+3=C ∧ C+3=F) := by
  have h₄ : 4 ∣ C*(D+E) := by
    rw [show 4=2*2 by decide]
    exact Nat.mul_dvd_mul (Nat.dvd_of_mod_eq_zero hc) (even_iff_two_dvd.mp (hd.add_odd he))
  have hh := Nat.mod_eq_zero_of_dvd h₄
  rw [← h, Nat.add_mod, Nat.mul_mod, Nat.pow_mod] at hh
  have hod := Nat.odd_iff.mp hd
  have heq : D%4=1 ∨ D%4=3 := by omega
  rcases heq with ht|ht <;> rw [ht] at hh <;> norm_num at hh <;> omega

/-- Local data in an interval of strictly positive jumps. -/
structure Climb (a b : ℕ → ℕ) (s l : ℕ) : Prop where
  jump : ∀ j, s≤j → j<s+l → a j+1=a (j+1) ∨ a j+3=a (j+1)
  equal : ∀ j, s≤j → j+1<s+l → a (j+1)%2=0 →
    (a j+1=a (j+1) ∧ a (j+1)+1=a (j+2)) ∨
    (a j+3=a (j+1) ∧ a (j+1)+3=a (j+2))
  arrive : ∀ j, s≤j → j+1<s+l → a j+3=a (j+1) → a (j+1)+3=a (j+2) →
    3 ∣ b (j+2)
  stays : ∀ j, s≤j → j<s+l → 3 ∣ b j → 3 ∣ b (j+1)
  avoid : ∀ j, s≤j → j≤ s+l → 3 ∣ b j → ¬3 ∣ a j

theorem Trace.climb (h : Trace a b d g n 3) {s l : ℕ}
    (hl : s+l≤n) (hh : ∀ j, s≤j → j<s+l → g j=1 ∧ a j < a (j+1)) :
    Climb a b s l := by
  have jump (j : ℕ) (hs : s≤j) (ht : j<s+l) : a j+1=a (j+1) ∨ a j+3=a (j+1) := by
    have := h.up j (by omega)
    have := (hh j hs ht).2
    have := h.parity j (by omega)
    omega
  have den (j : ℕ) (hs : s≤j) (ht : j<s+l) : b (j+1) = b j*d j := by
    simpa only [(hh j hs ht).1,one_mul] using (h.den j (by omega)).symm
  have num (j : ℕ) (hs : s≤j) (ht : j<s+l) : a j*d j = b j+a (j+1) := by
    simpa only [(hh j hs ht).1,one_mul] using (h.num j (by omega))
  refine ⟨jump,?_,?_,?_,?_⟩
  · intro j hs ht hy
    exact even_pair (pair_equation h.toPrefix (by omega : j+1<n) (hh _ hs (by omega)).1
      (hh _ (by omega) ht).1) hy (jump _ hs (by omega)) (jump _ (by omega) ht)
      (h.oddD _ (by omega)) (h.oddD _ (by omega))
  · intro j hs ht ha hc
    have hj : j<s+l := by omega
    have hu := num j hs hj
    have hv := num (j+1) (by omega) ht
    rw [← ha] at hu
    change a (j+1)*d (j+1) = b (j+1)+a (j+2) at hv
    rw [← hc, ← ha, den _ hs hj] at hv
    rw [show j+2=j+1+1 by omega,den (j+1) (by omega) ht,den j hs hj]
    exact force3 hu hv
  · intro j hs ht hd
    rw [den _ hs ht]
    exact dvd_mul_of_dvd_left hd _
  · intro j _ ht hb ha
    have hz := Nat.dvd_gcd ha hb
    rw [(h.red j (by omega)).gcd_eq_one] at hz
    omega


variable {s l : ℕ}

theorem Climb.pair (h : Climb a b s l) {j : ℕ} (hs : s<j) (ht : j+1<s+l) :
    ∃ i, s ≤ i ∧ i ≤ j ∧ j ≤ i+1 ∧ i+1 < s+l ∧
      ((a i+1=a (i+1) ∧ a (i+1)+1=a (i+2)) ∨
       (a i+3=a (i+1) ∧ a (i+1)+3=a (i+2))) := by
  by_cases he : a (j+1)%2=0
  · exact ⟨j,by omega,le_rfl,by omega,ht,h.equal j (by omega) ht he⟩
  · have hh := h.jump j (by omega) (by omega)
    refine ⟨j-1,by omega,by omega,by omega,by omega,h.equal (j-1) (by omega) (by omega) ?_⟩
    rw [Nat.sub_add_cancel (by omega)]
    omega

theorem Climb.persist (h : Climb a b s l) {j k : ℕ} (hs : s≤j) (hk : j≤k) (ht : k≤ s+l)
    (hb : 3 ∣ b j) : 3 ∣ b k := by
  induction k, hk using Nat.le_induction with
  | base => assumption
  | succ k hk ih => exact h.stays _ (by omega) (by omega) (ih (by omega))

/-- Once three enters, two rises by one would hit a forbidden multiple. -/
theorem Climb.late (h : Climb a b s l) {j k : ℕ} (hs : s≤k) (hk : k<j)
    (ht : j+1<s+l) (hb : 3 ∣ b k) : a j+3=a (j+1) := by
  obtain ⟨i,hi,hij,hji,hit,hh⟩ := h.pair (by omega : s<j) ht
  rcases hh with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · have hn (t : ℕ) (ht₁ : k≤t) (ht₂ : t≤ s+l) :=
      h.avoid t (by omega) ht₂ (h.persist hs ht₁ ht₂ hb)
    have := hn i (by omega) (by omega)
    have := hn (i+1) (by omega) (by omega)
    have := hn (i+2) (by omega) (by omega)
    omega
  · rcases (show j=i ∨ j=i+1 by omega) with rfl|rfl
    · exact hu
    · exact hv

theorem Climb.constant_run (h : Climb a b s (2*k+4)) :
    ∃ i D, s≤ i ∧ i+k ≤ s+(2*k+4) ∧ (D=1 ∨ D=3) ∧
      ∀ j, i≤j → j< i+k → a j+D=a (j+1) := by
  by_cases hc : ∀ j, s+1 ≤ j → j<s+1+k → a j+1=a (j+1)
  · exact ⟨s+1,1,by omega,by omega,Or.inl rfl,hc⟩
  push Not at hc
  obtain ⟨j,hs,ht,hne⟩ := hc
  obtain ⟨i,hi,hij,hji,hit,hh⟩ := h.pair (by omega : s<j) (by omega : j+1<s+(2*k+4))
  rcases hh with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · rcases (show j=i ∨ j=i+1 by omega) with rfl|rfl
    · contradiction
    · exact False.elim (hne hv)
  · have hb := h.arrive i hi hit hu hv
    refine ⟨s+k+3,3,by omega,by omega,Or.inr rfl,?_⟩
    intro t ht₁ ht₂
    exact h.late (by omega) (by omega) (by omega) hb

/-- Exponentially bounded gain suffices to force k identical positive jumps. -/
theorem Trace.constant_run (h : Trace a b d g n 3)
    (ha : a 0 + 4*period ((2*k+4)*3) ≤ a n) :
    ∃ i D, i+k≤n ∧ (D=1 ∨ D=3) ∧ ∀ j, i≤j → j< i+k → a j+D=a (j+1) := by
  obtain ⟨s,hl,hw⟩ := h.positive_window (by omega : 0 < 2*k+4) (by omega) ha
  obtain ⟨i,D,_,ht,hD,hj⟩ := (h.climb hl hw).constant_run
  exact ⟨i,D,ht.trans hl,hD,hj⟩

theorem hit {A D p : ℕ} (hp : p.Prime) (hl : 3<p) (hd : D=1 ∨ D=3) :
    ∃ j < p, p ∣ A+j*D := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hD : (D:ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => (show D<p by omega).not_ge (Nat.le_of_dvd (by omega) h)
  let w := -(A:ZMod p) / (D:ZMod p)
  refine ⟨w.val, ZMod.val_lt w, (ZMod.natCast_eq_zero_iff _ p).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val]
  unfold w
  rw [div_mul_cancel₀ _ hD, add_neg_cancel]

theorem Trace.prime_gain (h : Trace a b d g n 3) (hp : p.Prime)
    (hl : 3<p) (hb : ∀ j ≤ n, p ∣ b j) :
    a n < a 0 + 4*period ((2*p+4)*3) := by
  by_contra! ha
  obtain ⟨i,D,ht,hD,hj⟩ := h.constant_run ha
  obtain ⟨j,hjp,hdiv⟩ := hit (A := a i) hp hl hD
  have eq (t : ℕ) (ht : t≤p) : a (i+t) = a i+t*D := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [← Nat.add_assoc, ← hj _ (by omega) (by omega), ih (by omega), Nat.succ_mul, Nat.add_assoc]
  rw [← eq j hjp.le] at hdiv
  have ht' : i+j≤n := by omega
  have he := Nat.dvd_gcd hdiv (hb (i+j) ht')
  rw [(h.red _ ht').gcd_eq_one] at he
  exact hp.not_dvd_one he

/-- A gain of this size forces a cancellation carrying one more copy
of the prime than the given initial power. -/
theorem Trace.power_loss (h : Trace a b d g n 3) (hp : p.Prime)
    (hl : 3<p) (hk : 0<k) (hb : p^k ∣ b 0)
    (ha : a 0 + 4*period ((2*p+4)*3) ≤ a n) :
    ∃ j < n, p^(k+1) ∣ g j := by
  by_contra! hn
  have keep (j : ℕ) (hj : j ≤ n) : k ≤ (b j).factorization p := by
    induction j with
    | zero => exact (hp.pow_dvd_iff_le_factorization (h.bpos 0 hj).ne').mp hb
    | succ j ih =>
      apply h.preserve hj hp (.inl (ih (by omega)))
      by_contra! hh
      exact hn j hj ((hp.pow_dvd_iff_le_factorization (h.gpos j hj).ne').mpr hh)
  apply ha.not_gt (h.prime_gain hp hl ?_)
  intro j hj
  have hd := (hp.pow_dvd_iff_le_factorization (h.bpos j hj).ne').mpr (keep j hj)
  exact (dvd_pow_self p hk.ne').trans hd

theorem log_bound (p : ℕ) :
    Real.log ((4 * period ((2*p+4)*3) : ℕ) : ℝ) ≤
      2 * Real.log 4 + 9 * (Real.log 4 + 4) * (2*(p:ℝ)+4) := by
  have hh := log_period ((2*p+4)*3)
  have hp : 0 < period ((2*p+4)*3) := by
    unfold period
    have := Nat.lcmUpto_pos ((2*p+4)*3)
    positivity
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  push_cast at hh ⊢
  linarith

end OddGreedy.Crossing

#print axioms OddGreedy.Crossing.negative_symbol
#print axioms OddGreedy.Crossing.log_period
#print axioms OddGreedy.Crossing.forbidden_turn
#print axioms OddGreedy.Crossing.Trace.ascending
#print axioms OddGreedy.Crossing.Trace.positive_window
#print axioms OddGreedy.Crossing.Climb.constant_run
#print axioms OddGreedy.Crossing.Trace.constant_run
#print axioms OddGreedy.Crossing.Trace.prime_gain
#print axioms OddGreedy.Crossing.Trace.power_loss
#print axioms OddGreedy.Crossing.log_bound

