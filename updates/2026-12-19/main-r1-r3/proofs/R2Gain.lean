import Crossing

/-!
# Aligning the crossing with the two nearest forbidden multiples

For prime p > 3 the first crossing of a suitable multiple of 12 lcm(1,...,p−1)
forces a positive climb from one forbidden multiple of p to the next.
-/

open OddGreedy.Source OddGreedy.Crossing

namespace OddGreedy.Crossing

set_option maxHeartbeats 1200000

variable {u v t x y z f p q k n i j s : ℕ} {a b d g : ℕ → ℕ}

def shortPeriod (p : ℕ) : ℕ := 12 * (p-1).lcmUpto
def shortGain (p : ℕ) : ℕ := shortPeriod p * (p+2)

theorem shortPeriod_prime (hp : p.Prime) (hl : 3 < p) : ¬p ∣ shortPeriod p := by
  unfold shortPeriod
  intro h
  rcases hp.dvd_mul.mp h with h|h
  · rw [show 12=2*2*3 by decide] at h
    rcases hp.dvd_mul.mp h with h|h
    · rcases hp.dvd_mul.mp h with h|h <;> have := Nat.le_of_dvd (by decide : 0<2) h <;> omega
    · have := Nat.le_of_dvd (by decide : 0<3) h
      omega
  · have hm := Nat.mem_primeFactors.mpr ⟨hp,h,(Nat.lcmUpto_pos (p-1)).ne'⟩
    rw [Nat.primeFactors_lcmUpto,Nat.mem_primesLE] at hm
    omega

theorem short_target (A : ℕ) (hp : p.Prime) (hl : 3 < p) :
    ∃ x s : ℕ, shortPeriod p ∣ x ∧ A + 3*p ≤ x ∧ x ≤ A + shortGain p ∧
      p ∣ x+s ∧ ((p%3 = 2 ∧ s=1) ∨ (p%3 = 1 ∧ s=2)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let M := shortPeriod p
  have hMp : 3*p ≤ M := by
    have hh := Nat.le_of_dvd (Nat.lcmUpto_pos (p-1))
      (divides_lcm (show 0<p-1 by omega) (le_refl (p-1)))
    unfold M shortPeriod
    omega
  have hM : (M:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact shortPeriod_prime hp hl
  have h3 : ¬ 3 ∣ p := fun hd => by
    have := (Nat.dvd_prime hp).mp hd
    omega
  let r := 3-p%3
  let w := -((M:ZMod p)*(↑(A/M)+2)+(r:ZMod p)) / (M:ZMod p)
  let X := M*(A/M+2+w.val)
  have hh : X = M*(A/M) + 2*M + M*w.val := by unfold X; ring
  have hw : M*w.val ≤ M*p := Nat.mul_le_mul_left _ (ZMod.val_lt w).le
  have hd := Nat.mod_add_div A M
  have hr := Nat.mod_lt A (by omega : 0<M)
  refine ⟨X,r,dvd_mul_right _ _,by omega,?_,?_,by unfold r; omega⟩
  · change X ≤ A + M*(p+2)
    rw [mul_add,show M*2=2*M by ring]
    omega
  · apply (ZMod.natCast_eq_zero_iff _ p).mp
    unfold X
    push_cast
    rw [ZMod.natCast_zmod_val,mul_add,mul_comm _ w]
    unfold w
    rw [div_mul_cancel₀ _ hM]
    ring


theorem Trace.consecutive (h : Trace a b d g n 3) (hi : i < n) :
    (a i).Coprime (a (i+1)) := by
  let m := Nat.gcd (a i) (a (i+1))
  have hm : m ∣ a i := Nat.gcd_dvd_left _ _
  have hn : m ∣ a (i+1) := Nat.gcd_dvd_right _ _
  have hb : m ∣ b i := by
    apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hn (g i))).mpr
    rw [← h.num i hi]
    exact dvd_mul_of_dvd_left hm _
  have hh := Nat.dvd_gcd hm hb
  rw [(h.red _ hi.le).gcd_eq_one] at hh
  exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one hh)

/-- Only one factor of the common multiple is needed, since the distance
t and the preceding drop u are automatically coprime. -/
theorem short_forbidden {D : ℕ} (hx : shortPeriod p ∣ x)
    (he : y+t=x) (ht : 0<t) (ht' : t<p)
    (hu : 0<u) (hu' : u<p) (hv : v=1 ∨ v=3)
    (hco : y.Coprime (y+u)) (hd : y ∣ u*D^2+v) : False := by
  have h₁ : t ∣ (p-1).lcmUpto := divides_lcm ht (by omega)
  have h₂ : u ∣ (p-1).lcmUpto := divides_lcm hu (by omega)
  have htx : t ∣ x := (dvd_mul_of_dvd_right h₁ 12).trans hx
  have hty : t ∣ y := (Nat.dvd_add_iff_left (dvd_refl t)).mpr (he ▸ htx)
  rw [Nat.add_comm y u, Nat.coprime_add_self_right] at hco
  have htu := Nat.Coprime.of_dvd_left hty hco
  have hh : t * (4*(u*v)) ∣ x := by
    apply dvd_trans _ hx
    rw [show t*(4*(u*v)) = (4*v)*(t*u) by ring]
    have hxv : 4*v ∣ 12 := by rcases hv with rfl|rfl <;> decide
    exact Nat.mul_dvd_mul hxv (htu.mul_dvd_of_dvd_of_dvd h₁ h₂)
  obtain ⟨k,hk⟩ := hh
  rw [mul_assoc] at hk
  have hw := Nat.mul_pos hu (show 0<v by omega)
  have htq : 0 < 4*(u*v)*k := by
    by_contra! hn
    rw [show 4*(u*v)*k = 0 by omega, mul_zero] at hk
    omega
  let N := 4*(u*v)*k-1
  have hn : N+1=4*(u*v)*k := by unfold N; omega
  have hy : y=t*N := by
    rw [← hn, Nat.mul_add, mul_one] at hk
    omega
  have hdn : N ∣ u*D^2+v := (dvd_mul_left N t).trans (hy ▸ hd)
  have hz := (ZMod.natCast_eq_zero_iff _ N).mpr hdn
  push_cast at hz
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one (negative_symbol hw ⟨k,hn⟩)
  refine ⟨(u:ZMod N)*D,?_⟩
  push_cast
  linear_combination -(u:ZMod N) * hz

theorem short_back {D E : ℕ} (hx : shortPeriod p ∣ x) (hy : x < y+p)
    (hz' : z < x) (hy' : y < x) (hf : f = y+1 ∨ f=y+3)
    (hne : z ≠ y) (he : z*D^2+f = y*(D+E)) (hco : z.Coprime y) : z < y := by
  by_contra! h
  have hd : y ∣ (z-y)*D^2+(f-y) := by
    have eq : z*D^2+f = y*(D^2+1)+((z-y)*D^2+(f-y)) := by
      rw [Nat.sub_mul, mul_add, mul_one]
      have := Nat.mul_le_mul_right (D^2) h
      omega
    rw [eq] at he
    exact (Nat.dvd_add_iff_right (dvd_mul_right y (D^2+1))).mpr ⟨_,he⟩
  apply short_forbidden (D := D) (t := x-y) (y := y) (u := z-y) (v := f-y) hx
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ hd
  rw [Nat.add_sub_of_le h]
  exact hco.symm


theorem Trace.short_ascent (h : Trace a b d g n 3)
    (hx : shortPeriod p ∣ x) (hxt : 3*p ≤ x) (hb : ∀ j<n, a j<x) (he : x≤a n)
    (_hs : s<n) (hl : ∀ j, s<j → j≤n → x < a j + p) :
    ∀ j, s ≤ j → j < n → g j=1 ∧ a j < a (j+1) := by
  have one (i : ℕ) (h₁ : s≤ i) (h₂ : i<n) : g i = 1 := by
    have := hl (i+1) (by omega) (by omega)
    have := Nat.odd_iff.mp (h.oddG i h₂)
    have := h.gap i h₂
    have := hb i h₂
    by_contra hne
    have := Nat.mul_le_mul_right (a (i+1)) (show 3≤g i by omega)
    omega
  intro j hsj hj
  refine ⟨one j hsj hj,?_⟩
  have last : a (n-1) < a n := (hb (n-1) (by omega)).trans_le he
  have hj₀ : j ≤ n-1 := by omega
  induction hj₀ using Nat.decreasingInduction with
  | self => simpa [Nat.sub_add_cancel (show 1≤n by omega)] using last
  | of_succ j h' ih =>
    have hh := h.parity j (by omega)
    have hu := h.up (j+1) (by omega)
    have hh' := h.parity (j+1) (by omega)
    have step := ih (by omega) (by omega)
    change a (j+1)<a (j+2) at step
    change a (j+2)≤a (j+1)+3 at hu
    change (a (j+1)+a (j+2))%2=1 at hh'
    exact short_back hx (hl (j+1) (by omega) (by omega)) (hb _ (by omega))
      (hb _ (by omega)) (by omega) (by omega)
      (pair_equation h.toPrefix (by omega : j+1<n) (one _ hsj (by omega))
        (one _ (by omega) (by omega))) (h.consecutive (by omega))

/-- The exceptional positive jumps at the ends are removed by an
even first output and the terminal crossing of a multiple of three. -/
theorem Climb.threes {l : ℕ} (c : Climb a b s l) (hl : 2 ≤ l)
    (ht : a s + 3 = a (s+1)) (hev : a (s+1)%2=0)
    (hx : 3 ∣ x) (hb : ∀ j<s+l, a j<x) (he : x ≤ a (s+l)) :
    ∀ j, s≤j → j<s+l → a j+3=a (j+1) := by
  have hv : a (s+1)+3=a (s+2) := by
    have := c.equal s le_rfl (by omega) hev
    omega
  have harr := c.arrive s le_rfl (by omega) ht hv
  have hn (r : ℕ) (hr : s+2≤r) (hr' : r≤ s+l) :=
    c.avoid _ (by omega) hr' (c.persist (by omega) hr hr' harr)
  intro j hj hj'
  induction j, hj using Nat.le_induction with
  | base => exact ht
  | succ j hsj ih =>
    have prev := ih (by omega)
    by_cases hjs : j=s
    · subst j
      exact hv
    rcases c.jump (j+1) (by omega) hj' with hh|hh
    · exfalso
      have hj₁ : s+2≤j+1 := by omega
      have hn₁ := hn (j+1) hj₁ (by omega)
      have hn₂ := hn (j+1+1) (by omega) (by omega)
      have hj₂ : j+1+1<s+l := by
        by_contra! hc
        have he' : x ≤ a (j+1+1) := by rwa [show j+1+1=s+l by omega]
        have := hb (j+1) hj'
        omega
      have hev' : a (j+1)%2≠0 := by
        intro hv'
        have hr := c.equal j hsj hj' hv'
        change a (j+1)+1=a (j+2) at hh
        omega
      have hr := c.equal (j+1) (by omega) hj₂ (by omega)
      have hn₃ := hn (j+1+2) (by omega) (by omega)
      omega
    · exact hh

theorem Trace.no_aligned (h : Trace a b d g n 3)
    (hp : p.Prime) (hl : 3<p) (hb : ∀ j≤n, p ∣ b j)
    (hx : shortPeriod p ∣ x) (hstart : a 0 + 3*p≤x)
    (hprior : ∀ j<n, a j < x) (he : x≤a n)
    {r : ℕ} (hd : p ∣ x+r) (hr : (p%3=2 ∧ r=1) ∨ (p%3=1 ∧ r=2)) : False := by
  have no (j : ℕ) (hj : j ≤ n) : ¬p ∣ a j := by
    intro hh
    have ht := Nat.dvd_gcd hh (hb j hj)
    rw [(h.red j hj).gcd_eq_one] at ht
    exact hp.not_dvd_one ht
  have h₁₂ : 12 ∣ x := (dvd_mul_right _ _).trans hx
  have hpar := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  let F := x+r-p
  have hF : F+p=x+r := by unfold F; omega
  have hF' : p ∣ F := (Nat.dvd_add_iff_left (dvd_refl p)).mpr (hF ▸ hd)
  have hinit : a 0<F := by omega
  let i := Nat.findGreatest (fun j => a j < F) n
  have hi : i≤n := Nat.findGreatest_le n
  have hi₀ : a i < F := Nat.findGreatest_spec (P := fun j => a j<F) (Nat.zero_le n) hinit
  have hi' : i<n := by
    by_contra! hh
    rw [show i=n by omega] at hi₀
    omega
  have hh (j : ℕ) (hj : i<j) (hj' : j≤n) : F < a j := by
    have h1 : ¬a j<F := Nat.findGreatest_is_greatest (P := fun j => a j<F) (n := n) (k := j) hj hj'
    have h2 : a j ≠ F := fun hf => no j hj' (hf ▸ hF')
    omega
  have ht := h.short_ascent hx (by omega) hprior he hi'
    (fun j hj hj' => by have := hh j hj hj'; omega)
  have hj := hh (i+1) (by omega) hi'
  have hu := h.up i hi'
  have hodd := h.parity i hi'
  have hn3 : ¬3 ∣ a i := by
    intro hd'
    have hh' : 3 ∣ a (i+1) := by omega
    have hbad := Nat.dvd_gcd hd' hh'
    rw [(h.consecutive hi').gcd_eq_one] at hbad
    omega
  have hstep : a i+3=a (i+1) := by omega
  have hsev : a (i+1)%2=0 := by omega
  have hlong : i+2≤n := by
    by_contra! hbad
    rw [show n=i+1 by omega] at he
    omega
  let l := n-i
  have hiℓ : i+l=n := by unfold l; omega
  have c := h.climb hiℓ.le (by rw [hiℓ]; exact ht)
  have jumps := c.threes (by omega) hstep hsev (x := x) (by omega)
    (by rw [hiℓ]; exact hprior) (by rw [hiℓ]; exact he)
  have eq (j : ℕ) (hj : i+1≤j) (hj' : j≤n) : a j%3=a (i+1)%3 := by
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      have := jumps j (by omega) (by omega)
      have := ih (by omega)
      omega
  have ht₁ := eq n (by omega) le_rfl
  have ht₂ : a n ≤ x+2 := by
    have := hprior (n-1) (by omega)
    have hu' := h.up (n-1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at hu'
    omega
  have hr' : a n=x+r := by omega
  exact no n le_rfl (hr' ▸ hd)


theorem Trace.short_gain (h : Trace a b d g n 3) (hp : p.Prime)
    (hl : 3<p) (hb : ∀ j ≤ n, p ∣ b j) : a n < a 0 + shortGain p := by
  by_contra! ha
  obtain ⟨x,r,hx,hstart,hh,hd,hr⟩ := short_target (a 0) hp hl
  have hex : ∃ j, x ≤ a j := ⟨n,by omega⟩
  let N := Nat.find hex
  have he : x ≤ a N := Nat.find_spec hex
  have ht : N≤n := Nat.find_min' hex (by omega)
  have h₀ : Trace a b d g N 3 :=
    ⟨h.toPrefix.take ht,fun i hi => h.up i (by omega),fun i hi => h.oddD i (by omega),
      fun i hi => h.oddG i (by omega),fun i hi => h.parity i (by omega)⟩
  exact h₀.no_aligned hp hl (fun i hi => hb i (by omega)) hx hstart
    (fun j hj => lt_of_not_ge (Nat.find_min hex hj)) he hd hr

theorem Trace.short_loss (h : Trace a b d g n 3) (hp : p.Prime)
    (hl : 3<p) (hk : 0<k) (hb : p^k ∣ b 0)
    (ha : a 0 + shortGain p ≤ a n) :
    ∃ j < n, p^(k+1) ∣ g j := by
  by_contra! hn
  have keep (j : ℕ) (hj : j ≤ n) : k ≤ (b j).factorization p := by
    induction j with
    | zero => exact (hp.pow_dvd_iff_le_factorization (h.bpos 0 hj).ne').mp hb
    | succ j ih =>
      apply h.preserve hj hp (.inl (ih (by omega)))
      by_contra! hh
      exact hn j hj ((hp.pow_dvd_iff_le_factorization (h.gpos j hj).ne').mpr hh)
  apply ha.not_gt (h.short_gain hp hl ?_)
  intro j hj
  have hd := (hp.pow_dvd_iff_le_factorization (h.bpos j hj).ne').mpr (keep j hj)
  exact (dvd_pow_self p hk.ne').trans hd

theorem log_shortGain (p : ℕ) :
    Real.log (shortGain p) = Real.log 12 + Chebyshev.psi ((p-1:ℕ):ℝ)
      + Real.log ((p:ℝ)+2) := by
  have := Nat.lcmUpto_pos (p-1)
  unfold shortGain shortPeriod
  rw [Chebyshev.psi_eq_log_lcmUpto]
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]

end OddGreedy.Crossing

#print axioms OddGreedy.Crossing.short_target
#print axioms OddGreedy.Crossing.short_forbidden
#print axioms OddGreedy.Crossing.Trace.short_ascent
#print axioms OddGreedy.Crossing.Climb.threes
#print axioms OddGreedy.Crossing.Trace.no_aligned
#print axioms OddGreedy.Crossing.Trace.short_gain
#print axioms OddGreedy.Crossing.Trace.short_loss
#print axioms OddGreedy.Crossing.log_shortGain
