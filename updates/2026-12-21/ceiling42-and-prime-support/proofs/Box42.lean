import Wide

/-!
# Sieve through numerator 42

The proof follows the trace argument of `Wide`. Both endpoints of an edge and
the cancellations still fit in six bits each. There are 1081 initial edges,
so each odd cancellation gets an eleven-bit index in the lookup table.
All subsequent layers use the original `Sieve.check` without alteration.
-/
namespace OddGreedy.Box42
open Forced Sieve

lemma factor {g d : ℕ} (hg : g < 42) (ho : Odd g) (hd : g ∣ d*d) :
    root g ∣ d ∧ root g * root g = g * (root g * root g / g) := by
  have test : every (fun g => g%2 == 0 ||
      (root g * root g == g * (root g * root g / g) && g % root g == 0 &&
       every (fun d => d*d%g != 0 || d%root g == 0) g)) 42 = true := by decide +kernel
  have ht := every_iff.mp test g hg
  simp only [Nat.odd_iff.mp ho, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    one_ne_zero, false_or, every_iff, bne_iff_ne] at ht
  refine ⟨Nat.dvd_of_mod_eq_zero ?_,ht.1.1⟩
  have he := ht.2 (d%g) (Nat.mod_lt _ ho.pos)
  rw [← Nat.mul_mod, Nat.mod_eq_zero_of_dvd hd,
    Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero ht.1.2)] at he
  exact he.resolve_left (not_not.mpr rfl)

structure Trace (u v d q : ℕ → ℕ) : Prop where
  lo : ∀ i, 2 ≤ u i
  hi : ∀ i, u i ≤ 42
  step : ∀ i, Step (u i) (v i) (u (i+1)) (v (i+1)) (d i) (q i)

variable {u v d q : ℕ → ℕ}

lemma Trace.bounds (t : Trace u v d q) (i : ℕ) :
    q i < u i ∧ q i < 42 ∧ (u i + u (i+1))%2 = 1 := by
  have h := t.step i
  have := h.gap
  have := Nat.mul_le_mul_left (q i) (t.lo (i+1))
  have := t.hi i
  have he := congrArg (· % 2) h.eq
  rw [Nat.add_mod,Nat.mul_mod,Nat.odd_iff.mp h.on',Nat.odd_iff.mp h.ob,
    Nat.mul_mod (q i),Nat.odd_iff.mp h.odd.1] at he
  omega

lemma Trace.poly (t : Trace u v d q) (i : ℕ) :
    ∃ k : ℕ, Odd k ∧ u i * root (q i) * k = v i + q i * u (i+1) ∧
      u i * weight (q i) * k * k = v (i+1) + u (i+1) * root (q i) * k := by
  have h := t.step i
  have he : u i * (d i * d i) = q i * (v (i+1) + u (i+1)*d i) := by
    rw [← mul_assoc,h.eq,add_mul,h.eq',mul_add,mul_assoc]
  have hd : q i ∣ d i * d i :=
    (Nat.coprime_mul_iff_right.mp h.reduced).1.symm.dvd_of_dvd_mul_left ⟨_,he⟩
  obtain ⟨⟨k,hk⟩,hr⟩ := factor (t.bounds i).2.1 h.odd.1 hd
  have ho := h.on'
  rw [hk] at ho he
  refine ⟨k,ho.of_dvd_nat (dvd_mul_left _ _),by rw [mul_assoc,← hk,h.eq],?_⟩
  apply Nat.mul_left_cancel h.odd.1.pos
  rw [mul_assoc (u (i+1)),← he]
  unfold weight
  calc
    _ = u i * (q i * (root (q i) * root (q i) / q i)) * k * k := by ring
    _ = _ := by rw [← hr]; ring

lemma Trace.digits (t : Trace u v d q) (i n : ℕ) :
    let w := window u q i (n+1)
    headA w = u i ∧ headG w = q i ∧ headC w = u (i+1) ∧
    w / 4096 = window u q (i+1) n ∧ w % 4096 = u i + 64*q i := by
  have := t.hi i
  have := (t.bounds i).2.1
  have := t.hi (i+1)
  dsimp only [headA,headG,headC,window]
  cases n <;> simp only [window] <;> omega

lemma Trace.pair (t : Trace u v d q) (i n : ℕ) :
    pairBad (window u q i (n+2)) ≠ true := by
  have h := t.digits i (n+1)
  have f := t.digits (i+1) n
  obtain ⟨k,ok,_,he⟩ := t.poly i
  have s := t.step (i+1)
  let c := u (i+1)
  let A := u i * weight (q i)
  let E := q (i+1) * u (i+2)
  have dv : 2*c ∣ A*k*k+E := by
    have eq : A*k*k+E = (d (i+1)+root (q i)*k)*c := by
      unfold A E c
      rw [he, add_mul,mul_comm (d _),s.eq]
      ring
    rw [eq]
    have hk : Odd (root (q i) * k) := by
      have hr := (t.step i).odd.1
      have ht : Odd (root (q i)) := by
        apply hr.of_dvd_nat
        have : ∀ g : Fin 42, root g.val ∣ g.val := by decide +kernel
        exact this ⟨_,(t.bounds i).2.1⟩
      exact ht.mul ok
    exact Nat.mul_dvd_mul (s.on'.add_odd hk).two_dvd dvd_rfl
  intro bad
  simp only [pairBad,h.1,h.2.1,h.2.2.1,h.2.2.2.1,f.2.1,f.2.2.1,every_iff,bne_iff_ne] at bad
  obtain ⟨j,rfl⟩ := ok
  have hj : 2*(j%c)+1 ≡ 2*j+1 [MOD 2*c] :=
    ((Nat.mod_modEq j c).mul_left' 2).add_right _
  have hm := (((hj.mul_left A).mul hj).add_right E)
  exact bad _ (Nat.mod_lt j (show 0 < c from lt_of_lt_of_le (by decide) (t.lo _)))
    (Eq.trans hm (Nat.mod_eq_zero_of_dvd dv))

lemma Trace.image (t : Trace u v d q) (i n : ℕ) {m S : ℕ}
    (hm : 0 < m) (hs : S.testBit (v i % m) = true) :
    (unionBits (imageBit m (window u q i (n+1)) S) (period m)).testBit (v (i+1) % m) = true := by
  obtain ⟨k,⟨j,rfl⟩,hi,ho⟩ := t.poly i
  have h := t.digits i n
  obtain ⟨z,hz,hj⟩ := cover hm j
  have hx := residue hm ((hj.mul_left (u i * root (q i))).trans (congrArg (· % m) hi))
    (Nat.ModEq.refl (q i * u (i+1)))
  have hy := residue hm (((hj.mul_left (u i * weight (q i))).mul hj).trans (congrArg (· % m) ho))
    (hj.mul_left (u (i+1)*root (q i)))
  have hcop : (2*u (i+1)).Coprime (v (i+1)) :=
    Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_two_left.mpr (t.step i).odd.2,(t.step i).ce⟩
  have hc : Nat.gcd (v (i+1)%m) ((2*u (i+1)).gcd m) = 1 := by
    rw [((Nat.mod_modEq _ m).of_dvd (Nat.gcd_dvd_right _ _)).gcd_eq]
    exact hcop.symm.of_dvd_right (Nat.gcd_dvd_left _ _)
  apply union_mem hz
  simp only [imageBit,h.1,h.2.1,h.2.2.1,hx,hy,hs,hc,beq_self_eq_true,Bool.and_self,
    if_true,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_self]

lemma Trace.survives (t : Trace u v d q) (i n : ℕ) {m S : ℕ}
    (hm : 0 < m) (hs : S.testBit (v i % m) = true) :
    run m (window u q i n) S n ≠ 0 := by
  induction n generalizing i S with
  | zero => intro e; rw [run] at e; simp [e] at hs
  | succ n ih =>
    rw [run,(t.digits i n).2.2.2.1]
    exact ih (i+1) (t.image i n hm hs)

theorem Trace.sound (t : Trace u v d q) (m i n : ℕ) :
    blocked m (window u q i (n+2)) (n+2) ≠ true := by
  unfold blocked
  split
  · exact t.pair i n
  intro eq
  simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at eq
  obtain ⟨hp,h⟩ := eq
  apply t.survives i _ (Nat.pos_of_ne_zero hp) _ h
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (Nat.mod_lt _ (Nat.pos_of_ne_zero hp))

def beginCheck (G : Graph) (start lookup : ℕ → ℕ) : Bool :=
  every (fun a => every (fun c => c < 2 ||
    every (fun g => g%2 == 0 || 2*a ≤ g*c || (a+c)%2 == 0 || a.gcd (g*c) != 1 ||
      put G (start a) (start c) (lookup (64*a + c) >>> (11*(g/2)) % 2048)
        (a+64*g+4096*c)) (2*a/c+1)) 43) 43

variable {G H : Graph} {P : Plan} {n : ℕ}

lemma Trace.beginFits (t : Trace u v d q) {start lookup : ℕ → ℕ}
    (h : beginCheck G start lookup = true) : fits u q 0 G := by
  let f := fun i => lookup (64*u i + u (i+1)) >>> (11*(q i/2)) % 2048
  have he (i) : f i < G.size ∧ inside (start (u i)) (f i) ∧
      G.adj (f i) = start (u (i+1)) ∧ G.code (f i) = window u q i 1 := by
    have s := t.step i
    have hk := every_iff.mp (every_iff.mp h (u i) (Nat.lt_succ_of_le (t.hi _)))
      (u (i+1)) (Nat.lt_succ_of_le (t.hi _))
    rw [Bool.or_eq_true,decide_eq_true_eq] at hk
    have hg : q i < 2*u i/u (i+1)+1 :=
      Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by have := t.lo (i+1); omega)).mpr s.gap.le)
    have hl := every_iff.mp (hk.resolve_left (not_lt.mpr (t.lo _))) _ hg
    simp only [Bool.or_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at hl
    exact put_ok (hl.resolve_left (by
      have := Nat.odd_iff.mp s.odd.1
      have := s.gap
      have := (t.bounds i).2.2
      have := s.reduced.gcd_eq_one
      omega))
  refine ⟨f,0,fun i _ => ⟨(he i).1,?_,(he i).2.2.2⟩⟩
  rw [(he i).2.2.1]
  exact (he (i+1)).2.1

lemma Trace.refineFits (t : Trace u v d q) (h : fits u q n G)
    (hv : valid G H P n = true) : fits u q (n+1) H := by
  classical
  obtain ⟨f,N,hf⟩ := h
  let r i := P.rank (f i)
  let g i := P.dest (f i) (f (i+1))
  have step (i) (hi : N ≤ i) : r (i+1) < r i ∨
      r (i+1) = r i ∧ put H (P.span (f i)) (P.span (f (i+1))) (g i)
        (window u q i (n+2)) = true := by
    have ch := every_iff.mp hv _ (hf i hi).1
    unfold check at ch
    have hp := interval_ok ch (hf i hi).2.1
    have ew : G.code (f i) % 4096 + 4096 * G.code (f (i+1)) = window u q i (n+2) := by
      rw [(hf i hi).2.2,(hf (i+1) (by omega)).2.2,(t.digits i n).2.2.2.2]
      rfl
    dsimp only at hp
    rw [ew,Bool.or_eq_true] at hp
    have hk := hp.resolve_right (t.sound _ _ _)
    simpa only [Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,beq_iff_eq] using hk
  have hex : ∃ z, ∃ i ≥ N, r i = z := ⟨_,N,le_rfl,rfl⟩
  obtain ⟨J,hJ,he⟩ := Nat.find_spec hex
  have hold (i) (hi : J ≤ i) : r i = Nat.find hex := by
    induction i, hi using Nat.le_induction with
    | base => exact he
    | succ i hi ih =>
      have hl := Nat.find_min' hex (show ∃ j ≥ N, r j = r (i+1) from ⟨i+1,by omega,rfl⟩)
      rcases step i (by omega) with hh|hh
      · omega
      exact hh.1.trans ih
  have hg (i) (hi : J ≤ i) := put_ok ((step i (by omega)).resolve_left
    (by rw [hold i hi,hold (i+1) (by omega)]; omega)).2
  refine ⟨g,J,fun i hi => ⟨(hg i hi).1,?_,(hg i hi).2.2.2⟩⟩
  rw [(hg i hi).2.2.1]
  exact (hg (i+1) (by omega)).2.1

/-- Keep the indices of the earlier three cycles. -/
def cycle (r i : ℕ) : ℕ :=
  if r = 3 then [23,24,25,36,23,30,37,30][i%8]!
  else if r = 4 then [24,35,36,37,40,27,32,37][i%8]!
  else Wide.cycle r i

def peak (r : ℕ) : ℕ := if r = 0 then 16 else if r < 3 then 34 else if r = 3 then 37 else 40

theorem old {r : ℕ} (h : r < 3) : cycle r = Wide.cycle r := by
  funext i
  simp [cycle, show r ≠ 3 by omega, show r ≠ 4 by omega]

theorem phase (r i j : ℕ) : cycle r (8*i+j) = cycle r j := by
  unfold cycle
  rw [Wide.phase,show (8*i+j)%8 = j%8 by omega]

theorem mod_eight (r i : ℕ) : cycle r (i%8) = cycle r i := by
  unfold cycle
  rw [Wide.mod_eight,Nat.mod_mod]

theorem properties (r : ℕ) (hr : r < 5) :
    PowerTest.Word (cycle r) ∧ (∀ i, cycle r i ≤ peak r) ∧ ∃ i, cycle r i = peak r := by
  have h : ∀ r : Fin 5, (∀ i : Fin 8, 0 < cycle r i ∧
      cycle r (i.val+1) < 2 * cycle r i ∧ cycle r i ≤ peak r) ∧
      ∃ i : Fin 8, cycle r i = peak r := by decide +kernel
  have he (i : ℕ) : 0 < cycle r i ∧ cycle r (i+1) < 2*cycle r i ∧ cycle r i ≤ peak r := by
    have hh := (h ⟨r,hr⟩).1 ⟨i%8,by omega⟩
    change 0 < cycle r (i%8) ∧ cycle r (i%8+1) < 2*cycle r (i%8) ∧ cycle r (i%8) ≤ peak r at hh
    rwa [mod_eight,← mod_eight r (i%8+1),show (i%8+1)%8 = (i+1)%8 by omega,mod_eight] at hh
  obtain ⟨i,hi⟩ := (h ⟨r,hr⟩).2
  exact ⟨⟨fun i => (he i).1,fun i => (he i).2.1⟩,fun i => (he i).2.2,i,hi⟩

def terminal (G : Graph) (tag : ℕ → ℕ) :=
  every (fun i => tag i / 8 < 5 && headA (G.code i) == cycle (tag i / 8) (tag i % 8) &&
    headG (G.code i) == 1 && interval (G.adj i) (fun j =>
      tag j / 8 == tag i / 8 && tag j % 8 == (tag i + 1) % 8)) G.size

theorem Trace.finish (t : Trace u v d q) (h : fits u q n G)
    {tag : ℕ → ℕ} (hc : terminal G tag = true) :
    ∃ s r, r < 5 ∧ ∀ i, u (s+i) = cycle r i ∧ q (s+i) = 1 := by
  obtain ⟨f,N,hf⟩ := h
  let z i := tag (f (N+i))
  have hs (i) : z i / 8 < 5 ∧ u (N+i) = cycle (z i/8) (z i%8) ∧ q (N+i) = 1 ∧
      z (i+1)/8 = z i/8 ∧ z (i+1)%8 = (z i+1)%8 := by
    obtain ⟨hi,hj,he⟩ := hf (N+i) (by omega)
    have ht := every_iff.mp hc _ hi
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,he,
      (t.digits (N+i) n).1,(t.digits (N+i) n).2.1] at ht
    have hh := interval_ok ht.2 hj
    simp only [Bool.and_eq_true,beq_iff_eq,Nat.add_assoc] at hh
    exact ⟨ht.1.1.1,ht.1.1.2,ht.1.2,hh⟩
  have hp (i) : z i / 8 = z 0 / 8 ∧ z i % 8 = (z 0 + i) % 8 := by
    induction i with
    | zero => exact ⟨rfl,rfl⟩
    | succ i ih =>
      have := (hs i).2.2.2
      omega
  let k := 8-z 0%8
  refine ⟨N+k,z 0/8,(hs 0).1,fun i => ?_⟩
  rw [Nat.add_assoc]
  obtain ⟨_,ha,hq,_⟩ := hs (k+i)
  rw [ha,(hp _).1,(hp _).2,show (z 0+(k+i))%8 = i%8 by unfold k; omega,mod_eight]
  exact ⟨rfl,hq⟩

end OddGreedy.Box42
