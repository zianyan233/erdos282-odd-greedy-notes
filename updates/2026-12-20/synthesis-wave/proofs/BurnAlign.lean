import BurnConclusion

/-!
# Prescribing the class of a long progression of rich numerators

Choose a crossing level X in a recurring rich interval, with X a
multiple of the ascent period and of three. Just before the crossing
the only candidates are X-1 and X-2. The old prime p rules out the
candidate of our choice.
-/

open Finset OddAudit OddSynthesis
namespace OddGreedy.Burn
variable {a b d g : ℕ → ℕ} {Y k L p c r l m u v X : ℕ}

/-- Rich intervals at multiples of a given positive integer, aligned
with a prescribed class modulo an additional sufficiently large prime. -/
theorem targets (R W Y k : ℕ) (hr : 0 < R) :
    ∃ D > 0, ∀ p, p.Prime → D < p → ∀ A c, c ≤ A →
      ∃ X, A < X ∧ X ≤ A+D*(p+1) ∧ R ∣ X ∧ p ∣ X-c ∧
        ∀ x, x < X → X ≤ x+W → Rich x Y k := by
  obtain ⟨z,hz,rich⟩ := rich_interval (k+Y) (W+R) 0
  let Q := ∏ j ∈ range (W+R), (z+j)
  let P := R*Q
  have qp : 0 < Q := prod_pos fun _ _ => by omega
  have pos : 0 < P := Nat.mul_pos hr qp
  let X₀ := ((z+W)/R+1)*R
  have bx : z+W < X₀ ∧ X₀ ≤ z+W+R := by
    have : X₀ = R*((z+W)/R)+R := by unfold X₀; ring
    have := Nat.mod_add_div (z+W) R
    have := Nat.mod_lt (z+W) hr
    omega
  refine ⟨X₀+P,by omega,?_⟩
  intro p pp big A c ca
  have cop : p.Coprime P := pp.coprime_iff_not_dvd.mpr fun dv =>
    (show P < p by omega).not_ge (Nat.le_of_dvd pos dv)
  let B := X₀ + (A/P+1)*P
  have b : A < B ∧ B ≤ A+X₀+P := by
    have : B = X₀ + P*(A/P)+P := by unfold B; ring
    have := Nat.mod_add_div A P
    have := Nat.mod_lt A pos
    omega
  obtain ⟨i,lt,dv⟩ := translate pp cop (B-c)
  let X := B+i*P
  have equ : X = X₀+(A/P+1+i)*P := by unfold X B; ring
  refine ⟨X,by unfold X; omega,?_,?_,?_,?_⟩
  · have := Nat.mul_le_mul_right P lt
    rw [Nat.succ_mul] at this
    rw [Nat.mul_succ,add_mul,mul_comm P p]
    unfold X
    omega
  · rw [equ]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right (dvd_mul_right R Q) _)
  · rwa [show X-c = B-c+i*P by unfold X; omega]
  intro x small large
  let j := x-(A/P+1+i)*P-z
  have jl : j < W+R := by unfold j; omega
  have ex : x = z+j+(A/P+1+i)*P := by unfold j; omega
  have dp : z+j ∣ P :=
    dvd_mul_of_dvd_right (dvd_prod_of_mem (fun j => z+j) (mem_range.mpr jl)) R
  have dx : z+j ∣ x := by
    calc
      z+j ∣ z+j+(A/P+1+i)*P := dvd_add (dvd_refl _) (dvd_mul_of_dvd_right dp _)
      _ = x := ex.symm
  apply rich_of_many
  apply (rich j jl).trans
  apply card_le_card
  intro q hq
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
    (Nat.dvd_of_mem_primeFactors hq).trans dx,by omega⟩

/-- Last L steps on a first crossing from the specified starting point. -/
theorem last_positive (h : Trace a b d g) (rise : ∀ j, a (j+1) ≤ a j+3)
    (uv : u ≤ v) (large : a u + 9*L < X) (reach : X ≤ a v)
    (div : Crossing.period (L*3) ∣ X) (hl : 0 < L) :
    ∃ t, u+L ≤ t ∧ t ≤ v ∧ X ≤ a t ∧ (∀ j, u ≤ j → j < t → a j < X) ∧
      ∀ j, t-L ≤ j → j < t → g j=1 ∧ a j < a (j+1) := by
  have hit : ∃ t, u ≤ t ∧ X ≤ a t := ⟨v,uv,reach⟩
  let t := Nat.find hit
  have ut : u ≤ t ∧ X ≤ a t := Nat.find_spec hit
  have tv : t ≤ v := Nat.find_min' hit ⟨uv,reach⟩
  have prior (j) (hj : u ≤ j) (hj' : j < t) : a j < X :=
    lt_of_not_ge fun e => Nat.find_min hit hj' ⟨hj,e⟩
  have span := walk (n := u) (fun j _ => rise j) le_rfl ut.1
  have ht : u+L ≤ t := by omega
  have up := (shifted h rise u (t-u)).ascending hl (by decide) (by omega) div
    (by omega) (fun j hj => prior _ (by omega) (by omega))
    (by simpa only [Nat.add_sub_of_le ut.1] using ut.2)
  refine ⟨t,ht,tv,ut.2,prior,?_⟩
  intro j hj hj'
  have := up (j-u) (by omega) (by omega)
  simpa only [← Nat.add_assoc,Nat.add_sub_of_le (show u ≤ j by omega)] using this

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem aligned (Y k r : ℕ) :
    ∃ D ≥ 300, ∀ {a b d g : ℕ → ℕ} {l m p u v c : ℕ}, Trace a b d g →
      (∀ j, a (j+1) ≤ a j+3) → Band a b d g p l m → p.Prime → D < p →
      l ≤ u → u ≤ v → v ≤ m → a u + D*(p+1) ≤ a v → (c = 1 ∨ c = 2) →
      ∃ i, u ≤ i ∧ i+r ≤ v ∧ a i%3=c ∧ Progression a b d i r Y k := by
  let L := r+2
  let R := 3*Crossing.period (L*3)
  have pos : 0 < R := by
    unfold R Crossing.period
    have := Nat.lcmUpto_pos (L*3)
    positivity
  obtain ⟨D,_,pick⟩ := targets R (L*3) Y k pos
  refine ⟨D+9*L+20*Y+300,by omega,?_⟩
  intro a b d g l m p u v c h rise blk pp hp lu uv vm high hc
  obtain ⟨X,xl,xu,dx,dp,rich⟩ := pick p pp (by omega) (a u+9*L) c
    (by unfold L; omega)
  have xt : X ≤ a v := by
    have := Nat.mul_le_mul_right (p+1) (show D+9*L ≤ D+9*L+20*Y+300 by omega)
    rw [add_mul,Nat.mul_succ (9*L)] at this
    omega
  have x3 : 3 ∣ X := (dvd_mul_right 3 _).trans dx
  have period : Crossing.period (L*3) ∣ X := (dvd_mul_left _ 3).trans dx
  obtain ⟨t,ut,tv,tx,prior,up⟩ := last_positive h rise uv xl xt period (by unfold L; omega)
  have hL : L=r+2 := rfl
  let i := t-L+1
  have it : i+r=t-1 := by unfold i; omega
  have ui : u ≤ i := by unfold i; omega
  have tt : t-L+L=t := by omega
  have climb := (crossing h rise t).climb (s := t-L) (l := L) tt.le
    (by rw [tt]; exact up)
  have jumps (j) (hj : i ≤ j) (hj' : j < i+r) : a (j+1)=a j+3 :=
    (climb.late (k := t-L) (j := j) le_rfl (by unfold i at hj; omega)
      (by omega) (blk.three _ (by omega) (by omega))).symm
  have endcap : a (t-1)%3=c := by
    have below := prior (t-1) (by omega) (by omega)
    have prev := rise (t-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at prev
    have no : ¬ 3 ∣ a (t-1) := fun e =>
      Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3) e
        (blk.three _ (by omega) (by omega)) (h.step _).ab
    have ne : a (t-1) ≠ X-c := fun he =>
      Nat.not_coprime_of_dvd_of_dvd pp.one_lt (he.symm ▸ dp)
        (blk.prime _ (by omega) (by omega)) (h.step _).ab
    rcases hc with e|e <;> omega
  have mod (j) (hj : i ≤ j) (hj' : j ≤ i+r) : a j%3 = a i%3 := by
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih => rw [jumps j hj hj',Nat.add_mod_right]; exact ih (by omega)
  refine ⟨i,ui,by omega,(mod (t-1) (by omega) (by omega)).symm.trans endcap,?_,?_⟩
  · intro j hj hj'
    have span := walk (n := j) (fun q _ => rise q) le_rfl (show j ≤ t by omega)
    refine ⟨rich _ (prior j (by omega) (by omega)) (by omega),
      blk.three _ (by omega) (by omega),?_⟩
    intro q qy pq qd
    exact blk.avoid _ (by omega) (by omega) _ pq (by omega) qd
  intro j hj hj'
  refine ⟨jumps j hj hj',multiply h (blk.one j (by omega) (by omega)),?_⟩
  intro q pq qd
  have big := blk.rough j (by omega) (by omega) q pq qd
  have lim := (blk.level j (by omega) (by omega)).2
  have price : 300*p ≤ p^2 := by rw [sq]; exact Nat.mul_le_mul_right p (by omega)
  exact ⟨by omega,by nlinarith only [price,hp,lim,big]⟩

end OddGreedy.Burn
