import Valleys

/-!
# Prime choices on high ascents or cubic losses
-/

namespace OddGreedy.PowerTest.Signal
open OddAudit OddSynthesis Burn
set_option maxHeartbeats 2400000

def PrimeBands (a b d : ℕ → ℕ) :=
  ∃ K g, Trace a b d g ∧ ∀ H D Y k L : ℕ, ∃ p l m u v,
    H ≤ l ∧ H ≤ p ∧ p.Prime ∧ Band a b d g p l m ∧ Spaced a d p l m K ∧
    (composites d l m).card ≤ 8*(Nat.log 2 p+1)+5 ∧
    l ≤ u ∧ u ≤ v ∧ v ≤ m ∧ a u + D*(p+1) ≤ a v ∧
    (∀ i, u ≤ i → i < v → (d i).Prime) ∧ Ordered a b d u v L Y k

variable {x : ℚ} {s : ℕ} {a b d g : ℕ → ℕ}

/-- At shift eight an unbounded trajectory with rises at most
three must exhibit at least one of the three phenomena. -/
theorem prime_alternative (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den)
    (rise : ∀ j, A x 8 (j+1) ≤ A x 8 j+3) (hu : ¬ ∃ M, ∀ j, A x 8 j ≤ M) :
    CubicLoss (A x 8) (B x 8) ∨ LowLoss (A x 8) (B x 8) ∨
    PrimeBands (A x 8) (B x 8) (OddProjective.label x 8) := by
  by_cases c : CubicLoss (A x 8) (B x 8)
  · exact Or.inl c
  by_cases f : LowLoss (A x 8) (B x 8)
  · exact Or.inr (Or.inl f)
  right; right
  unfold CubicLoss at c
  unfold LowLoss at f
  push Not at c f
  obtain ⟨C,N,hf⟩ := c
  obtain ⟨R,low⟩ := f
  obtain ⟨g,h,_⟩ := upstream_rounded hx ho (by decide : 6 ≤ 8) (survives hu)
  obtain ⟨_,hd,_,_⟩ := Source.Pincer.actual hx ho (survives hu)
  refine ⟨gapK C,g,h,?_⟩
  intro H D Y k L
  obtain ⟨E,he,pick'⟩ := aligned Y k L
  obtain ⟨p,l,m,u,v,hl,hp,pp,blk,sp,cnt,lu,uv,vm,gain,prime⟩ :=
    prime_gain (N := N) (C := C) (R := R) h hd rise hu hf low (H+E+1)
      (D+2*E+40) (by omega)
  have ample : A x 8 u + D*(p+1) + 2*(E*(p+1)) + 40*(p+1) ≤ A x 8 v := by
    rw [add_mul,add_mul,mul_assoc 2] at gain
    omega
  have room' : A x 8 u + 2*(E*(p+1)) + 12*p+30 ≤ A x 8 v := by
    rw [mul_add 40] at ample
    omega
  obtain ⟨w,uw,wv,bw,tw⟩ := split_gain (D := E*(p+1)) rise uv (by positivity) (by omega)
  obtain ⟨t,wt,tv,bt,tt⟩ := split_gain (D := 12*p+26) rise wv (by omega) (by omega)
  obtain ⟨i,ui,iw,one,asc⟩ := pick' h rise blk pp (by omega) lu uw (by omega) bw (Or.inl rfl)
  obtain ⟨j,z,wj,zt,_,fall⟩ := blk.short h rise pp (by omega) (by omega) wt (by omega) bt
  obtain ⟨y,ty,yv,two,asc'⟩ := pick' h rise blk pp (by omega) (by omega) tv vm
    (by omega) (Or.inr rfl)
  exact ⟨p,l,m,u,v,by omega,by omega,pp,blk,sp,cnt,lu,uv,vm,by omega,prime,
    i,j,z,y,ui,iw.trans wj,zt.trans ty,yv,one,asc,fall,two,asc'⟩

/-- A violation of the cubic floor with an arbitrarily large
constant. Even the second branch of the trichotomy forces this. -/
def DeepDrop (a : ℕ → ℕ) :=
  ∀ C N : ℕ, ∃ i ≥ N, C*a (i+1)^3 < a i

lemma deep_of_low (h : Trace a b d g) (loss : LowLoss a b) : DeepDrop a := by
  intro C N
  obtain ⟨i,hi,r,hr,pr,fall,small⟩ := loss (N+C*16^3+1)
  have pay : r ∣ g i := by
    apply (pr.dvd_iff_one_le_factorization (h.gpos i).ne').mpr
    by_contra! tiny
    have tr := prefixTrace h (i+1)
    exact fall.not_ge (tr.preserve (Nat.lt_succ_self _) pr (Or.inl le_rfl) (by omega))
  have price := Nat.le_of_dvd (h.gpos i) pay
  have := (h.step i).gap
  have := Nat.mul_le_mul_left (g i) (h.two (i+1))
  have cost := Nat.mul_le_mul_left C (Nat.pow_le_pow_left small.le 3)
  exact ⟨i,by omega,by omega⟩

theorem cubic_or_prime (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den)
    (rise : ∀ j, A x 8 (j+1) ≤ A x 8 j+3) (hu : ¬ ∃ M, ∀ j, A x 8 j ≤ M) :
    DeepDrop (A x 8) ∨ PrimeBands (A x 8) (B x 8) (OddProjective.label x 8) := by
  rcases prime_alternative hx ho rise hu with loss|low|prime
  · left
    intro C N
    obtain ⟨i,hi,_,_,_,_,_,e⟩ := loss C N
    exact ⟨i,hi,e⟩
  · obtain ⟨_,h,_⟩ := upstream_rounded hx ho (by decide : 6 ≤ 8) (survives hu)
    exact Or.inl (deep_of_low h low)
  exact Or.inr prime

/-- A boundedness test. Only progressions in one chosen residue
class, all of whose numerators are rich, need to be tested. -/
theorem bounded_of_no_prime_rise (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den)
    (rise : ∀ j, A x 8 (j+1) ≤ A x 8 j+3) {N C L Y k c : ℕ}
    (floor' : ∀ i ≥ N, A x 8 i ≤ C*(A x 8 (i+1))^3) (cls : c = 1 ∨ c = 2)
    (stop : ∀ u ≥ N, N ≤ A x 8 u → A x 8 u%3 = c →
      (∀ i, u ≤ i → i ≤ u+L → Rich (A x 8 i) Y k) →
      (∀ i, u ≤ i → i < u+L → A x 8 (i+1) = A x 8 i+3) →
      ∃ i, u ≤ i ∧ i < u+L ∧ ¬ (OddProjective.label x 8 i).Prime) :
    ∃ M, ∀ j, A x 8 j ≤ M := by
  by_contra hu
  rcases cubic_or_prime hx ho rise hu with loss|⟨_,_,_,all⟩
  · obtain ⟨i,hi,e⟩ := loss C N
    exact e.not_ge (floor' _ hi)
  obtain ⟨p,l,m,u,v,hl,hp,_,blk,_,_,lu,_,vm,_,prime,i,j,z,y,ui,ij,zy,yv,one,P,F,two,Q⟩ :=
    all (N+300) 1 Y k L
  have no (w) (uw : u ≤ w) (wv : w+L ≤ v) (start : A x 8 w%3 = c)
      (prog : Progression (A x 8) (B x 8) (OddProjective.label x 8) w L Y k) : False := by
    have lev := (blk.level w (by omega) (by omega)).1
    have big : 300*p ≤ p^2 := by rw [sq]; exact Nat.mul_le_mul_right p (by omega)
    obtain ⟨t,wt,tw,comp⟩ := stop w (by omega) (by omega) start
      (fun i hi hi' => (prog.1 i hi hi').1) (fun i hi hi' => (prog.2 i hi hi').1)
    exact comp (prime _ (by omega) (by omega))
  rcases cls with rfl|rfl
  · exact no i ui (by have := F.1; omega) one P
  · exact no y (by have := F.1; omega) yv two Q

end OddGreedy.PowerTest.Signal
