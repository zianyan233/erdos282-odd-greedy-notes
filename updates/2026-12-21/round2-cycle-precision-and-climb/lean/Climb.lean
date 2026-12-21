import Characters
import BurnJoint

/-!
# A prime of class two modulo three after an arbitrary run of class one
-/

namespace OddGreedy.PowerTest.Signal
open OddAudit OddSynthesis Burn

variable {a b d g : ℕ → ℕ} {p l m L u v : ℕ}

lemma transition (h : Trace a b d g) (blk : Band a b d g p l m)
    {i : ℕ} (li : l ≤ i) (im : i < m) (hi : a i % 3 = 1) :
    d i % 3 = a (i+1) % 3 := by
  have he := congrArg (· % 3) (h.step i).eq
  rw [blk.one i li im,one_mul,Nat.mul_mod,hi,one_mul,Nat.mod_mod,Nat.add_mod,
    Nat.mod_eq_zero_of_dvd (blk.three _ li im.le),zero_add,Nat.mod_mod] at he
  exact he

lemma mark_three {D : ℕ} (h : D % 3 = 2) :
    ∃ q, q.Prime ∧ q ∣ D ∧ q%3=2 ∧ Odd (D.factorization q) := by
  have ne : ¬ D^1 ≡ 1 [MOD 3] := by rw [pow_one,Nat.ModEq,h]; decide
  obtain ⟨q,hq,hd,hv⟩ := detect (by omega : 0 < D) ne
  have hu : Nat.Coprime 3 q := Nat.prime_three.coprime_iff_not_dvd.mpr fun ht =>
    (by have := Nat.mod_eq_zero_of_dvd (ht.trans hd); omega)
  have hs := odd_power Nat.prime_three (by decide : 3-1=2*1) hu hv
  have h₁ := hs.2
  rw [pow_one,Nat.ModEq] at h₁
  have h₀ : q%3 ≠ 0 := fun e => Nat.prime_three.coprime_iff_not_dvd.mp hu
    (Nat.dvd_of_mod_eq_zero e)
  exact ⟨q,hq,hd,by omega,hs.1⟩

lemma first_change (h : Trace a b d g) (blk : Band a b d g p l m)
    (lu : l ≤ u) (uv : u+L ≤ v) (vm : v ≤ m)
    (start : a u%3=1) (pre : ∀ i, u ≤ i → i < u+L → a (i+1) = a i+3)
    (finish : a v%3=2) :
    ∃ j, u+L ≤ j ∧ j < v ∧ d j%3=2 ∧ ∀ i, u ≤ i → i < j → d i%3=1 := by
  have first (i : ℕ) (lo : u ≤ i) (hi : i ≤ u+L) : a i%3=1 := by
    induction i,lo using Nat.le_induction with
    | base => exact start
    | succ i lo ih => rw [pre i lo hi]; have := ih (by omega); omega
  have ex : ∃ i, u ≤ i ∧ a i%3 ≠ 1 := ⟨v,by omega,by omega⟩
  let k := Nat.find ex
  obtain ⟨uk,ne⟩ : u ≤ k ∧ a k%3 ≠ 1 := Nat.find_spec ex
  have kv : k ≤ v := Nat.find_min' ex ⟨by omega,by omega⟩
  have beyond : u+L < k := lt_of_not_ge fun e => ne (first k uk e)
  have prior (i) (lo : u ≤ i) (hi : i < k) : a i%3=1 :=
    Classical.byContradiction fun e => Nat.find_min ex hi ⟨lo,e⟩
  have nz : a k%3 ≠ 0 := fun e => Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3)
    (Nat.dvd_of_mod_eq_zero e) (blk.three k (by omega) (by omega)) (h.step k).ab
  refine ⟨k-1,by omega,by omega,?_,?_⟩
  · rw [transition h blk (by omega) (by omega) (prior _ (by omega) (by omega)),
      Nat.sub_add_cancel (by omega : 1 ≤ k)]
    omega
  intro i hi hj
  rw [transition h blk (by omega) (by omega) (prior _ hi (by omega))]
  exact prior _ (by omega) (by omega)

def BreakAt (d : ℕ → ℕ) (l m L j q : ℕ) :=
  l+L ≤ j ∧ j < m ∧ (∀ i, j-L ≤ i → i < j → d i%3=1) ∧
  d j%3=2 ∧ q.Prime ∧ q ∣ d j ∧ q%3=2 ∧ Odd ((d j).factorization q)

lemma break_in_band (h : Trace a b d g) (blk : Band a b d g p l m)
    (order : Ordered a b d l m L 0 0) : ∃ j q, BreakAt d l m L j q := by
  obtain ⟨u,z,w,v,lu,uz,wv,vm,one,P,F,two,_⟩ := order
  obtain ⟨j,hj,jv,dj,pre⟩ := first_change (L := L) h blk lu
    (show u+L ≤ v by have := F.1; omega) (by omega) one
    (fun i hi hi' => (P.2 i hi hi').1) two
  obtain ⟨q,hq,hd,hc,odd⟩ := mark_three dj
  exact ⟨j,q,by omega,by omega,fun i hi hi' => pre _ (by omega) hi',dj,hq,hd,hc,odd⟩

/-- In any unbounded rise-three trace, the observed choices have
arbitrarily late runs of ones followed by a two modulo three. At
the break, an odd-exponent prime of class two exceeds any given
cutoff and has square larger than a fixed fraction of the height. -/
theorem climb_prime {x : ℚ} {s : ℕ} (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (rise : ∀ i, A x s (i+1) ≤ A x s i+3) (hu : ¬ ∃ M, ∀ i, A x s i ≤ M)
    (N L : ℕ) :
    let D := OddProjective.label x s
    ∃ j q, N+L ≤ j ∧ N ≤ A x s j ∧ (∀ i, j-L ≤ i → i < j → D i%3=1) ∧
      D j%3=2 ∧ q.Prime ∧ q ∣ D j ∧ q%3=2 ∧ Odd ((D j).factorization q) ∧
      N < q ∧ A x s j < 400*q^2 := by
  obtain ⟨H,hH,force⟩ := both_classes 0 0 L
  obtain ⟨g,h,all⟩ := upstream_bands hx ho hs rise hu
  obtain ⟨p,l,m,hl,hp,pp,blk⟩ := all (H+20*N)
  obtain ⟨j,q,hj,jv,pre,dj,hq,hd,hc,odd⟩ := break_in_band h blk (force h rise blk pp (by omega))
  have rough := blk.rough j (by omega) (by omega) q hq hd
  have level := blk.level j (by omega) (by omega)
  have big : 300*p ≤ p^2 := by rw [sq]; exact Nat.mul_le_mul_right p (by omega)
  refine ⟨j,q,by omega,by omega,fun i hi hi' => pre _ (by omega) hi',dj,hq,hd,hc,odd,
    by omega,?_⟩
  nlinarith only [level.2,rough,big,hp,hH]

end OddGreedy.PowerTest.Signal
