import BurnLoss

/-!
# A short string of primes with small product

Order a finite set and maximize qᵢ raised to a decreasing geometric
weight. Double-exponential height and nearly linear cardinality put
the maximum before the last K indices. This controls all K following
entries simultaneously, including their product.
-/

open Finset
namespace OddGreedy.Burn
variable {v K L n B : ℕ}

/-- v^K times the geometric sum with ratio 2+1/v. -/
def score (v K : ℕ) := ∑ j ∈ range K, (2*v+1)^j * v^(K-j)

theorem score_step (v K : ℕ) :
    score v (K+1) = v^(K+1)+(2*v+1)*score v K := by
  unfold score
  rw [sum_range_succ',mul_sum,add_comm]
  congr 1
  · simp
  apply sum_congr rfl
  intro j _
  rw [pow_succ',Nat.add_sub_add_right,mul_assoc]

theorem score_bound (hv : 0 < v) (K : ℕ) :
    score v K * v ≤ ((2^K-1)*v + 4^K) * v^K := by
  induction K with
  | zero => simp [score]
  | succ K ih =>
    rw [score_step,add_mul,mul_assoc (2*v+1),pow_succ v]
    apply (Nat.add_le_add_left (Nat.mul_le_mul_left (2*v+1) ih) _).trans
    have sub : 2^(K+1)-1 = 2*(2^K-1)+1 := by
      have : 0 < (2:ℕ)^K := by positivity
      rw [pow_succ]; omega
    rw [sub,pow_succ 4]
    have le : 2^K-1 ≤ (4:ℕ)^K := (Nat.sub_le _ _).trans (Nat.pow_le_pow_left (by decide) K)
    have aux : (2*v+1)*4^K + (2^K-1)*v ≤ 4^K*4*v := by
      nlinarith [Nat.mul_le_mul_right v le, Nat.le_mul_of_pos_right (4^K) hv]
    nlinarith only [Nat.mul_le_mul_right (v^K) aux]

theorem score_rate {w r : ℕ} (expo : (2^K-1)*w < 2*(w+r)) (hv : 4^K*w < v) :
    score v K * w < 2*(w+r)*v^K := by
  have pos : 0 < v := by omega
  have le : ((2^K-1)*v+4^K)*w < 2*(w+r)*v := by
    have := Nat.mul_le_mul_right v (show (2^K-1)*w+1 ≤ 2*(w+r) by omega)
    nlinarith only [this,hv]
  apply (Nat.mul_lt_mul_right pos).mp
  calc
    score v K*w*v = score v K*v*w := by ring
    _ ≤ ((2^K-1)*v+4^K)*v^K*w := Nat.mul_le_mul_right w (score_bound pos K)
    _ = ((2^K-1)*v+4^K)*w*v^K := by ring
    _ < 2*(w+r)*v*v^K := Nat.mul_lt_mul_of_pos_right le (by positivity)
    _ = _ := by ring

theorem bernoulli_nat (x m : ℕ) :
    x^m*(x+m) ≤ (x+1)^m*x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,pow_succ]
    nlinarith only [Nat.mul_le_mul_right (x+1) ih, Nat.zero_le (x^m*m)]

theorem rate (hv : 0 < v) (L : ℕ) :
    2^((2*v+1)*L)*v^(2*v*L) ≤ (2*v+1)^(2*v*L) := by
  have base : 2^(2*v+1)*v^(2*v) ≤ (2*v+1)^(2*v) := by
    have h := bernoulli_nat (2*v) (2*v)
    rw [pow_succ 2,mul_right_comm,← mul_pow]
    apply le_of_mul_le_mul_right _ (show 0 < 2*v by omega)
    nlinarith only [h]
  rw [pow_mul,pow_mul v,pow_mul (2*v+1),← mul_pow]
  exact Nat.pow_le_pow_left base _

theorem cluster {S : Finset ℕ} (hv : 0 < v) (hk : 0 < K) (hb : 1 < B)
    (many : 2*v*L + K ≤ S.card)
    (base : ∀ p ∈ S, B ≤ p) (high : ∀ p ∈ S, p < B^(2^((2*v+1)*L))) :
    ∃ p ∈ S, ∃ U ⊆ S, U.card = K ∧ (∀ q ∈ U, p ≤ q) ∧
      (∏ q ∈ U, q)^(v^K) ≤ p^(score v K) := by
  let M := S.card
  have len : 2*v*L + K ≤ M := many
  let q := fun i : ℕ => if hi : i < M then S.orderEmbOfFin rfl ⟨i,hi⟩ else 1
  have mem (i) (hi : i < M) : q i ∈ S := by
    simp only [q,dif_pos hi]
    exact S.orderEmbOfFin_mem _ _
  have mono {i j} (hi : i ≤ j) (hj : j < M) : q i ≤ q j := by
    simp only [q,dif_pos hj,dif_pos (hi.trans_lt hj)]
    exact (S.orderEmbOfFin rfl).monotone hi
  let f := fun i => q i ^ ((2*v+1)^(M-i)*v^i)
  obtain ⟨i,mi,maxi⟩ := exists_max_image (range M) f (nonempty_range_iff.mpr (by omega))
  have im := mem_range.mp mi
  have early : i < 2*v*L := by
    by_contra! late
    have rat : 2^((2*v+1)*L)*v^i ≤ (2*v+1)^i := by
      have step : 2^((2*v+1)*L)*v^(2*v*L)*v^(i-2*v*L) ≤
          (2*v+1)^(2*v*L)*(2*v+1)^(i-2*v*L) :=
        Nat.mul_le_mul (rate hv L) (Nat.pow_le_pow_left (by omega) _)
      rwa [mul_assoc,← pow_add,← pow_add,Nat.add_sub_of_le late] at step
    have start := maxi 0 (mem_range.mpr (by omega))
    simp only [f,Nat.sub_zero,pow_zero,mul_one] at start
    have top := Nat.pow_lt_pow_left (high _ (mem i im))
      (show (2*v+1)^(M-i)*v^i ≠ 0 by positivity)
    rw [← pow_mul] at top
    have comp : 2^((2*v+1)*L)*((2*v+1)^(M-i)*v^i) ≤ (2*v+1)^M := by
      rw [mul_left_comm]
      exact (Nat.mul_le_mul_left _ rat).trans_eq (by rw [← pow_add,Nat.sub_add_cancel im.le])
    exact top.not_ge ((Nat.pow_le_pow_right (by omega : 0 < B) comp).trans
      ((Nat.pow_le_pow_left (base _ (mem 0 (by omega))) _).trans start))
  let F := fun j => q (i+j)
  have inj : Set.InjOn F ↑(range K) := by
    intro j hj k hk' eq
    have h₁ : i+j < M := by have := mem_range.mp hj; omega
    have h₂ : i+k < M := by have := mem_range.mp hk'; omega
    simp only [F,q,dif_pos h₁,dif_pos h₂] at eq
    have := congrArg Fin.val ((S.orderEmbOfFin rfl).injective eq)
    exact Nat.add_left_cancel this
  refine ⟨q i,mem _ im,(range K).image F,image_subset_iff.mpr
    (fun j hj => mem _ (by have := mem_range.mp hj; omega)),by rw [card_image_of_injOn inj,card_range],?_,?_⟩
  · intro p hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    exact mono (Nat.le_add_right i j) (by have := mem_range.mp hj; omega)
  rw [prod_image inj,← prod_pow]
  unfold score
  rw [← prod_pow_eq_pow_sum]
  apply prod_le_prod'
  intro j hj
  have jl := mem_range.mp hj
  have ij : i+j < M := by omega
  have opt := maxi (i+j) (mem_range.mpr ij)
  unfold f at opt
  let D := (2*v+1)^(M-(i+j))*v^i
  have pos : D ≠ 0 := by unfold D; positivity
  have step : q (i+j)^(v^j) ≤ q i^((2*v+1)^j) := by
    apply (Nat.pow_le_pow_iff_left pos).mp
    rw [← pow_mul,← pow_mul]
    have e₁ : v^j*D = (2*v+1)^(M-(i+j))*v^(i+j) := by unfold D; rw [pow_add]; ring
    have e₂ : (2*v+1)^j*D = (2*v+1)^(M-i)*v^i := by
      unfold D
      rw [← mul_assoc,← pow_add,show j+(M-(i+j))=M-i by omega]
    rwa [e₁,e₂]
  have power := Nat.pow_le_pow_left step (v^(K-j))
  rw [← pow_mul,← pow_mul,← pow_add,Nat.add_sub_of_le jl.le] at power
  exact power

end OddGreedy.Burn
