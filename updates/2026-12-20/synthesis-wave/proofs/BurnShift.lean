import BurnLoss

/-!
# The exact-length jump across K-1 missing values

Move the consecutive ladder so that a full jump of length K would
join two multiples of a prime divisor of K. Adjacent coprimality
eliminates the final possible crossing.
-/

open Finset OddAudit
namespace OddGreedy.Burn

variable {a b d g : ℕ → ℕ} {K n T t P : ℕ}

theorem translate (pt : t.Prime) (cop : t.Coprime P) (A : ℕ) :
    ∃ i < t, t ∣ A + i*P := by
  have : Fact t.Prime := ⟨pt⟩
  have : NeZero t := ⟨pt.ne_zero⟩
  have nz : (P : ZMod t) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact (Nat.Prime.coprime_iff_not_dvd pt).mp cop
  let w := -(A:ZMod t) / (P:ZMod t)
  refine ⟨w.val,ZMod.val_lt w,(ZMod.natCast_eq_zero_iff _ t).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val]
  unfold w
  rw [div_mul_cancel₀ _ nz,add_neg_cancel]

theorem shifted_ladder (S : Finset ℕ) (A : ℕ) (pt : t.Prime)
    (good : ∀ p ∈ S, p.Prime ∧ Odd p ∧ t < p) :
    ∃ c, A ≤ c ∧ c < A+t*(∏ p ∈ S, p) ∧ t ∣ c ∧
      ∀ r < S.card, ∃ p ∈ S, p ∣ c+1+r := by
  let P := ∏ p ∈ S, p
  have pos : 0 < P := prod_pos fun p hp => (good p hp).1.pos
  have odd : Odd P := by
    apply Nat.coprime_two_left.mp
    exact Nat.coprime_prod_right_iff.mpr fun p hp => Nat.coprime_two_left.mpr (good p hp).2.1
  have cop : t.Coprime P := Nat.coprime_prod_right_iff.mpr fun p hp =>
    (Nat.coprime_primes pt (good p hp).1).mpr (good p hp).2.2.ne
  let q := fun r : ℕ => if hr : r < S.card then S.orderEmbOfFin rfl ⟨r,hr⟩ else 1
  have mem (r) (hr : r < S.card) : q r ∈ S := by
    simp only [q,dif_pos hr]
    exact S.orderEmbOfFin_mem _ _
  have inj : Set.InjOn q ↑(range S.card) := by
    intro r hr s hs he
    simp only [q,dif_pos (mem_range.mp hr),dif_pos (mem_range.mp hs)] at he
    exact congrArg Fin.val ((S.orderEmbOfFin rfl).injective he)
  have he : (range S.card).image q = S := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun r hr => mem _ (mem_range.mp hr)
    rw [card_image_of_injOn inj,card_range]
  have eq : ∏ r ∈ range S.card, q r = P :=
    (prod_image (f := fun p => p) inj).symm.trans (congrArg (fun s : Finset ℕ => ∏ p ∈ s, p) he)
  obtain ⟨z,zl,zu,dv⟩ := consecutive q S.card A
    (fun r hr => (good _ (mem r hr)).1) (fun r hr => (good _ (mem r hr)).2.1) inj
    (by rwa [eq])
  rw [eq] at zu
  obtain ⟨i,lt,td⟩ := translate pt cop (z-1)
  refine ⟨z-1+i*P,by omega,?_,td,?_⟩
  · have hi := Nat.mul_le_mul_right P lt
    rw [Nat.succ_mul] at hi
    change z-1+i*P < A+t*P
    omega
  intro r hr
  have dvdP : q r ∣ P := dvd_prod_of_mem (fun p => p) (mem r hr)
  refine ⟨q r,mem _ hr,?_⟩
  rw [show z-1+i*P+1+r = z+r+i*P by omega]
  exact dvd_add (dv r hr) (dvd_mul_of_dvd_right dvdP _)

theorem sharp_gain (h : Trace a b d g) (time : n ≤ T)
    (rise : ∀ j, n ≤ j → j < T → a (j+1) ≤ a j+K)
    (pt : t.Prime) (dt : t ∣ K)
    (S : Finset ℕ) (many : K ≤ S.card+1)
    (pers : ∀ p ∈ S, p.Prime ∧ t < p ∧ ∀ j, n ≤ j → j ≤ T → p ∣ b j) :
    a T < a n + t*(∏ p ∈ S, p) := by
  obtain ⟨c,lo,hi,td,div⟩ := shifted_ladder S (a n) pt
    (fun p hp => ⟨(pers p hp).1,(h.step n).ob.of_dvd_nat
      ((pers p hp).2.2 _ le_rfl time),(pers p hp).2.1⟩)
  suffices bd : ∀ j, n ≤ j → j ≤ T → a j ≤ c from (bd T time le_rfl).trans_lt hi
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact fun _ => lo
  | succ j hj ih =>
    intro ht
    have prev := ih (by omega)
    have up := rise _ hj ht
    by_contra! high
    by_cases eq : a (j+1) = c+K
    · exact Nat.not_coprime_of_dvd_of_dvd pt.one_lt
        (show t ∣ a j by rwa [show a j = c by omega])
        (show t ∣ a (j+1) by rw [eq]; exact dvd_add td dt)
        (Nat.coprime_mul_iff_right.mp (h.step j).reduced).2
    obtain ⟨p,mem,hd⟩ := div (a (j+1)-(c+1)) (by omega)
    rw [Nat.add_sub_of_le high] at hd
    exact Nat.not_coprime_of_dvd_of_dvd (pers _ mem).1.one_lt hd
      ((pers _ mem).2.2 _ (by omega) ht) (h.step _).ab

end OddGreedy.Burn
