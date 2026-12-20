import DeepException
import DeepEndpoint

/-!
# Forced erasure from a selected band

A loss is forced even if the run spends arbitrarily long below old records.
The prime exceeds the specified scale measured at the later record.
-/

open Finset Filter Erdos282 OddAudit
namespace OddGreedy.Deep
variable {a b d g E : ℕ → ℕ} {p q w C F H N D s k n m t T : ℕ} {x : ℚ}

theorem must_lose (h : Trace a b d g) (time : n ≤ T) (hD : 0 < D)
    (base : ∀ j ≥ n, D ∣ b j)
    {S : Finset ℕ} (sub : S ⊆ (b n).primeFactors) (large : ∀ y ∈ S, D < y)
    (size : k*D.totient ≤ S.card) {R : ℕ}
    (period : D*(∏ y ∈ S, y) ≤ R) (small : peak a n < R)
    (mono : Monotone E)
    (jump : ∀ j, n+2 ≤ j → j ≤ T → a j % 2 = 1 →
      ∃ i < j, a i % 2 = 1 ∧ a j ≤ a i + 2*(k*D) + (E j - E i))
    (pay : (E T+1)^(H+1) ≤ F*(a T)^H)
    (high : (16*R^2)^(H+1)*F ≤ a T) :
    ∃ y ∈ S, ∃ i, n ≤ i ∧ i < T ∧ (∀ j, n ≤ j → j ≤ i → y ∣ b j) ∧ ¬ y ∣ b (i+1) := by
  classical
  by_contra! keep
  have safe (y) (hy : y ∈ S) (j) (nj : n ≤ j) (jt : j ≤ T) : y ∣ b j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      rcases eq_or_lt_of_le nj with eq|lt
      · exact eq ▸ Nat.dvd_of_mem_primeFactors (sub hy)
      have step := keep y hy (j-1) (by omega) (by omega)
        (fun z nz zj => ih z (by omega) nz (by omega))
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)] at step
  have up := shield h time hD (fun j hj _ => base j hj) size
    (fun y hy => ⟨Nat.prime_of_mem_primeFactors (sub hy),
      fun dv => (large y hy).not_ge (Nat.le_of_dvd hD dv),safe y hy⟩)
    period (fun hj => (to_peak a hj).trans_lt small) mono jump
  have hh := Nat.pow_lt_pow_left up (Nat.succ_ne_zero H)
  rw [pow_succ' (a T),mul_pow] at hh
  have v := hh.trans_le (Nat.mul_le_mul_left _ pay)
  rw [← mul_assoc] at v
  exact high.not_gt (Nat.lt_of_mul_lt_mul_right v)

theorem envelope {Z : ℕ} {S : Finset ℕ}
    (old : peak a n ≤ t^(9*(H+1)))
    (tz : t < Z) (td : D ≤ t) (tf : F ≤ t) (big : 16 ≤ t)
    (count : S.card = k) (hk : 9*(H+1) ≤ k) (upper : ∀ y ∈ S, y < Z) :
    let R := Z^(2*k)
    peak a n < R ∧ D*(∏ y ∈ S, y) ≤ R ∧ F ≤ R ∧ 16 ≤ R := by
  intro R
  have zp : 0 < Z := by omega
  have zR : Z ≤ R := Nat.le_self_pow (by omega) Z
  have size := prod_le_pow_card S (fun y => y) Z (fun y hy => (upper y hy).le)
  rw [count] at size
  refine ⟨old.trans_lt ?_,(Nat.mul_le_mul (td.trans tz.le) size).trans ?_,by omega,by omega⟩
  · exact (Nat.pow_lt_pow_left tz (by omega : 9*(H+1) ≠ 0)).trans_le
      (Nat.pow_le_pow_right zp (by omega))
  rw [← pow_succ']
  exact Nat.pow_le_pow_right zp (by omega)

set_option maxHeartbeats 1500000 in
/-- At a common cut and record, force a linear number of distinct old
prime losses on the double logarithmic scale. -/
theorem many_forced {u : ℕ} (hx : x ∈ Set.Ioo 0 1)
    (hu : ¬ ∃ M, ∀ i, A x s i ≤ M)
    (h : Trace (A x s) (B x s) d g)
    (hD : 0 < D) (hq : 0 < q) (rate : p*D.totient+2*u*D+2*w*D < 2*q*D)
    (base : ∀ j ≥ N, D ∣ B x s j) (mono : Monotone E)
    (adv : Advances (A x s) E p q C N) (pay : Affordable (A x s) E F H N)
    (Z : ℕ) :
    ∃ n T, N ≤ n ∧ Z ≤ n ∧ n < T ∧ peak (A x s) T = A x s T ∧
      u*ll (peak (A x s) T)+C <
        q*(exceptional (A x s) (B x s) n T w q C Z).card := by
  classical
  let a := A x s
  let b := B x s
  let v := D.totient
  let P := p*v+2*u*D
  let J := reserve q D v C
  let L := 16*(q*D)+9*(H+1)+8*(8*P+1)*(H+1)+(5*P+J)*1+2*q*D*1+5*w+J+4
  let t := 64*(q*D)+s+49+x.num.toNat+16*(q*D)*(b 0+1)+tower (16*(q*D)*L)+
    8+scale b N+p+C+F+(Nat.log 2 (b 0+1)+3)+N+Z+D
  let n := 16*(q*D)*(4*t)
  have r : P + 2*(w*D) < 2*(q*D) := by simpa [P,v,mul_assoc] using rate
  have late : t ≤ n := by
    have : 0 < 16*(q*D) := by positivity
    exact (show t ≤ 4*t by omega).trans (Nat.le_mul_of_pos_left _ this)
  have hn : N ≤ n := by apply le_trans _ late; unfold t; omega
  have tn : n ≤ t^2 := by
    have le : 64*(q*D) ≤ t := by unfold t; omega
    rw [sq]
    exact (show n = 64*(q*D)*t by unfold n; ring).le.trans (Nat.mul_le_mul_right _ le)
  have pref : peak a n ≤ t^(9*(H+1)) :=
    prefix_bound h hq mono adv pay (by unfold t b; omega) tn
  obtain ⟨m,ml,tz,V,sub,card,band⟩ := supply hx (OddGreedy.Burn.survives hu) h r
    (show 16*(q*D) ≤ L by unfold L; omega) (t := t) (by unfold t b; omega) (n := n) rfl
  let k := (8*P+1)*m
  let R := tower (16*(q*D)*m)^(2*k)
  obtain ⟨small,period,fr,big⟩ := envelope (D := D) (F := F) pref tz
    (by unfold t; omega) (by unfold t; omega) (by unfold t; omega)
    card (by unfold L at ml; have := Nat.le_mul_of_pos_left m (by omega : 0 < 8*P+1); omega)
    (fun y hy => (band y hy).2.1)
  have scale' : (16*R^2)^(H+1)*F ≤ tower ((16*(q*D)+1)*m) :=
    fit (k := k) (p := P) big fr rfl rfl (by unfold L at ml; omega) (by unfold L at ml; omega)
  have leR : R ≤ tower ((16*(q*D)+1)*m) := by
    have mid : R ≤ 16*R^2 := by have := Nat.le_self_pow (by decide : 2 ≠ 0) R; omega
    have bound := fit (k := k) (p := P) (m := m) (r := 16*(q*D)) (H := H) (R := R)
      big ((by decide : 1 ≤ 16).trans big) rfl rfl (by unfold L at ml; omega) (by unfold L at ml; omega)
    rw [mul_one] at bound
    exact mid.trans ((Nat.le_self_pow (Nat.succ_ne_zero H) _).trans bound)
  obtain ⟨T,nt,high,rec',log⟩ := first_tower h hu (small.trans_le leR)
  refine ⟨n,T,hn,le_trans (by unfold t; omega) late,nt,rec',?_⟩
  let W := exceptional a b n T w q C Z
  by_contra! few
  have vpos := Nat.totient_pos.mpr hD
  have rate' : P*1 + 2*w*D < 2*q*D := by simpa [mul_assoc] using r
  obtain ⟨cap,price⟩ := slopes (C := J) (k := k) hq hD (by decide : 0 < 1) rate'
    (by unfold L at ml; omega) (by rw [mul_one]) log
  rw [Nat.div_one] at cap
  have use' := after_deletion (C := C) (q := q) (D := D) (S := V) (W := W) (p := p) (u := u) vpos cap card few
  have pc := pay T (hn.trans nt.le) rec'
  rw [rec'] at pc
  have vc : (V \ W).card/v*D.totient ≤ (V \ W).card := Nat.div_mul_le_self _ v
  have cut : V \ W ⊆ V := sdiff_subset
  have large (y) (hy : y ∈ V \ W) : t ≤ y := (band y (cut hy)).2.2
  have smallP : D*(∏ y ∈ V \ W, y) ≤ R := by
    have le := Nat.le_of_dvd (prod_pos (s := V) (f := fun y => y)
      (fun y hy => (Nat.prime_of_mem_primeFactors (sub hy)).pos))
      (prod_dvd_prod_of_subset _ _ (fun y => y) cut)
    exact (Nat.mul_le_mul_left D le).trans period
  obtain ⟨y,hy,i,ni,it,_,gone⟩ := must_lose h nt.le hD
    (fun j hj => base j (hn.trans hj)) (cut.trans sub) (fun y hy => lt_of_lt_of_le
      (by unfold t; omega : D < t) (large y hy)) vc smallP small mono
    (tighten hq hn adv use') pc (scale'.trans high)
  have llp := ll_mono (band y (cut hy)).1
  rw [tower_ll] at llp
  have cj : C ≤ J := by unfold J reserve; omega
  exact (mem_sdiff.mp hy).2 (mem_filter.mpr
    ⟨mem_filter.mpr ⟨sub (cut hy),i+1,by omega,it,gone⟩,
      le_trans (by unfold t; omega) (large y hy),
      lt_of_le_of_lt (Nat.add_le_add_left cj _) (price.trans_le (Nat.mul_le_mul_left q llp))⟩)

/-- Both reference levels are on this trace. The chosen prime belongs
to the old denominator and lasts until its matched erasure. -/
theorem forced (hx : x ∈ Set.Ioo 0 1)
    (hu : ¬ ∃ M, ∀ i, A x s i ≤ M)
    (h : Trace (A x s) (B x s) d g)
    (hD : 0 < D) (hq : 0 < q) (rate : p*D.totient+2*w*D < 2*q*D)
    (base : ∀ j ≥ N, D ∣ B x s j) (mono : Monotone E)
    (adv : Advances (A x s) E p q C N) (pay : Affordable (A x s) E F H N)
    (Z : ℕ) :
    ∃ n i T y, N ≤ n ∧ Z ≤ n ∧ Z ≤ y ∧ n ≤ i ∧ i < T ∧
      y ∈ (B x s n).primeFactors ∧
      (∀ j, n ≤ j → j ≤ i → y ∣ B x s j) ∧ ¬ y ∣ B x s (i+1) ∧
      peak (A x s) T = A x s T ∧ w*ll (peak (A x s) T)+C < q*ll y := by
  obtain ⟨n,T,hn,zn,_,rec',many⟩ := many_forced (u := 0) (w := w) hx hu h hD hq
    (by simpa using rate) base mono adv pay Z
  let W := exceptional (A x s) (B x s) n T w q C Z
  have pos : 0 < W.card := by
    by_contra! empty
    change _ < q*W.card at many
    rw [show W.card = 0 by omega,mul_zero] at many
    omega
  obtain ⟨y,hy⟩ := card_pos.mp pos
  obtain ⟨mem,zy,price,i,ni,it,pers,gone⟩ := erasure hy
  exact ⟨n,i,T,y,hn,zn,zy,ni,it,mem,pers,gone,rec',price⟩

end OddGreedy.Deep
