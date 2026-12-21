import Boxes

/-! Exact finite counts for a disjoint union of products of local residues. -/
namespace OddGreedy.Descent
open Finset

def period : Box → ℕ
  | [] => 1
  | (m,_)::t => m * period t

def volume : Box → ℕ
  | [] => 1
  | (_,s)::t => s.length * volume t

def regular : Box → Bool
  | [] => true
  | (m,s)::t => m != 0 && m.gcd (period t) == 1 &&
      decide s.Nodup && (s.all fun r => r < m) && regular t

def separated : Box → Box → Bool
  | (m,s)::t, (n,r)::u => (m == n && s.all (fun x => !(r.contains x))) || separated t u
  | _, _ => false

theorem inside_congr {a b} (s : Box) (h : a ≡ b [MOD period s]) :
    Inside a s ↔ Inside b s := by
  induction s with
  | nil => trivial
  | cons v t ih =>
    obtain ⟨m,r⟩ := v
    have hm : a % m = b % m := h.of_mul_right (period t)
    rw [Inside, Inside, hm, ih (h.of_mul_left m)]

theorem apart {s t : Box} (h : separated s t) {b} (hs : Inside b s) (ht : Inside b t) :
    False := by
  induction s generalizing t with
  | nil => cases t <;> simp [separated] at h
  | cons v s ih =>
    obtain ⟨m,r⟩ := v
    cases t with
    | nil => simp [separated] at h
    | cons w t =>
      obtain ⟨n,q⟩ := w
      simp only [separated, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
        Bool.not_eq_true'] at h
      rw [Inside] at hs ht
      rcases h with ⟨rfl,h⟩ | h
      · have hn := h _ hs.1
        simp at hn
        exact hn ht.1
      · exact ih h hs.2 ht.2

theorem regular_pos {s : Box} (h : regular s) : 0 < period s := by
  induction s with
  | nil => exact Nat.one_pos
  | cons v s ih =>
    obtain ⟨m,r⟩ := v
    simp only [regular, Bool.and_eq_true, bne_iff_ne] at h
    exact Nat.mul_pos (Nat.pos_of_ne_zero h.1.1.1.1) (ih h.2)

def residues (s : Box) := (range (period s)).filter fun b => Inside b s

theorem count_box {s : Box} (h : regular s) : (residues s).card = volume s := by
  induction s with
  | nil =>
    have : residues [] = range 1 := by
      ext a
      rw [residues, mem_filter, Inside, period, and_true]
    rw [this, card_range, volume]
  | cons v t ih =>
    obtain ⟨m,r⟩ := v
    simp only [regular, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq,
      List.all_eq_true] at h
    obtain ⟨⟨⟨⟨hm, hco⟩, hr⟩, hb⟩, ht⟩ := h
    have hc : Nat.Coprime m (period t) := hco
    have hp := regular_pos ht
    have eq : (residues ((m,r)::t)).card = (r.toFinset ×ˢ residues t).card := by
      apply card_bij (fun b _ => (b % m, b % period t))
      · intro b h
        obtain ⟨_,hin⟩ := mem_filter.mp h
        rw [Inside] at hin
        exact mem_product.mpr ⟨List.mem_toFinset.mpr hin.1, mem_filter.mpr
          ⟨mem_range.mpr (Nat.mod_lt _ hp), (inside_congr t (Nat.mod_modEq _ _)).mpr hin.2⟩⟩
      · intro a ha b hb he
        have he' : a ≡ b [MOD m * period t] :=
          (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
            ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
        exact he'.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp ha).1)
          (mem_range.mp (mem_filter.mp hb).1)
      · rintro ⟨x,y⟩ h
        obtain ⟨hx,hy⟩ := mem_product.mp h
        have hx' : x ∈ r := List.mem_toFinset.mp hx
        obtain ⟨hy',hy''⟩ := mem_filter.mp hy
        let z := Nat.chineseRemainder hc x y
        have h1 : z.val % m = x := Eq.trans z.prop.1 (Nat.mod_eq_of_lt (hb x hx'))
        have h2 : z.val % period t = y := Eq.trans z.prop.2 (Nat.mod_eq_of_lt (mem_range.mp hy'))
        refine ⟨z.val, mem_filter.mpr ⟨mem_range.mpr
          (Nat.chineseRemainder_lt_mul hc x y hm hp.ne'), ?_⟩, Prod.ext h1 h2⟩
        rw [Inside, h1]
        exact ⟨hx', (inside_congr t z.prop.2).mpr hy''⟩
    rw [eq, card_product, List.toFinset_card_of_nodup hr, ih ht, volume]

theorem count_mul {s : Box} (h : regular s) (k : ℕ) :
    ((range (period s * k)).filter fun b => Inside b s).card = volume s * k := by
  have hp := regular_pos h
  conv_rhs => rw [← count_box h, ← card_range k, ← card_product]
  apply card_bij (fun b _ => (b % period s, b / period s))
  · intro b hb
    obtain ⟨hb,hi⟩ := mem_filter.mp hb
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp),
      (inside_congr s (Nat.mod_modEq _ _)).mpr hi⟩, mem_range.mpr ?_⟩
    exact (Nat.div_lt_iff_lt_mul hp).mpr (by rw [mul_comm]; exact mem_range.mp hb)
  · intro a _ b _ he
    obtain ⟨he1, he2⟩ := Prod.mk.inj he
    exact (Nat.mod_add_div a (period s)).symm.trans
      (by rw [he1, he2, Nat.mod_add_div])
  · rintro ⟨x,y⟩ hh
    obtain ⟨hx,hy⟩ := mem_product.mp hh
    obtain ⟨hx,hi⟩ := mem_filter.mp hx
    have hx' : x < period s := mem_range.mp hx
    have hy' : y < k := mem_range.mp hy
    have hlt : x + period s * y < period s * k := by
      have := Nat.mul_le_mul_left (period s) hy'
      rw [Nat.mul_succ] at this
      omega
    have hmod : x + period s * y ≡ x [MOD period s] := by simp
    refine ⟨_, mem_filter.mpr ⟨mem_range.mpr hlt, (inside_congr s hmod).mpr hi⟩, ?_⟩
    exact Prod.ext (Eq.trans hmod (Nat.mod_eq_of_lt hx'))
      (by simp [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hx'])

theorem count_three_boxes {s t u : Box} {m k₁ k₂ k₃ : ℕ}
    (h : regular s ∧ regular t ∧ regular u ∧
      separated s t ∧ separated s u ∧ separated t u ∧
      m = period s * k₁ ∧ m = period t * k₂ ∧ m = period u * k₃) (k : ℕ) :
    ((range (m*k)).filter fun b => Inside b s ∨ Inside b t ∨ Inside b u).card =
      (volume s * k₁ + (volume t * k₂ + volume u * k₃)) * k := by
  obtain ⟨hs,ht,hu,hst,hsu,htu,ms,mt,mu⟩ := h
  have count (v : Box) (j : ℕ) (hv : regular v) (he : m = period v * j) :
      ((range (m*k)).filter fun b => Inside b v).card = volume v * j * k := by
    rw [he, mul_assoc, count_mul hv, mul_assoc]
  rw [filter_or, filter_or, card_union_of_disjoint, card_union_of_disjoint,
    count _ _ hs ms, count _ _ ht mt, count _ _ hu mu, add_mul, add_mul]
  · exact disjoint_left.mpr fun _ h1 h2 =>
      apart htu (mem_filter.mp h1).2 (mem_filter.mp h2).2
  · refine disjoint_left.mpr fun _ h1 h2 => ?_
    rcases mem_union.mp h2 with h2 | h2
    · exact apart hst (mem_filter.mp h1).2 (mem_filter.mp h2).2
    · exact apart hsu (mem_filter.mp h1).2 (mem_filter.mp h2).2

end OddGreedy.Descent
