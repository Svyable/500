import Mathlib

/-!
# Open-3N: middle-double pruning and rectangle tariff

Full real open-window arithmetic progressions with at most six hits.
The row model allows independent phases, and therefore includes common-origin
integer-lattice rows. The sharp witness below is common-origin.

Credits: Svyable/erdos-650 #174 (middle-band cut), #181 and #182
(equal-hit pruning). The rectangle block is distinct from the mixed (4,5,6) cut.
-/

namespace Tyler650
open Finset

/-- The entire arithmetic progression in the open window, not an arbitrarily
chosen subset of it. -/
structure FullRow (x N d p : ℝ) (U : Finset ℝ) : Prop where
  positive : 0 < d
  step_le : d ≤ N
  marks : ∀ y : ℝ, y ∈ U ↔ x < y ∧ y < x + 3*N ∧
    ∃ k : ℤ, y = p + (k : ℝ)*d

theorem FullRow.shift {x N d p a : ℝ} {U : Finset ℝ}
    (W : FullRow x N d p U) (ha : a ∈ U) (k : ℤ)
    (hl : x < a+(k:ℝ)*d) (hr : a+(k:ℝ)*d < x+3*N) :
    a+(k:ℝ)*d ∈ U := by
  obtain ⟨_, _, j, hj⟩ := (W.marks a).mp ha
  apply (W.marks _).mpr
  refine ⟨hl, hr, j+k, ?_⟩
  rw [hj]
  push_cast
  ring

theorem FullRow.gap_ge_step {x N d p a b : ℝ} {U : Finset ℝ}
    (W : FullRow x N d p U) (ha : a ∈ U) (hb : b ∈ U) (hab : a < b) :
    d ≤ b-a := by
  obtain ⟨_, _, i, hi⟩ := (W.marks a).mp ha
  obtain ⟨_, _, j, hj⟩ := (W.marks b).mp hb
  have hij : i < j := by
    by_contra h
    have hcast : (j:ℝ) ≤ (i:ℝ) := by exact_mod_cast (le_of_not_gt h)
    have hmul := mul_le_mul_of_nonneg_right hcast W.positive.le
    linarith
  have hcast : (i:ℝ)+1 ≤ (j:ℝ) := by
    exact_mod_cast (show i+1 ≤ j by omega)
  have hmul := mul_le_mul_of_nonneg_right hcast W.positive.le
  nlinarith

private theorem seven_of_segment {x N d p a : ℝ} {U : Finset ℝ}
    (W : FullRow x N d p U) (ha : a ∈ U) (k : ℤ)
    (hl : x < a+(k:ℝ)*d) (hr : a+((k:ℝ)+6)*d < x+3*N) :
    7 ≤ U.card := by
  classical
  calc
    7 = (Finset.range 7).card := by simp
    _ ≤ U.card := by
      apply Finset.card_le_card_of_injOn (fun i : ℕ => a+((k:ℝ)+(i:ℝ))*d)
      · intro i hi
        have hi' := Finset.mem_range.mp (Finset.mem_coe.mp hi)
        have h0 : (0:ℝ) ≤ i := Nat.cast_nonneg _
        have h6 : (i:ℝ) ≤ 6 := by exact_mod_cast (show i ≤ 6 by omega)
        have hl' : x < a+((k:ℝ)+(i:ℝ))*d := by
          have := mul_nonneg h0 W.positive.le
          nlinarith
        have hr' : a+((k:ℝ)+(i:ℝ))*d < x+3*N := by
          have := mul_le_mul_of_nonneg_right h6 W.positive.le
          nlinarith
        have hcast : ((k+(i:ℤ):ℤ):ℝ) = (k:ℝ)+(i:ℝ) := by push_cast; rfl
        have hm := W.shift ha (k+(i:ℤ)) (by rw [hcast]; exact hl')
          (by rw [hcast]; exact hr')
        rw [hcast] at hm
        exact Finset.mem_coe.mpr hm
      · intro i _ j _ hij
        have heq : ((i:ℝ)-(j:ℝ))*d = 0 := by
          change a+((k:ℝ)+(i:ℝ))*d = a+((k:ℝ)+(j:ℝ))*d at hij
          linarith
        have h : (i:ℝ) = (j:ℝ) := by
          rcases mul_eq_zero.mp heq with h | h
          · linarith
          · exact (W.positive.ne' h).elim
        exact_mod_cast h

/-- Any two different middle marks of a row with at most six hits straddle
the midpoint. The seventh-hit contradiction works without common origin. -/
theorem middle_double_straddles {x N d p a b : ℝ} {U : Finset ℝ}
    (W : FullRow x N d p U) (hcard : U.card ≤ 6)
    (ha : a ∈ U) (hb : b ∈ U) (hab : a < b)
    (hal : x+N < a) (hbu : b ≤ x+2*N) :
    a ≤ x+3*N/2 ∧ x+3*N/2 < b := by
  have hgap := W.gap_ge_step ha hb hab
  constructor
  · by_contra h
    have ha' : x+3*N/2 < a := lt_of_not_ge h
    have hd : d < N/2 := by linarith
    have hseven := seven_of_segment W hb (-4)
      (by norm_num; linarith) (by norm_num; linarith)
    omega
  · by_contra h
    have hb' : b ≤ x+3*N/2 := le_of_not_gt h
    have hd : d < N/2 := by linarith
    have hseven := seven_of_segment W ha (-2)
      (by norm_num; linarith) (by norm_num; linarith)
    omega

/-- In particular there cannot be a third middle mark. -/
theorem middle_double_exact {x N d p a b : ℝ} {U : Finset ℝ}
    (W : FullRow x N d p U) (hcard : U.card ≤ 6)
    (ha : a ∈ U) (hb : b ∈ U) (hab : a < b)
    (hal : x+N < a) (hbu : b ≤ x+2*N) :
    ∀ y ∈ U, x+N < y → y ≤ x+2*N → y = a ∨ y = b := by
  have hs := middle_double_straddles W hcard ha hb hab hal hbu
  intro y hy hyl hyu
  by_cases hmid : y ≤ x+3*N/2
  · left
    rcases lt_trichotomy y a with h | h | h
    · have h' := middle_double_straddles W hcard hy ha h hyl (by linarith)
      linarith [h'.2, hs.1]
    · exact h
    · have h' := middle_double_straddles W hcard ha hy h hal hyu
      linarith [h'.2]
  · right
    have hy' : x+3*N/2 < y := lt_of_not_ge hmid
    rcases lt_trichotomy y b with h | h | h
    · have h' := middle_double_straddles W hcard hy hb h hyl hbu
      linarith [h'.1]
    · exact h
    · have h' := middle_double_straddles W hcard hb hy h (by linarith) hyu
      linarith [h'.1, hs.2]

/-- Two hits with difference equal to the step have a predecessor and successor
in the two outer bands. -/
theorem middle_double_outer {x N d p a b : ℝ} {U : Finset ℝ}
    (W : FullRow x N d p U) (hcard : U.card ≤ 6)
    (ha : a ∈ U) (hb : b ∈ U) (hab : a < b)
    (hal : x+N < a) (hbu : b ≤ x+2*N) (hd : d = b-a) :
    2*a-b ∈ U ∧ 2*a-b ≤ x+N ∧ 2*b-a ∈ U ∧ x+2*N < 2*b-a := by
  have hleft : a-d ∈ U := by
    have h := W.shift ha (-1) (by norm_num; linarith [W.step_le])
      (by norm_num; linarith [W.positive, hbu])
    simpa only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, sub_eq_add_neg] using h
  have hright : b+d ∈ U := by
    have h := W.shift hb 1 (by norm_num; linarith [W.positive])
      (by norm_num; linarith [W.step_le, hd])
    simpa using h
  have only := middle_double_exact W hcard ha hb hab hal hbu
  have hl : a-d ≤ x+N := by
    by_contra h
    have e := only _ hleft (lt_of_not_ge h) (by linarith [W.positive])
    rcases e with e | e <;> linarith [W.positive]
  have hr : x+2*N < b+d := by
    by_contra h
    have e := only _ hright (by linarith [W.positive]) (le_of_not_gt h)
    rcases e with e | e <;> linarith [W.positive]
  rw [show 2*a-b = a-d by linarith, show 2*b-a = b+d by linarith]
  exact ⟨hleft,hl,hright,hr⟩

private theorem three_le {M : Finset ℝ} {a b c : ℝ}
    (ha : a ∈ M) (hb : b ∈ M) (hc : c ∈ M)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ M.card := by
  classical
  have hsub : ({a,b,c} : Finset ℝ) ⊆ M := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with h | h | h <;> subst y <;> assumption
  have hcard : ({a,b,c} : Finset ℝ).card = 3 := by
    simp [Finset.card_insert_of_notMem, hab, hac, hbc]
  have := Finset.card_le_card hsub
  omega

private theorem four_le {M : Finset ℝ} {a b c d : ℝ}
    (ha : a ∈ M) (hb : b ∈ M) (hc : c ∈ M) (hd : d ∈ M)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : 4 ≤ M.card := by
  classical
  have hsub : ({a,b,c,d} : Finset ℝ) ⊆ M := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with h | h | h | h <;> subst y <;> assumption
  have hcard : ({a,b,c,d} : Finset ℝ).card = 4 := by
    simp [Finset.card_insert_of_notMem, hab, hac, had, hbc, hbd, hcd]
  have := Finset.card_le_card hsub
  omega

/-- Four affine corner payments on each side: at most one side can collide.
This is the exact pruning invariant for a central K(2,2). -/
theorem rectangle_outer_union_ge_seven {L R : Finset ℝ} {a1 a2 b1 b2 : ℝ}
    (ha : a1 < a2) (hb : b1 < b2)
    (l11 : 2*a1-b1 ∈ L) (l12 : 2*a1-b2 ∈ L)
    (l21 : 2*a2-b1 ∈ L) (l22 : 2*a2-b2 ∈ L)
    (r11 : 2*b1-a1 ∈ R) (r12 : 2*b2-a1 ∈ R)
    (r21 : 2*b1-a2 ∈ R) (r22 : 2*b2-a2 ∈ R) :
    7 ≤ L.card+R.card := by
  by_cases he : b2-b1 = 2*(a2-a1)
  · have hl := three_le l12 l11 l21 (by linarith) (by linarith) (by linarith)
    have hr := four_le r11 r12 r21 r22
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    omega
  · have hl := four_le l11 l12 l21 l22
      (by linarith) (by linarith) (by intro h; apply he; linarith)
      (by linarith) (by linarith) (by linarith)
    have hr := three_le r21 r11 r12 (by linarith) (by linarith) (by linarith)
    omega

private theorem split_card {M : Finset ℝ} {x N : ℝ} (hN : 0 ≤ N) :
    (M.filter (fun y => y ≤ x+N)).card +
    (M.filter (fun y => x+N < y ∧ y ≤ x+2*N)).card +
    (M.filter (fun y => x+2*N < y)).card ≤ M.card := by
  classical
  let L := M.filter (fun y => y ≤ x+N)
  let C := M.filter (fun y => x+N < y ∧ y ≤ x+2*N)
  let R := M.filter (fun y => x+2*N < y)
  change L.card+C.card+R.card ≤ M.card
  have hi1 : L ∩ C = ∅ := by
    ext y
    simp only [L, C, mem_inter, mem_filter, Finset.notMem_empty, iff_false]
    intro h
    linarith [h.1.2,h.2.2.1]
  have hi2 : (L ∪ C) ∩ R = ∅ := by
    ext y
    simp only [L,C,R,mem_union,mem_inter,mem_filter,Finset.notMem_empty,iff_false]
    intro h
    rcases h.1 with h' | h'
    · linarith [h'.2,h.2.2]
    · linarith [h'.2.2,h.2.2]
  have h1 := card_union_add_card_inter L C
  have h2 := card_union_add_card_inter (L ∪ C) R
  rw [hi1,card_empty] at h1
  rw [hi2,card_empty] at h2
  have hsub : (L ∪ C) ∪ R ⊆ M := by
    intro y hy
    simp only [L,C,R,mem_union,mem_filter] at hy
    rcases hy with (h | h) | h <;> exact h.1
  have := card_le_card hsub
  omega

/-- The actual four rows in the open lattice window form an eleven-mark block.
Each ordered pair of lower and upper middle points is a consecutive middle
pair of one full row, with step equal to its difference. -/
theorem rectangle_window_ge_eleven {x N a1 a2 b1 b2 : ℝ}
    {M U11 U12 U21 U22 : Finset ℝ} {p11 p12 p21 p22 : ℝ}
    (ha : a1 < a2) (hab : a2 < b1) (hb : b1 < b2)
    (hal : x+N < a1) (hbu : b2 ≤ x+2*N)
    (w11 : FullRow x N (b1-a1) p11 U11) (w12 : FullRow x N (b2-a1) p12 U12)
    (w21 : FullRow x N (b1-a2) p21 U21) (w22 : FullRow x N (b2-a2) p22 U22)
    (c11 : U11.card ≤ 6) (c12 : U12.card ≤ 6)
    (c21 : U21.card ≤ 6) (c22 : U22.card ≤ 6)
    (a11 : a1 ∈ U11) (b11 : b1 ∈ U11) (a12 : a1 ∈ U12) (b12 : b2 ∈ U12)
    (a21 : a2 ∈ U21) (b21 : b1 ∈ U21) (a22 : a2 ∈ U22) (b22 : b2 ∈ U22)
    (s11 : U11 ⊆ M) (s12 : U12 ⊆ M) (s21 : U21 ⊆ M) (s22 : U22 ⊆ M) :
    11 ≤ M.card := by
  classical
  have h11 := middle_double_outer w11 c11 a11 b11 (by linarith) hal (by linarith) rfl
  have h12 := middle_double_outer w12 c12 a12 b12 (by linarith) hal hbu rfl
  have h21 := middle_double_outer w21 c21 a21 b21 hab (by linarith) (by linarith) rfl
  have h22 := middle_double_outer w22 c22 a22 b22 (by linarith) (by linarith) hbu rfl
  let L := M.filter (fun y => y ≤ x+N)
  let C := M.filter (fun y => x+N < y ∧ y ≤ x+2*N)
  let R := M.filter (fun y => x+2*N < y)
  have l11 : 2*a1-b1 ∈ L := mem_filter.mpr ⟨s11 h11.1,h11.2.1⟩
  have l12 : 2*a1-b2 ∈ L := mem_filter.mpr ⟨s12 h12.1,h12.2.1⟩
  have l21 : 2*a2-b1 ∈ L := mem_filter.mpr ⟨s21 h21.1,h21.2.1⟩
  have l22 : 2*a2-b2 ∈ L := mem_filter.mpr ⟨s22 h22.1,h22.2.1⟩
  have r11 : 2*b1-a1 ∈ R := mem_filter.mpr ⟨s11 h11.2.2.1,h11.2.2.2⟩
  have r12 : 2*b2-a1 ∈ R := mem_filter.mpr ⟨s12 h12.2.2.1,h12.2.2.2⟩
  have r21 : 2*b1-a2 ∈ R := mem_filter.mpr ⟨s21 h21.2.2.1,h21.2.2.2⟩
  have r22 : 2*b2-a2 ∈ R := mem_filter.mpr ⟨s22 h22.2.2.1,h22.2.2.2⟩
  have houter := rectangle_outer_union_ge_seven ha hb l11 l12 l21 l22 r11 r12 r21 r22
  have m1 : a1 ∈ C := mem_filter.mpr ⟨s11 a11,hal,by linarith⟩
  have m2 : a2 ∈ C := mem_filter.mpr ⟨s21 a21,by constructor <;> linarith⟩
  have m3 : b1 ∈ C := mem_filter.mpr ⟨s11 b11,by constructor <;> linarith⟩
  have m4 : b2 ∈ C := mem_filter.mpr ⟨s12 b12,by constructor <;> linarith⟩
  have hmid := four_le m1 m2 m3 m4
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hsum : L.card+C.card+R.card ≤ M.card :=
    split_card (by linarith [w11.positive,w11.step_le])
  omega

/-- Exact finite common-origin witness. Natural lattice marks are exactly
the multiples of a positive step in (26,50). -/
def witnessRow (d : ℕ) : Finset ℕ :=
  (Finset.range 50).filter (fun t => 26 < t ∧ d ∣ t)

theorem witness_rows :
    witnessRow 4 = {28,32,36,40,44,48} ∧
    witnessRow 5 = {30,35,40,45} ∧
    witnessRow 6 = {30,36,42,48} ∧
    witnessRow 7 = {28,35,42,49} := by decide +kernel

theorem witness_card :
    (witnessRow 4 ∪ witnessRow 5 ∪ witnessRow 6 ∪ witnessRow 7).card = 11 := by
  decide +kernel

theorem witness_middle_pairs :
    (witnessRow 4).filter (fun t => 34 < t ∧ t ≤ 42) = {36,40} ∧
    (witnessRow 5).filter (fun t => 34 < t ∧ t ≤ 42) = {35,40} ∧
    (witnessRow 6).filter (fun t => 34 < t ∧ t ≤ 42) = {36,42} ∧
    (witnessRow 7).filter (fun t => 34 < t ∧ t ≤ 42) = {35,42} := by decide +kernel

#print axioms FullRow.shift
#print axioms FullRow.gap_ge_step
#print axioms middle_double_straddles
#print axioms middle_double_exact
#print axioms middle_double_outer
#print axioms rectangle_outer_union_ge_seven
#print axioms rectangle_window_ge_eleven
#print axioms witness_rows
#print axioms witness_card
#print axioms witness_middle_pairs

end Tyler650
