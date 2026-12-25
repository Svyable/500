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

namespace Tyler650
open Finset
set_option maxHeartbeats 2000000

/-! The six-row rectangle normalization. Affine coordinates are integer pairs
(s,c), interpreted at t as s*t+c. The only exceptional t are exact rational
roots of the affine three-term progression equation. -/

abbrev Aff := ℤ × ℤ
abbrev APTriple := Aff × Aff × Aff

def affinePoints (v w : ℤ) : Finset Aff :=
  {(0,0), (0,2), (1,0), (1,v), (1,v+w),
   (-1,0), (-1,-v), (-1,-v-w), (-1,4), (-1,4-v), (-1,4-v-w),
   (2,0), (2,-2), (2,2*v), (2,2*v-2), (2,2*(v+w)), (2,2*(v+w)-2)}

def affineTriples (v w : ℤ) : Finset APTriple :=
  (affinePoints v w).product ((affinePoints v w).product (affinePoints v w))

def apDen (p : APTriple) : ℤ := 2*p.2.1.1-p.1.1-p.2.2.1
def apNum (p : APTriple) : ℤ := p.1.2+p.2.2.2-2*p.2.1.2
def affineGap (p : APTriple) : Aff := (p.2.1.1-p.1.1,p.2.1.2-p.1.2)

def canonGap (g : Aff) : Aff :=
  if 0 < g.1 ∨ (g.1 = 0 ∧ 0 < g.2) then g else (-g.1,-g.2)

def genericGaps (v w : ℤ) : Finset Aff :=
  ((affineTriples v w).filter fun p => p.1 ≠ p.2.1 ∧ apDen p = 0 ∧ apNum p = 0).image
    (fun p => canonGap (affineGap p))

def apRoot (p : APTriple) : ℚ := (apNum p : ℚ)/(apDen p : ℚ)

def exceptionalRoots (v w : ℤ) : Finset ℚ :=
  (((affineTriples v w).filter fun p => apDen p ≠ 0).image apRoot).filter
    (fun t => (v+w+2 : ℤ) < t)

def valQ (t : ℚ) (p : Aff) : ℚ := p.1*t+p.2

noncomputable def valR (t : ℝ) (p : Aff) : ℝ := p.1*t+p.2

def rationalGaps (v w : ℤ) (t : ℚ) : Finset ℚ :=
  ((affineTriples v w).filter fun p =>
    valQ t p.1 < valQ t p.2.1 ∧ 2*valQ t p.2.1 = valQ t p.1+valQ t p.2.2).image
    (fun p => valQ t p.2.1-valQ t p.1)

noncomputable def realGaps (v w : ℤ) (t : ℝ) : Finset ℝ :=
  ((affineTriples v w).filter fun p =>
    valR t p.1 < valR t p.2.1 ∧ 2*valR t p.2.1 = valR t p.1+valR t p.2.2).image
    (fun p => valR t p.2.1-valR t p.1)

def SpacingPattern (v w : ℤ) : Prop :=
  (v=4 ∧ w=4) ∨ (v=1 ∧ w=4) ∨ (v=4 ∧ w=1) ∨
  (v=1 ∧ w=3) ∨ (v=3 ∧ w=1)

/-- Pair-indexed table: the third point is determined, so the checker avoids
re-evaluating the full triple cube at every exceptional parameter. -/
def rationalPool (v w : ℤ) (t : ℚ) : Finset ℚ :=
  (affinePoints v w).image (valQ t)

def quickRationalGaps (v w : ℤ) (t : ℚ) : Finset ℚ :=
  (((rationalPool v w t).product (rationalPool v w t)).filter
    fun p => p.1<p.2 ∧ 2*p.2-p.1 ∈ rationalPool v w t).image (fun p => p.2-p.1)

theorem rationalGaps_sub_quick (v w : ℤ) (t : ℚ) :
    rationalGaps v w t ⊆ quickRationalGaps v w t := by
  intro y hy
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
  obtain ⟨hpt,hl,he⟩ := mem_filter.mp hp
  obtain ⟨ha,hbc⟩ := mem_product.mp hpt
  obtain ⟨hb,hc⟩ := mem_product.mp hbc
  refine mem_image.mpr ⟨(valQ t p.1,valQ t p.2.1),mem_filter.mpr ⟨?_,hl,?_⟩,rfl⟩
  · exact mem_product.mpr ⟨mem_image.mpr ⟨p.1,ha,rfl⟩,mem_image.mpr ⟨p.2.1,hb,rfl⟩⟩
  · have e : 2*valQ t p.2.1-valQ t p.1 = valQ t p.2.2 := by linarith
    rw [e]
    exact mem_image.mpr ⟨p.2.2,hc,rfl⟩

private theorem val_cast (t : ℚ) (p : Aff) :
    valR (t:ℝ) p = (valQ t p : ℝ) := by
  simp only [valR,valQ]
  push_cast
  rfl

private theorem realGaps_cast (v w : ℤ) (t : ℚ) :
    realGaps v w (t:ℝ) =
      (rationalGaps v w t).image (fun q : ℚ => (q:ℝ)) := by
  classical
  ext y
  constructor
  · intro hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    obtain ⟨hpt,hl,he⟩ := mem_filter.mp hp
    have hqL : valQ t p.1 < valQ t p.2.1 := by
      rw [val_cast,val_cast] at hl
      exact_mod_cast hl
    have hqE : 2*valQ t p.2.1 = valQ t p.1+valQ t p.2.2 := by
      rw [val_cast,val_cast,val_cast] at he
      exact_mod_cast he
    refine mem_image.mpr ⟨valQ t p.2.1-valQ t p.1, ?_, ?_⟩
    · exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hpt,hqL,hqE⟩,rfl⟩
    · simp only [val_cast,Rat.cast_sub]
  · intro hy
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨hpt,hl,he⟩ := mem_filter.mp hp
    refine mem_image.mpr ⟨p,mem_filter.mpr ⟨hpt,?_,?_⟩,?_⟩
    · rw [val_cast,val_cast]
      exact_mod_cast hl
    · rw [val_cast,val_cast,val_cast]
      exact_mod_cast he
    · simp only [val_cast,Rat.cast_sub]

private theorem root_of_AP {p : APTriple} {t : ℝ}
    (h : 2*valR t p.2.1 = valR t p.1+valR t p.2.2)
    (hd : apDen p ≠ 0) : t = (apRoot p : ℝ) := by
  have h0 : (apDen p : ℝ) ≠ 0 := by exact_mod_cast hd
  have he : (apDen p : ℝ)*t = (apNum p : ℝ) := by
    simp only [apDen,apNum]
    push_cast
    simp only [valR] at h
    linarith
  unfold apRoot
  push_cast
  apply (eq_div_iff h0).mpr
  linarith

private theorem gap_eval (t : ℝ) (p : APTriple) :
    valR t (affineGap p) = valR t p.2.1-valR t p.1 := by
  simp only [valR,affineGap]
  push_cast
  ring

private theorem canonical_abs (t : ℝ) (g : Aff) :
    |valR t (canonGap g)| = |valR t g| := by
  unfold canonGap
  split_ifs
  · rfl
  · have he : valR t (-g.1,-g.2) = -(valR t g) := by
      simp only [valR]
      push_cast
      ring
    rw [he,abs_neg]

/-- Exact transfer from the five finite rational tables to arbitrary real t.
The proof distinguishes an exceptional affine root from the identity class. -/
theorem normalized_gap_bound (v w : ℤ)
    (hgeneric : (genericGaps v w).card ≤ 8)
    (hexceptional : ∀ q ∈ exceptionalRoots v w, (rationalGaps v w q).card ≤ 12)
    (t : ℝ) (ht : (v+w+2 : ℤ) < t) : (realGaps v w t).card ≤ 12 := by
  classical
  by_cases hex : ∃ q ∈ exceptionalRoots v w, t = (q:ℝ)
  · obtain ⟨q,hq,rfl⟩ := hex
    rw [realGaps_cast]
    exact (Finset.card_image_le).trans (hexceptional q hq)
  · have hsub : realGaps v w t ⊆
        (genericGaps v w).image (fun g => |valR t g|) := by
      intro y hy
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hpt,hl,he⟩ := Finset.mem_filter.mp hp
      have hd : apDen p = 0 := by
        by_contra hd
        have heq := root_of_AP he hd
        apply hex
        refine ⟨apRoot p,mem_filter.mpr ⟨mem_image.mpr ⟨p,mem_filter.mpr ⟨hpt,hd⟩,rfl⟩,?_⟩,heq⟩
        rw [heq] at ht
        exact_mod_cast ht
      have hn : apNum p = 0 := by
        have hc : (apDen p:ℝ) = 0 := by exact_mod_cast hd
        have h0 : (apNum p:ℝ) = 0 := by
          simp only [apDen,apNum] at hc ⊢
          push_cast at hc ⊢
          simp only [valR] at he
          have hh := congrArg (fun r : ℝ => r*t) hc
          linarith
        exact_mod_cast h0
      have hne : p.1 ≠ p.2.1 := by
        intro e
        rw [e] at hl
        exact (lt_irrefl _ hl)
      refine mem_image.mpr ⟨canonGap (affineGap p),mem_image.mpr
        ⟨p,mem_filter.mpr ⟨hpt,hne,hd,hn⟩,rfl⟩,?_⟩
      rw [canonical_abs,gap_eval,abs_of_pos (sub_pos.mpr hl)]
    exact (card_le_card hsub).trans (Finset.card_image_le.trans (hgeneric.trans (by omega)))

end Tyler650

namespace Tyler650
open Finset

noncomputable def overlapCount (c v w : ℝ) : ℕ :=
  (if v=c then 1 else 0) + (if w=c then 1 else 0) + (if v+w=c then 1 else 0)

theorem normalized_overlap_le_two (v w : ℝ) (hv : 0<v) (hw : 0<w) :
    overlapCount 1 v w + overlapCount 4 v w ≤ 2 := by
  unfold overlapCount
  split_ifs <;> (first | omega | (exfalso; linarith))

/-- Distinct steps exclude any upper gap 2 in normalized coordinates.
Equality of the collision budget leaves precisely five spacing patterns. -/
theorem normalized_overlap_patterns (v w : ℝ) (hv : 0<v) (hw : 0<w)
    (hnvw : v+w≠2)
    (he : 2 ≤ overlapCount 1 v w + overlapCount 4 v w) :
    ∃ i j : ℤ, v=i ∧ w=j ∧ SpacingPattern i j := by
  classical
  by_cases h1 : v=1
  · have n1 : w≠1 := by intro h; apply hnvw; linarith
    have n2 : v+w≠1 := by linarith
    have n3 : v≠4 := by linarith
    by_cases h4 : w=4
    · exact ⟨1,4,by simpa using h1,by simpa using h4,by decide +kernel⟩
    by_cases h5 : v+w=4
    · exact ⟨1,3,by simpa using h1,by norm_num; linarith,by decide +kernel⟩
    simp only [overlapCount,if_pos h1,if_neg n1,if_neg n2,if_neg n3,if_neg h4,if_neg h5] at he
    omega
  · by_cases h4 : v=4
    · have n1 : v+w≠1 := by linarith
      have n2 : v+w≠4 := by linarith
      by_cases hw1 : w=1
      · exact ⟨4,1,by simpa using h4,by simpa using hw1,by decide +kernel⟩
      by_cases hw4 : w=4
      · exact ⟨4,4,by simpa using h4,by simpa using hw4,by decide +kernel⟩
      simp only [overlapCount,if_neg h1,if_neg hw1,if_neg n1,if_pos h4,if_neg hw4,if_neg n2] at he
      omega
    · by_cases hw1 : w=1
      · have n1 : w≠4 := by linarith
        have n2 : v+w≠1 := by linarith
        by_cases h5 : v+w=4
        · exact ⟨3,1,by norm_num; linarith,by simpa using hw1,by decide +kernel⟩
        simp only [overlapCount,if_neg h1,if_pos hw1,if_neg n2,if_neg h4,if_neg n1,if_neg h5] at he
        omega
      · by_cases hw4 : w=4
        · have n1 : v+w≠1 := by linarith
          have n2 : v+w≠4 := by linarith
          simp only [overlapCount,if_neg h1,if_neg hw1,if_neg n1,if_neg h4,if_pos hw4,if_neg n2] at he
          omega
        · by_cases hsum : v+w=1
          · have n : v+w≠4 := by linarith
            simp only [overlapCount,if_neg h1,if_neg hw1,if_pos hsum,if_neg h4,if_neg hw4,if_neg n] at he
            omega
          · by_cases hsum4 : v+w=4
            · simp only [overlapCount,if_neg h1,if_neg hw1,if_neg hsum,if_neg h4,if_neg hw4,if_pos hsum4] at he
              omega
            · simp only [overlapCount,if_neg h1,if_neg hw1,if_neg hsum,if_neg h4,if_neg hw4,if_neg hsum4] at he
              omega

end Tyler650

#print axioms Tyler650.rationalGaps_sub_quick
#print axioms Tyler650.normalized_gap_bound
#print axioms Tyler650.normalized_overlap_le_two
#print axioms Tyler650.normalized_overlap_patterns

namespace Tyler650
open Finset

/-- Exact collision count for the union of a three-mark set and its translate. -/
theorem shifted_triple_union (c v w : ℝ) (hc : 0<c) (hv : 0<v) (hw : 0<w) :
    ({0,v,v+w,c,v+c,v+w+c} : Finset ℝ).card + overlapCount c v w = 6 := by
  classical
  let A : Finset ℝ := {0,v,v+w}
  let B : Finset ℝ := {c,v+c,v+w+c}
  have hA : A.card = 3 := by
    simp [A, Finset.card_insert_of_notMem, show (0:ℝ)≠v by linarith,
      show (0:ℝ)≠v+w by linarith, show v≠v+w by linarith]
  have hB : B.card = 3 := by
    simp [B, Finset.card_insert_of_notMem, show c≠v+c by linarith,
      show c≠v+w+c by linarith, show v+c≠v+w+c by linarith]
  have h0 : (0:ℝ) ∉ B := by
    simp [B,show (0:ℝ)≠c by linarith,show (0:ℝ)≠v+c by linarith,
      show (0:ℝ)≠v+w+c by linarith]
  have h1 : v ∈ B ↔ v=c := by
    simp [B,show v≠v+c by linarith,show v≠v+w+c by linarith]
  have h2 : v+w ∈ B ↔ v+w=c ∨ w=c := by
    have e : v+w=v+c ↔ w=c := by constructor <;> intro h <;> linarith
    simp [B,e,show v+w≠v+w+c by linarith]
  have hfilter : A ∩ B = A.filter (fun x => x∈B) := by
    ext x
    simp
  have hcount : (A∩B).card = overlapCount c v w := by
    rw [hfilter]
    simp only [A,Finset.filter_insert,if_neg h0,Finset.filter_singleton,h1,h2]
    by_cases e1 : v=c
    · have e3 : v+w≠c := by linarith
      by_cases e2 : w=c
      · simp only [overlapCount,if_pos e1,if_pos e2,if_neg e3,if_pos (Or.inr e2 : v+w=c ∨ w=c)]
        simp [Finset.card_insert_of_notMem,show v≠v+w by linarith]
      · have e23 : ¬(v+w=c ∨ w=c) := by rintro (h|h); exact e3 h; exact e2 h
        simp only [overlapCount,if_pos e1,if_neg e2,if_neg e3,if_neg e23]
        simp
    · by_cases e2 : w=c
      · have e3 : v+w≠c := by linarith
        simp only [overlapCount,if_neg e1,if_pos e2,if_neg e3,if_pos (Or.inr e2 : v+w=c ∨ w=c)]
        simp
      · by_cases e3 : v+w=c
        · simp only [overlapCount,if_neg e1,if_neg e2,if_pos e3,if_pos (Or.inl e3 : v+w=c ∨ w=c)]
          simp
        · have e23 : ¬(v+w=c ∨ w=c) := by rintro (h|h); exact e3 h; exact e2 h
          simp only [overlapCount,if_neg e1,if_neg e2,if_neg e3,if_neg e23]
          simp
  have hu : A∪B = ({0,v,v+w,c,v+c,v+w+c}:Finset ℝ) := by
    ext x
    simp [A,B] <;> tauto
  have H := card_union_add_card_inter A B
  rw [hA,hB,hu,hcount] at H
  exact H

noncomputable def lowerMarks (t v w : ℝ) : Finset ℝ :=
  {-t,-t-v,-t-v-w,4-t,4-t-v,4-t-v-w}

noncomputable def middleMarks (t v w : ℝ) : Finset ℝ :=
  {0,2,t,t+v,t+v+w}

noncomputable def upperMarks (t v w : ℝ) : Finset ℝ :=
  {2*t,2*t-2,2*t+2*v,2*t+2*v-2,2*t+2*(v+w),2*t+2*(v+w)-2}

noncomputable def normalizedPool (t v w : ℝ) : Finset ℝ :=
  lowerMarks t v w ∪ middleMarks t v w ∪ upperMarks t v w

theorem lower_card_exact (t v w : ℝ) (hv : 0<v) (hw : 0<w) :
    (lowerMarks t v w).card + overlapCount 4 v w = 6 := by
  classical
  let S : Finset ℝ := {0,v,v+w,4,v+4,v+w+4}
  have hs : S.image (fun a => 4-t-a) = lowerMarks t v w := by
    ext z
    simp only [S,lowerMarks,Finset.image_insert,Finset.image_singleton,mem_insert,mem_singleton]
    rw [show 4-t-(0:ℝ)=4-t by ring,show 4-t-(v+w)=4-t-v-w by ring,
      show 4-t-4 = -t by ring,show 4-t-(v+4) = -t-v by ring,
      show 4-t-(v+w+4) = -t-v-w by ring]
    tauto
  have hcard : (S.image (fun a => 4-t-a)).card = S.card :=
    Finset.card_image_of_injective _ (by intro a b h; linarith)
  rw [hs] at hcard
  rw [hcard]
  exact shifted_triple_union 4 v w (by norm_num) hv hw

theorem upper_card_exact (t v w : ℝ) (hv : 0<v) (hw : 0<w) :
    (upperMarks t v w).card + overlapCount 1 v w = 6 := by
  classical
  let S : Finset ℝ := {0,v,v+w,1,v+1,v+w+1}
  have hs : S.image (fun a => 2*t+2*a-2) = upperMarks t v w := by
    ext z
    simp only [S,upperMarks,Finset.image_insert,Finset.image_singleton,mem_insert,mem_singleton]
    rw [show 2*t+2*(0:ℝ)-2=2*t-2 by ring,
      show 2*t+2*(1:ℝ)-2=2*t by ring,
      show 2*t+2*(v+1)-2=2*t+2*v by ring,
      show 2*t+2*(v+w+1)-2=2*t+2*(v+w) by ring]
    tauto
  have hcard : (S.image (fun a => 2*t+2*a-2)).card = S.card :=
    Finset.card_image_of_injective _ (by intro a b h; linarith)
  rw [hs] at hcard
  rw [hcard]
  exact shifted_triple_union 1 v w (by norm_num) hv hw

/-- The exact normalized geometric accounting identity: 17 charges less
the two outer collision ledgers. -/
theorem normalized_pool_card_exact (t v w : ℝ) (hv : 0<v) (hw : 0<w)
    (hL : 4<t) (hR : v+w+2<t) :
    (normalizedPool t v w).card + overlapCount 1 v w + overlapCount 4 v w = 17 := by
  classical
  let L := lowerMarks t v w
  let C := middleMarks t v w
  let R := upperMarks t v w
  have hc : C.card=5 := by
    simp [C,middleMarks,Finset.card_insert_of_notMem,
      show (0:ℝ)≠2 by norm_num, show (0:ℝ)≠t by linarith,
      show (0:ℝ)≠t+v by linarith, show (0:ℝ)≠t+v+w by linarith,
      show (2:ℝ)≠t by linarith,show (2:ℝ)≠t+v by linarith,
      show (2:ℝ)≠t+v+w by linarith,show t≠t+v by linarith,
      show t≠t+v+w by linarith,show t+v≠t+v+w by linarith]
  have hl : ∀ z ∈ L, z<0 := by
    intro z hz
    simp only [L,lowerMarks,mem_insert,mem_singleton] at hz
    rcases hz with h | h | h | h | h | h <;> rw [h] <;> linarith
  have hm : ∀ z ∈ C, 0≤z ∧ z≤t+v+w := by
    intro z hz
    simp only [C,middleMarks,mem_insert,mem_singleton] at hz
    rcases hz with h | h | h | h | h <;> rw [h] <;> constructor <;> linarith
  have hr : ∀ z ∈ R, t+v+w<z := by
    intro z hz
    simp only [R,upperMarks,mem_insert,mem_singleton] at hz
    rcases hz with h | h | h | h | h | h <;> rw [h] <;> linarith
  have hi1 : L∩C=∅ := by
    ext z
    simp only [mem_inter,Finset.notMem_empty,iff_false]
    intro hz
    linarith [hl z hz.1,(hm z hz.2).1]
  have hi2 : (L∪C)∩R=∅ := by
    ext z
    simp only [mem_inter,mem_union,Finset.notMem_empty,iff_false]
    intro hz
    rcases hz.1 with hz' | hz'
    · linarith [hl z hz',hr z hz.2]
    · linarith [(hm z hz').2,hr z hz.2]
  have h1 := card_union_add_card_inter L C
  have h2 := card_union_add_card_inter (L∪C) R
  rw [hi1,card_empty,hc] at h1
  rw [hi2,card_empty] at h2
  have h3 := lower_card_exact t v w hv hw
  have h4 := upper_card_exact t v w hv hw
  change L.card+overlapCount 4 v w=6 at h3
  change R.card+overlapCount 1 v w=6 at h4
  change ((L∪C)∪R).card+overlapCount 1 v w+overlapCount 4 v w=17
  omega

theorem normalized_pool_ge_fifteen (t v w : ℝ) (hv : 0<v) (hw : 0<w)
    (hL : 4<t) (hR : v+w+2<t) : 15 ≤ (normalizedPool t v w).card := by
  have h := normalized_pool_card_exact t v w hv hw hL hR
  have h' := normalized_overlap_le_two v w hv hw
  omega

end Tyler650

#print axioms Tyler650.shifted_triple_union
#print axioms Tyler650.lower_card_exact
#print axioms Tyler650.upper_card_exact
#print axioms Tyler650.normalized_pool_card_exact
#print axioms Tyler650.normalized_pool_ge_fifteen

namespace Tyler650
open Finset

theorem normalized_pool_image (t : ℝ) (v w : ℤ) :
    normalizedPool t v w = (affinePoints v w).image (valR t) := by
  classical
  ext y
  simp only [normalizedPool,lowerMarks,middleMarks,upperMarks,affinePoints,
    mem_union,Finset.image_insert,Finset.image_singleton,mem_insert,mem_singleton,valR]
  push_cast
  ring_nf; tauto

theorem normalized_step_gap (t : ℝ) (v w : ℤ) {a b c : ℝ}
    (ha : a∈normalizedPool t v w) (hb : b∈normalizedPool t v w)
    (hc : c∈normalizedPool t v w)
    (hab : a<b) (he : 2*b=a+c) :
    b-a∈realGaps v w t := by
  rw [normalized_pool_image] at ha hb hc
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hc
  apply mem_image.mpr
  refine ⟨(i,j,k),mem_filter.mpr ⟨?_,hab,he⟩,rfl⟩
  exact mem_product.mpr ⟨hi,mem_product.mpr ⟨hj,hk⟩⟩

/-- A saturated normalized six-row rectangle permits at most thirteen distinct
candidate step labels, including one possibly aligned exceptional label.
The full rows enter the normalized certificate through their contained triples. -/
theorem normalized_rectangle_label_bound {P D : Finset ℝ} {t v w aligned : ℝ}
    (hv : 0<v) (hw : 0<w) (hL : 4<t) (hR : v+w+2<t)
    (hnvw : v+w≠2)
    (hpool : normalizedPool t v w ⊆ P) (hcard : P.card ≤ 15)
    (htable : ∀ i j : ℤ, SpacingPattern i j → (genericGaps i j).card ≤ 8 ∧
      ∀ q ∈ exceptionalRoots i j, (rationalGaps i j q).card ≤ 12)
    (hlabels : ∀ d∈D, d=aligned ∨
      ∃ a∈P, ∃ b∈P, ∃ c∈P, a<b ∧ 2*b=a+c ∧ d=b-a) :
    D.card ≤ 13 := by
  classical
  have hg := normalized_pool_ge_fifteen t v w hv hw hL hR
  have hle := card_le_card hpool
  have hEq : normalizedPool t v w = P :=
    Finset.eq_of_subset_of_card_le hpool (by omega)
  have hc := normalized_pool_card_exact t v w hv hw hL hR
  have htwo : 2 ≤ overlapCount 1 v w + overlapCount 4 v w := by omega
  obtain ⟨i,j,hi,hj,hpat⟩ := normalized_overlap_patterns v w hv hw hnvw htwo
  rw [hi,hj] at hR hEq
  have hR' : ((i+j+2:ℤ):ℝ) < t := by push_cast; exact hR
  have hp := htable i j hpat
  have hgap := normalized_gap_bound i j hp.1 hp.2 t hR'
  have hsub : D ⊆ insert aligned (realGaps i j t) := by
    intro d hd
    rcases hlabels d hd with h | h
    · rw [h]; exact mem_insert_self _ _
    · obtain ⟨a,ha,b,hb,c,hc,hab,he,rfl⟩ := h
      rw [←hEq] at ha hb hc
      exact mem_insert_of_mem (normalized_step_gap t i j ha hb hc hab he)
  have hbound := card_le_card hsub
  by_cases ha : aligned∈realGaps i j t
  · rw [Finset.insert_eq_of_mem ha] at hbound
    omega
  · rw [Finset.card_insert_of_notMem ha] at hbound
    omega

end Tyler650

#print axioms Tyler650.normalized_pool_image
#print axioms Tyler650.normalized_step_gap
#print axioms Tyler650.normalized_rectangle_label_bound
