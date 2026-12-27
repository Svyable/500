import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The first ambiguity for binary row/column moments

An exact finite classification for moments of degree zero, one and two.
The classical one-dimensional switching pair is documented by Ghiglione
(2019). Barton's complementary eight-by-eight example motivates the separate
full-complement boundary. This is an independent implementation.
-/

namespace MomentTomography

open Finset
open scoped BigOperators

/-- Moment of a signed row on consecutive indices starting at zero. -/
def moment {n : ℕ} (v : Fin n → ℤ) (d : ℕ) : ℤ :=
  ∑ i, v i * (i.val : ℤ) ^ d

/-- All three measured moments vanish. -/
def ZeroMoments {n : ℕ} (v : Fin n → ℤ) : Prop :=
  moment v 0 = 0 ∧ moment v 1 = 0 ∧ moment v 2 = 0

def Ternary {n : ℕ} (v : Fin n → ℤ) : Prop :=
  ∀ i, -1 ≤ v i ∧ v i ≤ 1

/-- The classical length-seven switching vector. -/
def a (i : Fin 7) : ℤ :=
  if i = 0 ∨ i = 4 ∨ i = 5 then 1 else if i = 3 then 0 else -1

theorem a_zero : ZeroMoments a := by
  unfold ZeroMoments
  decide

theorem a_zero_iff (i : Fin 7) : a i = 0 ↔ i = 3 := by
  fin_cases i <;> decide

theorem a_ternary : Ternary a := by
  unfold Ternary
  decide

theorem cubic_a : moment a 3 = -36 := by decide

theorem moment_zero (n d : ℕ) : moment (0 : Fin n → ℤ) d = 0 := by
  simp [moment]

theorem moment_scale {n : ℕ} (c : ℤ) (v : Fin n → ℤ) (d : ℕ) :
    moment (fun i => c * v i) d = c * moment v d := by
  simp [moment, mul_assoc, mul_sum]

theorem moments_scale {n : ℕ} (c : ℤ) (v : Fin n → ℤ) (h : ZeroMoments v) :
    ZeroMoments (fun i => c * v i) := by
  rcases h with ⟨h0, h1, h2⟩
  exact ⟨by rw [moment_scale, h0, mul_zero],
    by rw [moment_scale, h1, mul_zero], by rw [moment_scale, h2, mul_zero]⟩

private theorem three (x : ℤ) (h : -1 ≤ x ∧ x ≤ 1) :
    x = -1 ∨ x = 0 ∨ x = 1 := by omega

set_option maxHeartbeats 2000000 in
/-- All ternary length-seven vectors killed by the three moments, exactly.
Only the last four entries are branched over: the three linear moment
equations determine the first three. -/
theorem classify7 (v : Fin 7 → ℤ) (ht : Ternary v) :
    ZeroMoments v ↔ v = 0 ∨ v = a ∨ v = -a := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    norm_num [moment, Fin.sum_univ_succ] at h0 h1 h2
    have b0 := ht 0
    have b1 := ht 1
    have b2 := ht 2
    have hpattern :
        (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 ∧ v 4 = 0 ∧ v 5 = 0 ∧ v 6 = 0) ∨
        (v 0 = 1 ∧ v 1 = -1 ∧ v 2 = -1 ∧ v 3 = 0 ∧ v 4 = 1 ∧ v 5 = 1 ∧ v 6 = -1) ∨
        (v 0 = -1 ∧ v 1 = 1 ∧ v 2 = 1 ∧ v 3 = 0 ∧ v 4 = -1 ∧ v 5 = -1 ∧ v 6 = 1) := by
      rcases three (v 3) (ht 3) with h3 | h3 | h3 <;>
        rcases three (v 4) (ht 4) with h4 | h4 | h4 <;>
        rcases three (v 5) (ht 5) with h5 | h5 | h5 <;>
        rcases three (v 6) (ht 6) with h6 | h6 | h6 <;> omega
    rcases hpattern with hh | hh | hh
    · left
      rcases hh with ⟨e0, e1, e2, e3, e4, e5, e6⟩
      funext i
      fin_cases i <;> assumption
    · right; left
      rcases hh with ⟨e0, e1, e2, e3, e4, e5, e6⟩
      funext i
      fin_cases i <;> first
        | exact e0 | exact e1 | exact e2 | exact e3 | exact e4 | exact e5 | exact e6
    · right; right
      rcases hh with ⟨e0, e1, e2, e3, e4, e5, e6⟩
      funext i
      fin_cases i <;> first
        | exact e0 | exact e1 | exact e2 | exact e3 | exact e4 | exact e5 | exact e6
  · rintro (rfl | rfl | rfl)
    · exact ⟨moment_zero _ _, moment_zero _ _, moment_zero _ _⟩
    · exact a_zero
    · have he : -a = (fun i => (-1 : ℤ) * a i) := by
        funext i
        change -(a i) = (-1 : ℤ) * a i
        simp
      rw [he]
      exact moments_scale (-1) a a_zero

/-- Zero extension to the length-seven grid. -/
def pad {n : ℕ} (v : Fin n → ℤ) (i : Fin 7) : ℤ :=
  if h : i.val < n then v ⟨i.val, h⟩ else 0

theorem moment_pad {n : ℕ} (hn : n ≤ 7) (v : Fin n → ℤ) (d : ℕ) :
    moment (pad v) d = moment v d := by
  classical
  let S : Finset (Fin 7) := univ.map (Fin.castLEEmb hn)
  have hmem (i : Fin 7) : i ∈ S ↔ i.val < n := by
    constructor
    · intro hi
      obtain ⟨j, -, rfl⟩ := mem_map.mp hi
      exact j.isLt
    · intro hi
      exact mem_map.mpr ⟨⟨i.val, hi⟩, mem_univ _, Fin.ext rfl⟩
  unfold moment
  calc
    _ = ∑ i ∈ S, pad v i * (i.val : ℤ) ^ d := by
      symm
      apply sum_subset (subset_univ _)
      intro i _ hi
      have hh : ¬ i.val < n := fun h => hi ((hmem i).2 h)
      simp [pad, hh]
    _ = _ := by
      unfold S
      rw [sum_map]
      apply sum_congr rfl
      intro i _
      simp [pad, Fin.castLEEmb, Fin.castLE]

/-- Every shorter consecutive vector is determined by the three moments. -/
theorem shorter_unique {n : ℕ} (hn : n < 7) (v : Fin n → ℤ)
    (ht : Ternary v) (hz : ZeroMoments v) : v = 0 := by
  have hpT : Ternary (pad v) := by
    intro i
    unfold pad
    split
    · exact ht _
    · decide
  rcases hz with ⟨h0, h1, h2⟩
  have hpZ : ZeroMoments (pad v) :=
    ⟨by rw [moment_pad hn.le, h0], by rw [moment_pad hn.le, h1],
      by rw [moment_pad hn.le, h2]⟩
  have hp6 : pad v 6 = 0 := by
    have hh : ¬ 6 < n := by omega
    simp [pad, hh]
  have hp : pad v = 0 := by
    rcases (classify7 _ hpT).1 hpZ with h | h | h
    · exact h
    · have hh := congrFun h 6
      rw [hp6] at hh
      change (0 : ℤ) = -1 at hh
      omega
    · have hh := congrFun h 6
      rw [hp6] at hh
      change (0 : ℤ) = 1 at hh
      omega
  funext i
  have h := congrFun hp (Fin.castLEEmb hn.le i)
  simpa [pad, Fin.castLEEmb, Fin.castLE] using h

/-- The binary value of a cell. -/
def bit (x : Bool) : ℤ := if x then 1 else 0

abbrev Grid (m n : ℕ) := Fin m → Fin n → Bool

/-- Signed difference of two binary grids. -/
def diff {m n : ℕ} (P Q : Grid m n) (i : Fin m) (j : Fin n) : ℤ :=
  bit (P i j) - bit (Q i j)

theorem diff_ternary {m n : ℕ} (P Q : Grid m n) (i : Fin m) (j : Fin n) :
    -1 ≤ diff P Q i j ∧ diff P Q i j ≤ 1 := by
  unfold diff
  cases P i j <;> cases Q i j <;> decide

theorem diff_cell_zero {m n : ℕ} (P Q : Grid m n) (i : Fin m) (j : Fin n) :
    diff P Q i j = 0 ↔ P i j = Q i j := by
  unfold diff
  cases P i j <;> cases Q i j <;> decide

theorem diff_zero_iff {m n : ℕ} (P Q : Grid m n) : diff P Q = 0 ↔ P = Q := by
  constructor
  · intro h
    funext i j
    exact (diff_cell_zero P Q i j).1 (congrFun (congrFun h i) j)
  · intro h
    subst Q
    funext i j
    simp [diff]

theorem moment_sub {n : ℕ} (u v : Fin n → ℤ) (d : ℕ) :
    moment (fun i => u i - v i) d = moment u d - moment v d := by
  simp [moment, sub_mul, sum_sub_distrib]

/-- The vanishing signed row/column report. -/
def SameReports {m n : ℕ} (P Q : Grid m n) : Prop :=
  (∀ i, ZeroMoments (diff P Q i)) ∧ (∀ j, ZeroMoments (fun i => diff P Q i j))

/-- This is exactly the equality of actual measured row and column moments. -/
theorem sameReports_iff {m n : ℕ} (P Q : Grid m n) :
    SameReports P Q ↔
      (∀ i d, d ≤ 2 → moment (fun j => bit (P i j)) d = moment (fun j => bit (Q i j)) d) ∧
      (∀ j d, d ≤ 2 → moment (fun i => bit (P i j)) d = moment (fun i => bit (Q i j)) d) := by
  have hrow (i : Fin m) (d : ℕ) :
      moment (diff P Q i) d = moment (fun j => bit (P i j)) d -
        moment (fun j => bit (Q i j)) d := moment_sub _ _ _
  have hcol (j : Fin n) (d : ℕ) :
      moment (fun i => diff P Q i j) d = moment (fun i => bit (P i j)) d -
        moment (fun i => bit (Q i j)) d := moment_sub _ _ _
  constructor
  · rintro ⟨hr, hc⟩
    constructor
    · intro i d hd
      have hz := hr i
      unfold ZeroMoments at hz
      have e : d = 0 ∨ d = 1 ∨ d = 2 := by omega
      rcases e with rfl | rfl | rfl
      · exact sub_eq_zero.mp ((hrow i 0).symm.trans hz.1)
      · exact sub_eq_zero.mp ((hrow i 1).symm.trans hz.2.1)
      · exact sub_eq_zero.mp ((hrow i 2).symm.trans hz.2.2)
    · intro j d hd
      have hz := hc j
      unfold ZeroMoments at hz
      have e : d = 0 ∨ d = 1 ∨ d = 2 := by omega
      rcases e with rfl | rfl | rfl
      · exact sub_eq_zero.mp ((hcol j 0).symm.trans hz.1)
      · exact sub_eq_zero.mp ((hcol j 1).symm.trans hz.2.1)
      · exact sub_eq_zero.mp ((hcol j 2).symm.trans hz.2.2)
  · rintro ⟨hr, hc⟩
    constructor
    · intro i
      exact ⟨(hrow i 0).trans (sub_eq_zero.mpr (hr i 0 (by decide))),
        (hrow i 1).trans (sub_eq_zero.mpr (hr i 1 (by decide))),
        (hrow i 2).trans (sub_eq_zero.mpr (hr i 2 (by decide)))⟩
    · intro j
      exact ⟨(hcol j 0).trans (sub_eq_zero.mpr (hc j 0 (by decide))),
        (hcol j 1).trans (sub_eq_zero.mpr (hc j 1 (by decide))),
        (hcol j 2).trans (sub_eq_zero.mpr (hc j 2 (by decide)))⟩

/-- Rectangles with either side shorter than seven are identifiable. -/
theorem rectangle_unique {m n : ℕ} (P Q : Grid m n)
    (hs : m < 7 ∨ n < 7) (h : SameReports P Q) : P = Q := by
  apply (diff_zero_iff P Q).1
  funext i j
  rcases hs with hm | hn
  · exact congrFun (shorter_unique hm _ (fun k => diff_ternary P Q k j) (h.2 j)) i
  · exact congrFun (shorter_unique hn _ (diff_ternary P Q i) (h.1 i)) j

/-- Outer product of two signed vectors. -/
def outer {m n : ℕ} (u : Fin m → ℤ) (v : Fin n → ℤ) (i : Fin m) (j : Fin n) : ℤ :=
  u i * v j

theorem rank_one7 (P Q : Grid 7 7) (h : SameReports P Q) :
    diff P Q = 0 ∨ diff P Q = outer a a ∨ diff P Q = -(outer a a) := by
  have hrow (i j : Fin 7) : diff P Q i j = diff P Q i 0 * a j := by
    rcases (classify7 (diff P Q i) (diff_ternary P Q i)).1 (h.1 i) with hh | hh | hh
    · rw [hh]; simp
    · rw [hh]; simp [show a 0 = 1 by decide]
    · rw [hh]; simp [show a 0 = 1 by decide]
  rcases (classify7 (fun i => diff P Q i 0) (fun i => diff_ternary P Q i 0)).1
      (h.2 0) with hh | hh | hh
  · left
    funext i j
    rw [hrow]
    have e := congrFun hh i
    simp [e]
  · right; left
    funext i j
    rw [hrow]
    exact congrArg (fun z : ℤ => z * a j) (congrFun hh i)
  · right; right
    funext i j
    rw [hrow]
    have e := congrFun hh i
    simp [outer, e]

/-- Positive and negative entries of an outer product give binary witnesses. -/
def positiveGrid {m n : ℕ} (u : Fin m → ℤ) (v : Fin n → ℤ) : Grid m n :=
  fun i j => decide (0 < outer u v i j)

def negativeGrid {m n : ℕ} (u : Fin m → ℤ) (v : Fin n → ℤ) : Grid m n :=
  fun i j => decide (outer u v i j < 0)

theorem diff_witness {m n : ℕ} (u : Fin m → ℤ) (v : Fin n → ℤ)
    (hu : Ternary u) (hv : Ternary v) :
    diff (positiveGrid u v) (negativeGrid u v) = outer u v := by
  funext i j
  rcases three (u i) (hu i) with h | h | h <;>
    rcases three (v j) (hv j) with g | g | g <;>
    simp [diff, positiveGrid, negativeGrid, outer, bit, h, g]

theorem witness_reports {m n : ℕ} (u : Fin m → ℤ) (v : Fin n → ℤ)
    (hu : Ternary u) (hv : Ternary v) (hU : ZeroMoments u) (hV : ZeroMoments v) :
    SameReports (positiveGrid u v) (negativeGrid u v) := by
  unfold SameReports
  rw [diff_witness u v hu hv]
  constructor
  · intro i
    exact moments_scale (u i) v hV
  · intro j
    simpa [outer, mul_comm] using moments_scale (v j) u hU

theorem witness7_distinct : positiveGrid a a ≠ negativeGrid a a := by
  intro e
  have hh := congrFun (congrFun e 0) 0
  change true = false at hh
  contradiction

theorem witness7 : SameReports (positiveGrid a a) (negativeGrid a a) :=
  witness_reports a a a_ternary a_ternary a_zero a_zero

theorem outer7_zero_iff (i j : Fin 7) : outer a a i j = 0 ↔ i = 3 ∨ j = 3 := by
  simp [outer, mul_eq_zero, a_zero_iff]

/-- The exact single-cell identification criterion. -/
theorem fixed_cell_iff (i j : Fin 7) :
    (∀ P Q : Grid 7 7, SameReports P Q → P i j = Q i j → P = Q) ↔
      i ≠ 3 ∧ j ≠ 3 := by
  constructor
  · intro h
    have hnot : ¬ (i = 3 ∨ j = 3) := by
      intro hh
      have hd := (outer7_zero_iff i j).2 hh
      have he : positiveGrid a a i j = negativeGrid a a i j := by
        apply (diff_cell_zero _ _ i j).1
        rw [diff_witness a a a_ternary a_ternary, hd]
      exact witness7_distinct (h _ _ witness7 he)
    exact ⟨fun hi => hnot (Or.inl hi), fun hj => hnot (Or.inr hj)⟩
  · rintro ⟨hi, hj⟩ P Q hr he
    have hnon : outer a a i j ≠ 0 := by
      intro e
      exact ((outer7_zero_iff i j).1 e).elim hi hj
    have hd := (diff_cell_zero P Q i j).2 he
    rcases rank_one7 P Q hr with hz | hp | hn
    · exact (diff_zero_iff P Q).1 hz
    · rw [hp] at hd
      exact (hnon hd).elim
    · rw [hn] at hd
      exact (hnon (neg_eq_zero.mp hd)).elim

/-- A separate all-nonzero switching vector at side eight. -/
def b (i : Fin 8) : ℤ :=
  if i = 0 ∨ i = 3 ∨ i = 5 ∨ i = 6 then 1 else -1

theorem b_zero : ZeroMoments b := by
  unfold ZeroMoments
  decide

theorem b_ternary : Ternary b := by
  unfold Ternary
  decide

theorem b_nonzero (i : Fin 8) : b i ≠ 0 := by
  fin_cases i <;> decide

/-- No nonempty square of side less than eight has an everywhere complementary
binary collision. The seven-grid switching vectors have a zero middle line. -/
theorem no_smaller_complement {n : ℕ} (hn : 0 < n) (hs : n < 8) (P Q : Grid n n)
    (hr : SameReports P Q) : ¬ ∀ i j, P i j ≠ Q i j := by
  intro h
  by_cases hlt : n < 7
  · have e := rectangle_unique P Q (Or.inl hlt) hr
    let i : Fin n := ⟨0, hn⟩
    exact h i i (congrFun (congrFun e i) i)
  · have e : n = 7 := by omega
    subst n
    have hzero : diff P Q 3 0 = 0 := by
      rcases rank_one7 P Q hr with he | he | he <;> rw [he] <;> decide
    exact h 3 0 ((diff_cell_zero P Q 3 0).1 hzero)

theorem complement8 :
    SameReports (positiveGrid b b) (negativeGrid b b) ∧
      ∀ i j, positiveGrid b b i j ≠ negativeGrid b b i j := by
  refine ⟨witness_reports b b b_ternary b_ternary b_zero b_zero, ?_⟩
  intro i j h
  have hd : diff (positiveGrid b b) (negativeGrid b b) i j = 0 :=
    (diff_cell_zero _ _ i j).2 h
  rw [diff_witness b b b_ternary b_ternary] at hd
  exact (mul_ne_zero (b_nonzero i) (b_nonzero j)) hd

#print axioms a_zero
#print axioms a_zero_iff
#print axioms a_ternary
#print axioms cubic_a
#print axioms moment_zero
#print axioms moment_scale
#print axioms moments_scale
#print axioms classify7
#print axioms moment_pad
#print axioms shorter_unique
#print axioms diff_ternary
#print axioms diff_cell_zero
#print axioms diff_zero_iff
#print axioms moment_sub
#print axioms sameReports_iff
#print axioms rectangle_unique
#print axioms rank_one7
#print axioms diff_witness
#print axioms witness_reports
#print axioms witness7_distinct
#print axioms witness7
#print axioms outer7_zero_iff
#print axioms fixed_cell_iff
#print axioms b_zero
#print axioms b_ternary
#print axioms b_nonzero
#print axioms no_smaller_complement
#print axioms complement8

end MomentTomography
