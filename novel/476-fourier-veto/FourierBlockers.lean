import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace RotaVetoLeap

set_option linter.unnecessarySeqFocus false
open Matrix

/-- The six normalized Fourier blockers, ordered by lexicographic placement. -/
def blocker {K : Type*} [Field K] (w : K) (i : Fin 6) : Fin 3 → K :=
  ![![1, w ^ 2, w ^ 2],
    ![1, w, w],
    ![1, w ^ 2, 1],
    ![1, 1, w],
    ![1, w, 1],
    ![1, 1, w ^ 2]] i

def rows {K : Type*} [Field K] (w : K) (a b c : Fin 6) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of ![blocker w a, blocker w b, blocker w c]

/-- Any three distinct Fourier blockers form a basis. This is the simultaneous
obstruction needed to separate a whole-permutation veto from a cell veto. -/
theorem three_blocker_det {K : Type*} [Field K] {w : K}
    (h : w ^ 2 + w + 1 = 0) (hw : w ≠ 1) {a b c : Fin 6}
    (hab : a < b) (hbc : b < c) : (rows w a b c).det ≠ 0 := by
  have h3 : (3 : K) ≠ 0 := by
    intro hz
    have e : (w - 1) * (w - 1) = 0 := by linear_combination h - w * hz
    rcases mul_eq_zero.mp e with z | z <;> exact hw (sub_eq_zero.mp z)
  have w0 : w ≠ 0 := by
    intro e
    rw [e] at h
    norm_num at h
  have wn1 : 1 + w ≠ 0 := by
    intro e
    have e' : w = -1 := by linear_combination e
    rw [e'] at h
    norm_num at h
  have wn2 : 2 + w ≠ 0 := by
    intro e
    have e' : w = -2 := by linear_combination e
    rw [e'] at h
    apply h3
    norm_num at h ⊢
    exact h
  have wd : w - 1 ≠ 0 := sub_ne_zero.mpr hw
  have n1 := mul_ne_zero h3 w0
  have n2 := mul_ne_zero h3 wn1
  have n3 := mul_ne_zero h3 wn2
  have n4 := mul_ne_zero h3 wd
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    (try norm_num [Fin.lt_def] at hab) <;> (try norm_num [Fin.lt_def] at hbc)
  · change (rows w 0 1 2).det ≠ 0
    have e : (rows w 0 1 2).det = 3 * w := by
      simp [rows, blocker, Matrix.det_fin_three] <;>
        linear_combination ((-2 : K) * w + (1 : K) * w ^ 2) * h
    rw [e]
    exact n1
  · change (rows w 0 1 3).det ≠ 0
    have e : (rows w 0 1 3).det = -(3 * (1 + w)) := by
      simp [rows, blocker, Matrix.det_fin_three] <;>
        linear_combination ((3 : K) + (-1 : K) * w) * h
    rw [e]
    exact neg_ne_zero.mpr n2
  · change (rows w 0 1 4).det ≠ 0
    have e : (rows w 0 1 4).det = 3 * (1 + w) := by
      simp [rows, blocker, Matrix.det_fin_three] <;>
        linear_combination ((-3 : K) + (1 : K) * w) * h
    rw [e]
    exact n2
  · change (rows w 0 1 5).det ≠ 0
    have e : (rows w 0 1 5).det = -(3 * w) := by
      simp [rows, blocker, Matrix.det_fin_three] <;>
        linear_combination ((2 : K) * w + (-1 : K) * w ^ 2) * h
    rw [e]
    exact neg_ne_zero.mpr n1
  · change (rows w 0 2 3).det ≠ 0
    have e : (rows w 0 2 3).det = -(3 * (1 + w)) := by
      simp [rows, blocker, Matrix.det_fin_three] <;>
        linear_combination ((2 : K) + (1 : K) * w + (-1 : K) * w ^ 2) * h
    rw [e]
    exact neg_ne_zero.mpr n2
  · change (rows w 0 2 4).det ≠ 0
    have e : (rows w 0 2 4).det = -(3 * w) := by
      simp [rows, blocker, Matrix.det_fin_three] <;>
        linear_combination ((2 : K) * w + (-1 : K) * w ^ 2) * h
    rw [e]
    exact neg_ne_zero.mpr n1
  · change (rows w 0 2 5).det ≠ 0
    have e : (rows w 0 2 5).det = -(3 * (1 + w)) := by
      simp [rows, blocker, Matrix.det_fin_three] <;>
        linear_combination ((2 : K) + (1 : K) * w + (-1 : K) * w ^ 2) * h
    rw [e]
    exact neg_ne_zero.mpr n2
  · change (rows w 0 3 4).det ≠ 0
    have e : (rows w 0 3 4).det = 3 * (2 + w) := by
      simp [rows, blocker, Matrix.det_fin_three] <;>
        linear_combination ((-5 : K) + (2 : K) * w) * h
    rw [e]
    exact n3
  · change (rows w 0 3 5).det ≠ 0
    have e : (rows w 0 3 5).det = -(3 * w) := by
      simp [rows, blocker, Matrix.det_fin_three] <;>
        linear_combination ((2 : K) * w + (-1 : K) * w ^ 2) * h
    rw [e]
    exact neg_ne_zero.mpr n1
  · change (rows w 0 4 5).det ≠ 0
    have e : (rows w 0 4 5).det = -(3 * (1 + w)) := by
      simp [rows, blocker, Matrix.det_fin_three] <;>
        linear_combination ((2 : K) + (1 : K) * w + (-1 : K) * w ^ 2) * h
    rw [e]
    exact neg_ne_zero.mpr n2
  · change (rows w 1 2 3).det ≠ 0
    have e : (rows w 1 2 3).det = 3 * w := by
      simp [rows, blocker, Matrix.det_fin_three] <;>
        linear_combination ((-1 : K)) * h
    rw [e]
    exact n1
  · change (rows w 1 2 4).det ≠ 0
    have e : (rows w 1 2 4).det = -(3 * (1 + w)) := by
      simp [rows, blocker, Matrix.det_fin_three] <;>
        linear_combination ((3 : K) + (-1 : K) * w) * h
    rw [e]
    exact neg_ne_zero.mpr n2
  · change (rows w 1 2 5).det ≠ 0
    have e : (rows w 1 2 5).det = 3 * (w - 1) := by
      simp [rows, blocker, Matrix.det_fin_three] <;>
        linear_combination ((2 : K) + (-3 : K) * w + (1 : K) * w ^ 2) * h
    rw [e]
    exact n4
  · change (rows w 1 3 4).det ≠ 0
    have e : (rows w 1 3 4).det = -(3 * w) := by
      simp [rows, blocker, Matrix.det_fin_three] <;>
        linear_combination ((1 : K)) * h
    rw [e]
    exact neg_ne_zero.mpr n1
  · change (rows w 1 3 5).det ≠ 0
    have e : (rows w 1 3 5).det = -(3 * (1 + w)) := by
      simp [rows, blocker, Matrix.det_fin_three] <;>
        linear_combination ((3 : K) + (-1 : K) * w) * h
    rw [e]
    exact neg_ne_zero.mpr n2
  · change (rows w 1 4 5).det ≠ 0
    have e : (rows w 1 4 5).det = 3 * w := by
      simp [rows, blocker, Matrix.det_fin_three] <;>
        linear_combination ((-1 : K)) * h
    rw [e]
    exact n1
  · change (rows w 2 3 4).det ≠ 0
    have e : (rows w 2 3 4).det = 3 * (1 + w) := by
      simp [rows, blocker, Matrix.det_fin_three] <;>
        linear_combination ((-3 : K) + (1 : K) * w) * h
    rw [e]
    exact n2
  · change (rows w 2 3 5).det ≠ 0
    have e : (rows w 2 3 5).det = -(3 * w) := by
      simp [rows, blocker, Matrix.det_fin_three] <;>
        linear_combination ((2 : K) * w + (-1 : K) * w ^ 2) * h
    rw [e]
    exact neg_ne_zero.mpr n1
  · change (rows w 2 4 5).det ≠ 0
    have e : (rows w 2 4 5).det = -(3 * w) := by
      simp [rows, blocker, Matrix.det_fin_three] <;>
        linear_combination ((2 : K) * w + (-1 : K) * w ^ 2) * h
    rw [e]
    exact neg_ne_zero.mpr n1
  · change (rows w 3 4 5).det ≠ 0
    have e : (rows w 3 4 5).det = 3 * (1 + w) := by
      simp [rows, blocker, Matrix.det_fin_three] <;>
        linear_combination ((-3 : K) + (1 : K) * w) * h
    rw [e]
    exact n2

/-- Lexicographic encoding of the six placements of the second basis. -/
def place (i : Fin 6) : Fin 3 → Fin 3 :=
  ![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]] i

def fourier {K : Type*} [Field K] (w : K) (i : Fin 3) : Fin 3 → K :=
  fun j => w ^ ((i.val * j.val) % 3)

def column {K : Type*} [Field K] (w : K) (C : Matrix (Fin 3) (Fin 3) K)
    (a : Fin 6) (j k : Fin 3) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of ![fun t => if t = j then 1 else 0, fourier w (place a j), C k]

/-- The designated vector obstructs every possible column for its placement. -/
theorem blocker_kills_column {K : Type*} [Field K] {w : K}
    (h : w ^ 2 + w + 1 = 0) (a : Fin 6) (j : Fin 3) :
    (column w (Matrix.of fun _ => blocker w a) a j 0).det = 0 := by
  fin_cases a <;> fin_cases j
  · change (column w (Matrix.of fun _ => blocker w 0) 0 0 0).det = 0
    simp [column, fourier, place, blocker, Matrix.det_fin_three, Matrix.of_apply]
  · change (column w (Matrix.of fun _ => blocker w 0) 0 1 0).det = 0
    simp [column, fourier, place, blocker, Matrix.det_fin_three, Matrix.of_apply]
  · change (column w (Matrix.of fun _ => blocker w 0) 0 2 0).det = 0
    simp [column, fourier, place, blocker, Matrix.det_fin_three, Matrix.of_apply]
  · change (column w (Matrix.of fun _ => blocker w 1) 1 0 0).det = 0
    simp [column, fourier, place, blocker, Matrix.det_fin_three, Matrix.of_apply]
  · change (column w (Matrix.of fun _ => blocker w 1) 1 1 0).det = 0
    simp [column, fourier, place, blocker, Matrix.det_fin_three, Matrix.of_apply]
  · change (column w (Matrix.of fun _ => blocker w 1) 1 2 0).det = 0
    simp [column, fourier, place, blocker, Matrix.det_fin_three, Matrix.of_apply]
  · change (column w (Matrix.of fun _ => blocker w 2) 2 0 0).det = 0
    simp [column, fourier, place, blocker, Matrix.det_fin_three, Matrix.of_apply] <;>
      linear_combination ((1 : K) * w + (-1 : K) * w ^ 2) * h
  · change (column w (Matrix.of fun _ => blocker w 2) 2 1 0).det = 0
    simp [column, fourier, place, blocker, Matrix.det_fin_three, Matrix.of_apply]
  · change (column w (Matrix.of fun _ => blocker w 2) 2 2 0).det = 0
    simp [column, fourier, place, blocker, Matrix.det_fin_three, Matrix.of_apply]
  · change (column w (Matrix.of fun _ => blocker w 3) 3 0 0).det = 0
    simp [column, fourier, place, blocker, Matrix.det_fin_three, Matrix.of_apply] <;>
      ring
  · change (column w (Matrix.of fun _ => blocker w 3) 3 1 0).det = 0
    simp [column, fourier, place, blocker, Matrix.det_fin_three, Matrix.of_apply]
  · change (column w (Matrix.of fun _ => blocker w 3) 3 2 0).det = 0
    simp [column, fourier, place, blocker, Matrix.det_fin_three, Matrix.of_apply]
  · change (column w (Matrix.of fun _ => blocker w 4) 4 0 0).det = 0
    simp [column, fourier, place, blocker, Matrix.det_fin_three, Matrix.of_apply] <;>
      ring
  · change (column w (Matrix.of fun _ => blocker w 4) 4 1 0).det = 0
    simp [column, fourier, place, blocker, Matrix.det_fin_three, Matrix.of_apply]
  · change (column w (Matrix.of fun _ => blocker w 4) 4 2 0).det = 0
    simp [column, fourier, place, blocker, Matrix.det_fin_three, Matrix.of_apply]
  · change (column w (Matrix.of fun _ => blocker w 5) 5 0 0).det = 0
    simp [column, fourier, place, blocker, Matrix.det_fin_three, Matrix.of_apply] <;>
      linear_combination ((-1 : K) * w + (1 : K) * w ^ 2) * h
  · change (column w (Matrix.of fun _ => blocker w 5) 5 1 0).det = 0
    simp [column, fourier, place, blocker, Matrix.det_fin_three, Matrix.of_apply]
  · change (column w (Matrix.of fun _ => blocker w 5) 5 2 0).det = 0
    simp [column, fourier, place, blocker, Matrix.det_fin_three, Matrix.of_apply]

def CanComplete {K : Type*} [Field K] (w : K) (C : Matrix (Fin 3) (Fin 3) K)
    (a : Fin 6) : Prop :=
  ∃ r : Equiv.Perm (Fin 3), ∀ j, (column w C a j (r j)).det ≠ 0

theorem rejects_of_contains {K : Type*} [Field K] {w : K}
    (h : w ^ 2 + w + 1 = 0) {C : Matrix (Fin 3) (Fin 3) K}
    {a : Fin 6} {k : Fin 3} (hk : C k = blocker w a) :
    ¬ CanComplete w C a := by
  rintro ⟨r, hr⟩
  obtain ⟨j, hj⟩ := r.surjective k
  apply hr j
  rw [hj]
  have e := blocker_kills_column h a j
  change (Matrix.of ![fun t => if t = j then 1 else 0,
    fourier w (place a j), blocker w a]).det = 0 at e
  simpa only [column, hk] using e

/-- The shared second matrix is itself a basis. -/
theorem fourier_det_ne_zero {K : Type*} [Field K] {w : K}
    (h : w ^ 2 + w + 1 = 0) (hw : w ≠ 1) :
    (Matrix.of (fourier w)).det ≠ 0 := by
  have h3 : (3 : K) ≠ 0 := by
    intro hz
    have e : (w - 1) * (w - 1) = 0 := by linear_combination h - w * hz
    rcases mul_eq_zero.mp e with z | z <;> exact hw (sub_eq_zero.mp z)
  have h0 : w ≠ 0 := by
    intro e
    rw [e] at h
    norm_num at h
  have e : (Matrix.of (fourier w)).det = 3 * w * (w - 1) := by
    norm_num [fourier, Matrix.det_fin_three]
    linear_combination (w - w ^ 2) * h
  rw [e]
  exact mul_ne_zero (mul_ne_zero h3 h0) (sub_ne_zero.mpr hw)

/-- A single final basis simultaneously rejects all three nominated placements. -/
theorem simultaneous_three {K : Type*} [Field K] {w : K}
    (h : w ^ 2 + w + 1 = 0) (hw : w ≠ 1)
    {a b c : Fin 6} (hab : a < b) (hbc : b < c) :
    (Matrix.of (fourier w)).det ≠ 0 ∧
    ∃ C : Matrix (Fin 3) (Fin 3) K, C.det ≠ 0 ∧
      ¬ CanComplete w C a ∧ ¬ CanComplete w C b ∧ ¬ CanComplete w C c := by
  refine ⟨fourier_det_ne_zero h hw, rows w a b c, three_blocker_det h hw hab hbc, ?_, ?_, ?_⟩
  · exact rejects_of_contains h (k := 0) rfl
  · exact rejects_of_contains h (k := 1) rfl
  · exact rejects_of_contains h (k := 2) rfl

#print axioms three_blocker_det
#print axioms simultaneous_three
end RotaVetoLeap
