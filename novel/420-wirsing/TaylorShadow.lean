module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.GRewrite
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace WirsingCubic

/-- Multiply coefficient rows on the right by this lower triangular matrix. -/
def taylorMatrix (x : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,0,0,0; x,1,0,0; x^2,2*x,1,0; x^3,3*x^2,3*x,1]

theorem taylorMatrix_det (x : ℝ) : (taylorMatrix x).det = 1 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [taylorMatrix, Matrix.det_fin_three, Matrix.submatrix_apply]

theorem shadow_det (A : Matrix (Fin 4) (Fin 4) ℤ) (x : ℝ) :
    ((Int.castRingHom ℝ).mapMatrix A * taylorMatrix x).det = (A.det : ℝ) := by
  rw [Matrix.det_mul, taylorMatrix_det, mul_one, ← RingHom.map_det]
  rfl

theorem taylor_col_bounds {w g H : ℝ} (x : ℝ) (hw : |w| ≤ H) (hg : |g| ≤ H) :
    |w + 3*g*x| ≤ (1+3* |x|)*H := by
  grw [abs_add_le, abs_mul, abs_mul, hw, hg]
  norm_num
  exact le_of_eq (by ring)

theorem minor_bound (M : Matrix (Fin 3) (Fin 3) ℝ) (A B C : ℝ)
    (h : ∀ i, |M i 0| ≤ A ∧ |M i 1| ≤ B ∧ |M i 2| ≤ C) :
    |M.det| ≤ 6*A*B*C := by
  have ha := (abs_nonneg _).trans (h 0).1
  have hb := (abs_nonneg _).trans (h 0).2.1
  have hc := (abs_nonneg _).trans (h 0).2.2
  rw [Matrix.det_fin_three]
  grw [abs_sub, abs_add_le, abs_add_le, abs_sub, abs_sub]
  simp only [abs_mul]
  calc
    _ ≤ A*B*C + A*C*B + B*A*C + B*C*A + C*A*B + C*B*A := by
      gcongr <;> first | exact (h _).1 | exact (h _).2.1 | exact (h _).2.2
    _ = _ := by ring

end WirsingCubic
