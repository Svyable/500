import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace ProofAtlas500.Heilbronn

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

/-- Twice the signed area, in the 6 by 9 rectangle. -/
def D (a b c d e f : ℝ) : ℝ := (c-a)*(f-b) - (e-a)*(d-b)

private theorem variation {x y z r : ℝ} (hx : |x| ≤ r) (hy : |y| ≤ r)
    (hz : |z| ≤ r) : |x-y| + |y-z| + |z-x| ≤ 4*r := by
  obtain ⟨_, _⟩ := abs_le.mp hx
  obtain ⟨_, _⟩ := abs_le.mp hy
  obtain ⟨_, _⟩ := abs_le.mp hz
  rw [abs_eq_max_neg, abs_eq_max_neg, abs_eq_max_neg]
  simp only [max_def]
  split_ifs <;> linarith

private theorem remainder {x y z u v w r : ℝ}
    (hx : |x| ≤ r) (hy : |y| ≤ r) (hz : |z| ≤ r)
    (hu : |u| ≤ 2*r) (hv : |v| ≤ 2*r) (hw : |w| ≤ 2*r) :
    |D x u y v z w| ≤ 8*r^2 := by
  have hr := (abs_nonneg x).trans hx
  unfold D
  rw [show (y-x)*(w-u)-(z-x)*(v-u) = (z-y)*u + (x-z)*v + (y-x)*w by ring]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) (le_refl _)).trans ?_
  rw [abs_mul, abs_mul, abs_mul]
  have h := mul_le_mul_of_nonneg_right (variation hz hy hx) (show 0 ≤ 2*r by linarith)
  linarith only [h, mul_le_mul_of_nonneg_left hu (abs_nonneg (z-y)),
    mul_le_mul_of_nonneg_left hv (abs_nonneg (x-z)),
    mul_le_mul_of_nonneg_left hw (abs_nonneg (y-x))]

#print axioms remainder

end ProofAtlas500.Heilbronn
