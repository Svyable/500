import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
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


private theorem term {a b x w t : ℝ} (ha : 0 ≤ a ∧ a ≤ w)
    (hb : 0 ≤ b ∧ b ≤ w) (hx : |x| ≤ t) :
    -(w*t) ≤ (a-b)*x := by
  have h : |a-b| ≤ w := abs_le.mpr ⟨by linarith, by linarith⟩
  exact (abs_le.mp (show |(a-b)*x| ≤ w*t by
    rw [abs_mul]
    exact mul_le_mul h hx (abs_nonneg _) (by linarith))).1

/-- The sign cannot flip inside the box. The tangent inequality loses at
most the determinant of the displacements. -/
private theorem contact {a b c d e f x u y v z w r : ℝ}
    (ha : 0 ≤ a ∧ a ≤ 6) (hb : 0 ≤ b ∧ b ≤ 9)
    (hc : 0 ≤ c ∧ c ≤ 6) (hd : 0 ≤ d ∧ d ≤ 9)
    (he : 0 ≤ e ∧ e ≤ 6) (hf : 0 ≤ f ∧ f ≤ 9)
    (hd0 : D a b c d e f = 4) (hr : r ≤ 1/20)
    (hx : |x| ≤ r) (hy : |y| ≤ r) (hz : |z| ≤ r)
    (hu : |u| ≤ 2*r) (hv : |v| ≤ 2*r) (hw : |w| ≤ 2*r)
    (hm : 4 ≤ |D (a+x) (b+u) (c+y) (d+v) (e+z) (f+w)|) :
    -(8*r^2) ≤ (d-f)*x + (f-b)*y + (b-d)*z + (e-c)*u + (a-e)*v + (c-a)*w := by
  have hq := abs_le.mp (remainder hx hy hz hu hv hw)
  have hs := mul_le_mul_of_nonneg_left hr ((abs_nonneg _).trans hx)
  have iden : D (a+x) (b+u) (c+y) (d+v) (e+z) (f+w) =
      D a b c d e f + ((d-f)*x + (f-b)*y + (b-d)*z + (e-c)*u + (a-e)*v + (c-a)*w)
      + D x u y v z w := by unfold D; ring
  rw [iden, hd0] at hm
  rcases le_abs.mp hm with h | h
  · linarith only [h, hq.2]
  · linarith only [h, hq.1, hs, hr, term hd hf hx, term hf hb hy, term hb hd hz,
      term he hc hu, term ha he hv, term hc ha hw]


#print axioms contact
end ProofAtlas500.Heilbronn
