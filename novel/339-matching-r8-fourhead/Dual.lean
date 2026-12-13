import Mathlib

open scoped BigOperators

namespace MatchingR8Four

/-- Weak duality with positive-part slack, allowing overcoverage of columns.
The finite certificate checker uses this inequality with scaled integer
row coefficients and weights, and divides by the positive denominator. -/
theorem weighted_dual_bound {I J : Type*} [Fintype I] [Fintype J]
    (a : J → I → ℝ) (b w : J → ℝ) (cnt x : I → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hrow : ∀ j, (∑ i, a j i * x i) ≤ b j) :
    (∑ i, cnt i * x i) ≤
      (∑ j, w j * b j) + ∑ i, max 0 (cnt i - ∑ j, w j * a j i) := by
  have hdecomp : (∑ i, cnt i * x i) =
      (∑ i, (∑ j, w j * a j i) * x i) +
        ∑ i, (cnt i - ∑ j, w j * a j i) * x i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hexchange : (∑ i, (∑ j, w j * a j i) * x i) =
      ∑ j, w j * (∑ i, a j i * x i) := by
    calc
      _ = ∑ i, ∑ j, (w j * a j i) * x i := by
        simp only [Finset.sum_mul]
      _ = ∑ j, ∑ i, (w j * a j i) * x i := by
        rw [Finset.sum_comm]
      _ = _ := by simp only [Finset.mul_sum, mul_assoc]
  have hweighted : (∑ j, w j * (∑ i, a j i * x i)) ≤
      ∑ j, w j * b j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hrow j) (hw j)
  have hslack : (∑ i, (cnt i - ∑ j, w j * a j i) * x i) ≤
      ∑ i, max 0 (cnt i - ∑ j, w j * a j i) := by
    apply Finset.sum_le_sum
    intro i hi
    by_cases h : 0 ≤ cnt i - ∑ j, w j * a j i
    · rw [max_eq_right h]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hx i).2 h
    · rw [max_eq_left (le_of_lt (lt_of_not_ge h))]
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt (lt_of_not_ge h)) (hx i).1
  rw [hdecomp, hexchange]
  exact add_le_add hweighted hslack

end MatchingR8Four

#print axioms MatchingR8Four.weighted_dual_bound
