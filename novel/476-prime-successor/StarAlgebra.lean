import FourIdentity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-! Obtain the scalar relations needed by the normalized star polynomial
from the two matrix products. No division or characteristic-dependent
lifting is needed for the cofactor relation. -/
namespace Branching.Four
open Matrix
variable {K : Type*} [Field K]
local notation "J" => Fin 4

private lemma row_constraint (a b c x y z : K)
    (ax : a*x = -1) (by' : b*y = -1) (cz : c*z = -1)
    (s : 1+x+y+z = 0) : constraint a b c = 0 := by
  unfold constraint
  linear_combination b*c*ax + a*c*by' + a*b*cz - a*b*c*s

set_option maxHeartbeats 1000000 in
/-- First component of the reduced three-by-three system by cofactor expansion. -/
private lemma cofactor (a b c d e f g h i x y z : K)
    (ax : a*x = -1) (r : 1+x+y+z = 0)
    (r₁ : 1+a*x+b*y+c*z = 1)
    (r₂ : 1+d*x+e*y+f*z = 0)
    (r₃ : 1+g*x+h*y+i*z = 0) :
    a*((e-1)*(i-1)-(f-1)*(h-1)) + determinant a b c d e f g h i = 0 := by
  have cr : determinant a b c d e f g h i * x = (e-1)*(i-1)-(f-1)*(h-1) := by
    unfold determinant
    linear_combination
      ((e-1)*(i-1)-(f-1)*(h-1))*(r₁-r) -
      ((b-1)*(i-1)-(c-1)*(h-1))*(r₂-r) +
      ((b-1)*(f-1)-(c-1)*(e-1))*(r₃-r)
  linear_combination determinant a b c d e f g h i * ax - a * cr

set_option maxHeartbeats 1000000 in
/-- In the normalized star case the nine monomials for a placement
interchanging the special position and position one sum to minus one. -/
theorem normalized_star [CharP K 3] (M N : Matrix J J K)
    (mn : M * N = 1) (nm : N * M = 1)
    (top : ∀ j, M 0 j = 1) (side : ∀ x, M x 0 = 1)
    (star : ∀ y j, M y j * N j y = if y = 0 ∨ j = 0 then 1 else -1) :
    M 1 1 * M 2 3 * M 3 2 + M 1 1 * M 2 3 + M 1 1 * M 3 2 + M 1 2 * M 2 1 +
    M 1 2 * M 2 3 * M 3 1 + M 1 2 * M 3 1 + M 1 3 * M 2 1 * M 3 2 +
    M 1 3 * M 2 1 + M 1 3 * M 3 1 = -1 := by
  have nt (j : J) : N 0 j = 1 := by simpa [side] using star j 0
  have ns (j : J) : N j 0 = 1 := by simpa [top] using star 0 j
  have inner (k j : J) (hk : k ≠ 0) (hj : j ≠ 0) : M k j * N j k = -1 := by
    rw [star, ite_eq_right (not_or.mpr ⟨hk,hj⟩)]
  have product (k j : J) : 1 + M k 1 * N 1 j + M k 2 * N 2 j + M k 3 * N 3 j =
      if k = j then 1 else 0 := by
    have e : (M * N) k j = (1 : Matrix J J K) k j := by rw [mn]
    simpa [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply, side, nt] using e
  have row (k : J) (hk : k ≠ 0) : M k 3 = -1-M k 1-M k 2 := by
    have e := product k 0
    simp only [hk, ite_false, ns, mul_one] at e
    linear_combination e
  have col (j : J) (hj : j ≠ 0) : M 3 j = -1-M 1 j-M 2 j := by
    have e : (N * M) 0 j = 0 := by rw [nm, Matrix.one_apply_ne hj.symm]
    simp only [Matrix.mul_apply, Fin.sum_univ_four, nt, top, one_mul] at e
    linear_combination e
  have invsum (k : J) (hk : k ≠ 0) : 1 + N 1 k + N 2 k + N 3 k = 0 := by
    simpa [top, hk.symm] using product 0 k
  have con (k : J) (hk : k ≠ 0) : constraint (M k 1) (M k 2) (M k 3) = 0 :=
    row_constraint _ _ _ _ _ _ (inner k 1 hk (by decide)) (inner k 2 hk (by decide))
      (inner k 3 hk (by decide)) (invsum k hk)
  refine star_polynomial (M 1 1) (M 1 2) (M 1 3) (M 2 1) (M 2 2) (M 2 3)
    (M 3 1) (M 3 2) (M 3 3) (row 1 (by decide)) (row 2 (by decide))
    (col 1 (by decide)) (col 2 (by decide)) ?_ ?_
    (con 1 (by decide)) (con 2 (by decide)) (con 3 (by decide))
  · rw [row 3 (by decide), col 1 (by decide), col 2 (by decide)]
    ring
  · exact cofactor _ _ _ _ _ _ _ _ _ _ _ _ (inner 1 1 (by decide) (by decide))
      (invsum 1 (by decide)) (by simpa using product 1 1)
      (by simpa using product 2 1) (by simpa using product 3 1)

end Branching.Four
#print axioms Branching.Four.normalized_star
