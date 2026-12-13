import Tensor
import Marks

namespace ThreeMarks
open Finset Matrix
variable {K : Type*} [Field K] (B W : D → M K)

/-- A rank-one projection in row-vector convention. -/
def proj (a : D → D) (i : D) : M K :=
  of fun x y => W i x (a i) * B i (a i) y

lemma mask (bw : ∀ i, B i * W i = 1) (a : D → D) (i j r : D) :
    (B i * mark (proj B W a) i j) r = B i r ∨
    (B i * mark (proj B W a) i j) r = 0 := by
  by_cases h : hole i j
  · have e (y : D) : (B i * mark (proj B W a) i j) r y =
        (B i * W i) r (a i) * B i (a i) y := by
      simp only [mark, ite_eq_left h, proj, Matrix.mul_apply, of_apply, sum_mul, mul_assoc]
    by_cases he : r = a i
    · left
      ext y
      rw [e, bw, he, one_apply_eq, one_mul]
    · right
      ext y
      rw [e, bw, one_apply_ne he, zero_mul]
      rfl
  · left
    simp [mark, h]

def triangle (bw : ∀ i, B i * W i = 1) (wb : ∀ i, W i * B i = 1) : Triangle D K where
  X := B 0 * W 1
  Y := B 1 * W 2
  Z := B 2 * W 0
  A := B 1 * W 0
  B := B 2 * W 1
  C := B 0 * W 2
  xa := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (W _), wb, one_mul, bw]
  yb := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (W _), wb, one_mul, bw]
  zc := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (W _), wb, one_mul, bw]
  ax := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (W _), wb, one_mul, bw]
  by' := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (W _), wb, one_mul, bw]
  cz := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (W _), wb, one_mul, bw]
  yz := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (W _), wb, one_mul]
  cb := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (W _), wb, one_mul]
  zx := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (W _), wb, one_mul]
  ac := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (W _), wb, one_mul]
  xy := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (W _), wb, one_mul]
  ba := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (W _), wb, one_mul]

private lemma pairings (a : D → D) (i j k : D) :
    (B i * W 0) (a i) (a 0) * (B j * W 1) (a j) (a 1) * (B k * W 2) (a k) (a 2)
      = ∑ u : Triple,
        (B i (a i) u.1 * W 0 u.1 (a 0)) * (B j (a j) u.2.1 * W 1 u.2.1 (a 1)) *
        (B k (a k) u.2.2 * W 2 u.2.2 (a 2)) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, ← mul_sum, ← sum_mul]

theorem link (count : Count) (bw : ∀ i, B i * W i = 1) (wb : ∀ i, W i * B i = 1)
    (a : D → D) :
    placed (mark (proj B W a)) =
      829440 + 165888 * (triangle B W bw wb).cubic (a 0) (a 1) (a 2) := by
  let F := eval3 (proj B W a)
  have e012 : (∑ u : Triple, F u (u.1,u.2.1,u.2.2)) =
      (B 0 * W 0) (a 0) (a 0) * (B 1 * W 1) (a 1) (a 1) * (B 2 * W 2) (a 2) (a 2) := by
    rw [pairings]
    refine sum_congr rfl fun u _ => ?_
    simp only [F, eval3, proj, of_apply]
    ring
  have e021 : (∑ u : Triple, F u (u.1,u.2.2,u.2.1)) =
      (B 0 * W 0) (a 0) (a 0) * (B 2 * W 1) (a 2) (a 1) * (B 1 * W 2) (a 1) (a 2) := by
    rw [pairings]
    refine sum_congr rfl fun u _ => ?_
    simp only [F, eval3, proj, of_apply]
    ring
  have e102 : (∑ u : Triple, F u (u.2.1,u.1,u.2.2)) =
      (B 1 * W 0) (a 1) (a 0) * (B 0 * W 1) (a 0) (a 1) * (B 2 * W 2) (a 2) (a 2) := by
    rw [pairings]
    refine sum_congr rfl fun u _ => ?_
    simp only [F, eval3, proj, of_apply]
    ring
  have e201 : (∑ u : Triple, F u (u.2.1,u.2.2,u.1)) =
      (B 2 * W 0) (a 2) (a 0) * (B 0 * W 1) (a 0) (a 1) * (B 1 * W 2) (a 1) (a 2) := by
    rw [pairings]
    refine sum_congr rfl fun u _ => ?_
    simp only [F, eval3, proj, of_apply]
    ring
  have e120 : (∑ u : Triple, F u (u.2.2,u.1,u.2.1)) =
      (B 1 * W 0) (a 1) (a 0) * (B 2 * W 1) (a 2) (a 1) * (B 0 * W 2) (a 0) (a 2) := by
    rw [pairings]
    refine sum_congr rfl fun u _ => ?_
    simp only [F, eval3, proj, of_apply]
    ring
  have e210 : (∑ u : Triple, F u (u.2.2,u.2.1,u.1)) =
      (B 2 * W 0) (a 2) (a 0) * (B 1 * W 1) (a 1) (a 1) * (B 0 * W 2) (a 0) (a 2) := by
    rw [pairings]
    refine sum_congr rfl fun u _ => ?_
    simp only [F, eval3, proj, of_apply]
    ring
  rw [contract count]
  simp only [sum_add_distrib, ← mul_sum]
  change (829440 : K) * (∑ u : Triple, F u (u.1,u.2.1,u.2.2)) + _ = _
  rw [e012, e102, e021, e210, e201, e120]
  simp only [Triangle.cubic, triangle, bw, one_apply_eq]
  ring

end ThreeMarks
#print axioms ThreeMarks.link
