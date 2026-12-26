/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import EuclideanRounding
import Mathlib

/-!
# Orthogonal midpoint sharpness for Euclidean endpoint rounding

The d independent orthogonal segments {0,e_i} have diameter one.
Their center is in the convexified sum, while every original endpoint
is exactly sqrt(d)/2 distant.
-/

open scoped Pointwise BigOperators

namespace EuclideanRounding

noncomputable def euclideanAxisChoice (d : ℕ) (i : Fin d) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {0, EuclideanSpace.single i 1}

noncomputable def euclideanMidpoint (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun _ ↦ (1/2 : ℝ))

private lemma euclidean_single_norm {d : ℕ} (i : Fin d) :
    ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1 := by
  have hs : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖^2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [EuclideanSpace.single, Ne.symm hji]
    · simp
  nlinarith [norm_nonneg (EuclideanSpace.single i (1 : ℝ))]

lemma euclideanAxisChoice_diameter (d : ℕ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ euclideanAxisChoice d i)
    (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ euclideanAxisChoice d i) :
    ‖x - y‖ ≤ 1 := by
  simp only [euclideanAxisChoice, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl
  · rcases hy with rfl | rfl
    · simp
    · rw [zero_sub, norm_neg, euclidean_single_norm]
  · rcases hy with rfl | rfl
    · rw [sub_zero, euclidean_single_norm]
    · simp

lemma euclideanMidpoint_in_hulls (d : ℕ) :
    euclideanMidpoint d ∈ ∑ i, convexHull ℝ (euclideanAxisChoice d i) := by
  classical
  let y : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ (1/2 : ℝ) • EuclideanSpace.single i 1
  apply (Set.mem_fintype_sum _ _).2
  refine ⟨y, ?_, ?_⟩
  · intro i
    have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (euclideanAxisChoice d i) :=
      subset_convexHull ℝ _ (by simp [euclideanAxisChoice])
    have h1 : EuclideanSpace.single i (1 : ℝ) ∈ convexHull ℝ (euclideanAxisChoice d i) :=
      subset_convexHull ℝ _ (by simp [euclideanAxisChoice])
    have hc := (convex_convexHull ℝ (euclideanAxisChoice d i)) h0 h1
      (show 0 ≤ (1/2 : ℝ) by norm_num) (show 0 ≤ (1/2 : ℝ) by norm_num)
      (show (1/2 : ℝ) + 1/2 = 1 by norm_num)
    simpa [y] using hc
  · apply (WithLp.equiv 2 _).injective
    funext j
    change ((∑ i, y i) j) = (1/2 : ℝ)
    have hs : ((∑ i, y i) j) = ∑ i, y i j :=
      map_sum (EuclideanSpace.projₗ j) _ _
    rw [hs, Finset.sum_eq_single j]
    · change (1/2 : ℝ) * ((EuclideanSpace.single j (1 : ℝ)) j) = _
      simp
    · intro i _ hij
      change (1/2 : ℝ) * ((EuclideanSpace.single i (1 : ℝ)) j) = 0
      simp [EuclideanSpace.single, Ne.symm hij]
    · simp

/-- Every original endpoint pays exactly the orthogonal midpoint squared
error d/4, independent of its binary choices. -/
lemma euclideanMidpoint_error_sq (d : ℕ) (z : Fin d → EuclideanSpace ℝ (Fin d))
    (hz : ∀ i, z i ∈ euclideanAxisChoice d i) :
    ‖euclideanMidpoint d - ∑ i, z i‖^2 = (d : ℝ) / 4 := by
  classical
  have hs (j : Fin d) : ((∑ i, z i) j) = z j j := by
    have he : ((∑ i, z i) j) = ∑ i, z i j := map_sum (EuclideanSpace.projₗ j) _ _
    rw [he, Finset.sum_eq_single j]
    · intro i _ hij
      have hi := hz i
      simp only [euclideanAxisChoice, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
      rcases hi with h | h
      · rw [h]
        rfl
      · rw [h]
        simp [EuclideanSpace.single, Ne.symm hij]
    · simp
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ = ∑ _j : Fin d, (1/4 : ℝ) := by
      apply Finset.sum_congr rfl
      intro j _
      change ‖(1/2 : ℝ) - ((∑ i, z i) j)‖^2 = 1/4
      rw [hs j]
      have hj := hz j
      simp only [euclideanAxisChoice, Set.mem_insert_iff, Set.mem_singleton_iff] at hj
      rcases hj with h | h
      · rw [h]
        norm_num [Real.norm_eq_abs]
      · rw [h]
        norm_num [Real.norm_eq_abs, EuclideanSpace.single]
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

lemma euclideanMidpoint_error_exact (d : ℕ) (z : Fin d → EuclideanSpace ℝ (Fin d))
    (hz : ∀ i, z i ∈ euclideanAxisChoice d i) :
    ‖euclideanMidpoint d - ∑ i, z i‖ = Real.sqrt (d : ℝ) / 2 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [euclideanMidpoint_error_sq d z hz, div_pow, Real.sq_sqrt (by positivity)]
  norm_num

end EuclideanRounding

#print axioms EuclideanRounding.euclideanAxisChoice_diameter
#print axioms EuclideanRounding.euclideanMidpoint_in_hulls
#print axioms EuclideanRounding.euclideanMidpoint_error_sq
#print axioms EuclideanRounding.euclideanMidpoint_error_exact
