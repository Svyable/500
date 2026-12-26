/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import ShapleyFolkmanDonor
import Mathlib

/-!
# Rounding independent finite-dimensional endpoint sums

Uses Kristofer Gaudel's Shapley–Folkman formalization from
mathlib PR #42669. The endpoint error is paid only by exceptional
summands, with a dimension bound on their number. The transported
version works with actual linear images of stage choice sets.

The sharp example concerns the number of exceptional summands,
not the optimal Euclidean rounding constant.
-/

open scoped BigOperators Pointwise

namespace EndpointRounding

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- For any existing point of a set, the hull stays within its uniform
pairwise distance bound. -/
lemma hull_norm_sub_le {S : Set E} {D : ℝ}
    (hdiam : ∀ u ∈ S, ∀ v ∈ S, ‖u - v‖ ≤ D)
    {z y : E} (hz : z ∈ S) (hy : y ∈ convexHull ℝ S) :
    ‖y - z‖ ≤ D := by
  have hs : S ⊆ Metric.closedBall z D := by
    intro v hv
    exact Metric.mem_closedBall.mpr (by simpa only [dist_eq_norm] using hdiam v hv z hz)
  simpa only [dist_eq_norm] using (Metric.mem_closedBall.mp (convexHull_min hs (convex_closedBall z D) hy))

/-- Rounding pays only the actual exceptional stages. No compactness or
attainment of diameter is needed: an upper bound suffices. -/
lemma round_exception_budget {S : ι → Set E} {x : E} {D : ι → ℝ}
    (hx : x ∈ ∑ i, convexHull ℝ (S i))
    (hdiam : ∀ i u, u ∈ S i → ∀ v, v ∈ S i → ‖u - v‖ ≤ D i) :
    ∃ (z : ι → E) (bad : Finset ι), (∀ i, z i ∈ S i) ∧
      bad.card ≤ Module.finrank ℝ E ∧
      ‖x - ∑ i, z i‖ ≤ ∑ i ∈ bad, D i := by
  classical
  obtain ⟨y, hy, hsum, hcount⟩ := shapley_folkman hx
  have hne (i : ι) : (S i).Nonempty := convexHull_nonempty_iff.mp ⟨y i, hy i⟩
  let z : ι → E := fun i ↦ if y i ∈ S i then y i else (hne i).choose
  let bad : Finset ι := Finset.univ.filter fun i ↦ y i ∉ S i
  have hz (i : ι) : z i ∈ S i := by
    dsimp only [z]
    split_ifs with hi
    · exact hi
    · exact (hne i).choose_spec
  have hbad : (bad : Set ι) = {i | y i ∉ S i} := by
    ext i
    simp [bad]
  have hcard : bad.card ≤ Module.finrank ℝ E := by
    rw [← Set.ncard_coe_finset, hbad]
    exact hcount
  refine ⟨z, bad, hz, hcard, ?_⟩
  rw [← hsum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    (∑ i, ‖y i - z i‖) ≤ ∑ i, if y i ∉ S i then D i else 0 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : y i ∈ S i
      · simp [z, hi]
      · rw [if_pos hi]
        exact hull_norm_sub_le (hdiam i) (hz i) (hy i)
    _ = _ := by simp only [bad, Finset.sum_filter]

/-- Uniform diameter yields a dimension-priced endpoint error. -/
lemma round_dimension_budget {S : ι → Set E} {x : E} {D : ℝ}
    (hx : x ∈ ∑ i, convexHull ℝ (S i)) (hD : 0 ≤ D)
    (hdiam : ∀ i u, u ∈ S i → ∀ v, v ∈ S i → ‖u - v‖ ≤ D) :
    ∃ z : ι → E, (∀ i, z i ∈ S i) ∧
      ‖x - ∑ i, z i‖ ≤ (Module.finrank ℝ E : ℝ) * D := by
  obtain ⟨z, bad, hz, hcard, he⟩ :=
    round_exception_budget (D := fun _ ↦ D) hx hdiam
  refine ⟨z, hz, he.trans ?_⟩
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hD

/-- Actual linear transport of each stage choice into the output space.
The endpoint witness consists of original, not convexified, choices. -/
lemma round_transported_budget {F : Type*} [AddCommGroup F] [Module ℝ F]
    (A : ι → F →ₗ[ℝ] E) (S : ι → Set F) (x : E) (D : ℝ)
    (hx : x ∈ ∑ i, convexHull ℝ (A i '' S i)) (hD : 0 ≤ D)
    (hdiam : ∀ i u, u ∈ S i → ∀ v, v ∈ S i → ‖A i u - A i v‖ ≤ D) :
    ∃ z : ι → F, (∀ i, z i ∈ S i) ∧
      ‖x - ∑ i, A i (z i)‖ ≤ (Module.finrank ℝ E : ℝ) * D := by
  have hi : ∀ i u, u ∈ A i '' S i → ∀ v, v ∈ A i '' S i → ‖u - v‖ ≤ D := by
    intro i u hu v hv
    rcases hu with ⟨u', hu', rfl⟩
    rcases hv with ⟨v', hv', rfl⟩
    exact hdiam i u' hu' v' hv'
  obtain ⟨w, hw, he⟩ := round_dimension_budget hx hD hi
  choose z hz hz' using hw
  refine ⟨z, hz, ?_⟩
  simpa only [hz'] using he

/-! ## Sharp exception count -/

/-- The independent choice at coordinate i is either zero or its unit
basis vector. -/
noncomputable def axisChoice (d : ℕ) (i : Fin d) : Set (Fin d → ℝ) :=
  {0, Pi.single i 1}

/-- Every coordinate midpoint belongs to the sum of hulls. -/
lemma midpoint_in_sum_hulls (d : ℕ) :
    (fun _ : Fin d ↦ (1/2 : ℝ)) ∈
      ∑ i, convexHull ℝ (axisChoice d i) := by
  classical
  let y : Fin d → Fin d → ℝ := fun i ↦ (1/2 : ℝ) • Pi.single i 1
  apply (Set.mem_fintype_sum _ _).2
  refine ⟨y, ?_, ?_⟩
  · intro i
    have h0 : (0 : Fin d → ℝ) ∈ convexHull ℝ (axisChoice d i) :=
      subset_convexHull ℝ _ (by simp [axisChoice])
    have h1 : Pi.single i (1 : ℝ) ∈ convexHull ℝ (axisChoice d i) :=
      subset_convexHull ℝ _ (by simp [axisChoice])
    have hc := (convex_convexHull ℝ (axisChoice d i)) h0 h1
      (show 0 ≤ (1/2 : ℝ) by norm_num) (show 0 ≤ (1/2 : ℝ) by norm_num)
      (show (1/2 : ℝ) + 1/2 = 1 by norm_num)
    simpa [y] using hc
  · funext j
    change (∑ i, y i) j = _
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [y]
    · intro i _ hij
      simp [y, Pi.single_apply, hij, Ne.symm hij]
    · simp

private lemma axis_hull_zero_off {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    {v : Fin d → ℝ} (hv : v ∈ convexHull ℝ (axisChoice d i)) :
    v j = 0 := by
  let P := LinearMap.ker (LinearMap.proj j : (Fin d → ℝ) →ₗ[ℝ] ℝ)
  have hs : axisChoice d i ⊆ (P : Set (Fin d → ℝ)) := by
    intro z hz
    simp only [axisChoice, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · simp [P]
    · simp [P, Pi.single_apply, hij, Ne.symm hij]
  exact convexHull_min hs P.convex hv

/-- Every midpoint representation by hull choices needs all d
exceptional summands. Thus the donor's dimension count is sharp. -/
lemma midpoint_requires_all_exceptions (d : ℕ) (y : Fin d → Fin d → ℝ)
    (hy : ∀ i, y i ∈ convexHull ℝ (axisChoice d i))
    (hsum : (∑ i, y i) = fun _ ↦ (1/2 : ℝ)) :
    {i | y i ∉ axisChoice d i}.ncard = d := by
  classical
  have hmid (j : Fin d) : y j j = 1/2 := by
    have h := congrFun hsum j
    rw [Finset.sum_apply, Finset.sum_eq_single j] at h
    · exact h
    · intro i _ hij
      exact axis_hull_zero_off hij (hy i)
    · simp
  have hbad (i : Fin d) : y i ∉ axisChoice d i := by
    intro hi
    have hm := hmid i
    simp only [axisChoice, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with h | h
    · rw [h] at hm
      norm_num at hm
    · rw [h, Pi.single_eq_same] at hm
      norm_num at hm
  have hu : {i | y i ∉ axisChoice d i} = Set.univ := by
    ext i
    simp [hbad]
  rw [hu]
  simp

end EndpointRounding

#print axioms EndpointRounding.hull_norm_sub_le
#print axioms EndpointRounding.round_exception_budget
#print axioms EndpointRounding.round_dimension_budget
#print axioms EndpointRounding.round_transported_budget
#print axioms EndpointRounding.midpoint_in_sum_hulls
#print axioms EndpointRounding.midpoint_requires_all_exceptions
