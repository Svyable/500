/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import Cutgeo.Directional

/-!
# A centre cut that no slice sees

Three unit-side triangle vertices `0, 1, 2` and a centre `3` at distance `r` from each
vertex; one common unit group on all four sites; edge costs `1` on sides and `r` on spokes.

* `centre_optimum`: for `r ≥ 1/2` the cut relaxation optimum is exactly `1 + r`.
  Uniform capacity `1/3` on all six edges attains it; the dual packing puts `1/2` on each
  vertex singleton and `r - 1/2` on the centre singleton.
* `sides_only`: the triangle at capacity `1/2` with empty spokes (cost `3/2`) meets every
  cut inequality except the single cut `{3}`.

For the equilateral centre `r = √3/3` (`equilateral_gap`), the optimum `1 + √3/3` is
strictly above the isotropic directional bound `3/2` (half the hull perimeter). The cut
`{3}` is not cut out by a line, so threshold slices in any direction never see it.
-/

open Finset

namespace Cutgeo.Centre

/-- The six edges of `K₄`: sides `0,1,2`, spokes `3,4,5`. -/
def ends : Fin 6 → Finset (Fin 4)
  | 0 => {0, 1} | 1 => {1, 2} | 2 => {0, 2} | 3 => {0, 3} | 4 => {1, 3} | 5 => {2, 3}

/-- Costs: `1` on sides, `r` on spokes. -/
noncomputable def cost (r : ℝ) : Fin 6 → ℝ := fun e => if (e : ℕ) < 3 then 1 else r

/-- One common unit group. -/
def grp : Unit → Finset (Fin 4) := fun _ => univ

noncomputable def uniform : Fin 6 → ℝ := fun _ => 1 / 3

noncomputable def sides : Fin 6 → ℝ := fun e => if (e : ℕ) < 3 then 1 / 2 else 0

/-- Vertex and centre singleton cuts. -/
def sing : Fin 4 → Set (Fin 4) := fun k => {k}

noncomputable def dual (r : ℝ) : Fin 4 → ℝ := fun k => if (k : ℕ) < 3 then 1 / 2 else r - 1 / 2

open scoped Classical in
lemma splits_iff (A : Set (Fin 4)) (S : Finset (Fin 4)) :
    Splits A S ↔ (∃ v ∈ S, v ∈ A) ∧ ∃ w ∈ S, w ∉ A := Iff.rfl

open scoped Classical in
theorem uniform_feasible (A : Set (Fin 4)) :
    demand grp (fun _ => 1) A ≤ demand ends uniform A := by
  unfold demand Splits grp ends uniform
  simp only [Fintype.univ_unit, sum_singleton, Fin.sum_univ_six]
  by_cases h0 : (0 : Fin 4) ∈ A <;> by_cases h1 : (1 : Fin 4) ∈ A <;>
    by_cases h2 : (2 : Fin 4) ∈ A <;> by_cases h3 : (3 : Fin 4) ∈ A <;>
    simp [Fin.exists_fin_succ, h0, h1, h2, h3] <;> norm_num

theorem uniform_cost (r : ℝ) : ∑ e, cost r e * uniform e = 1 + r := by
  simp only [Fin.sum_univ_six, cost, uniform]
  norm_num
  ring

open scoped Classical in
/-- **Centre optimum.** For `r ≥ 1/2` every cut-feasible `c ≥ 0` costs at least `1 + r`,
and the uniform allocation attains it. -/
theorem centre_optimum (r : ℝ) (hr : 1 / 2 ≤ r) :
    (∀ c : Fin 6 → ℝ, (∀ e, 0 ≤ c e) →
      (∀ A, demand grp (fun _ => 1) A ≤ demand ends c A) → 1 + r ≤ ∑ e, cost r e * c e) ∧
    (∀ A, demand grp (fun _ => 1) A ≤ demand ends uniform A) ∧
    ∑ e, cost r e * uniform e = 1 + r := by
  refine ⟨fun c hc hf => ?_, uniform_feasible, uniform_cost r⟩
  have hdual := cut_packing_weak_duality sing (dual r)
    (fun k => by unfold dual; split_ifs <;> linarith) ends c (cost r) hc
    (fun e => by
      unfold Splits sing ends dual cost
      fin_cases e <;>
        simp [Fin.sum_univ_four] <;> norm_num)
    grp (fun _ => 1) (fun k => hf _)
  have hval : ∑ k, dual r k * demand grp (fun _ => 1) (sing k) = 1 + r := by
    unfold demand Splits grp sing dual
    simp [Fin.sum_univ_four, Fin.exists_fin_succ]
    norm_num
  linarith

open scoped Classical in
/-- **Sides only.** The triangle at `1/2` with empty spokes meets every cut except `{3}`,
where it carries nothing. -/
theorem sides_only (A : Set (Fin 4)) (hA : A ≠ {3} ∧ A ≠ {0, 1, 2}) :
    demand grp (fun _ => 1) A ≤ demand ends sides A := by
  obtain ⟨hA1, hA2⟩ := hA
  unfold demand Splits grp ends sides
  simp only [Fintype.univ_unit, sum_singleton, Fin.sum_univ_six]
  by_cases h0 : (0 : Fin 4) ∈ A <;> by_cases h1 : (1 : Fin 4) ∈ A <;>
    by_cases h2 : (2 : Fin 4) ∈ A <;> by_cases h3 : (3 : Fin 4) ∈ A <;>
    first
    | (exfalso; apply hA2; ext v; fin_cases v <;> simp [h0, h1, h2, h3] <;> done)
    | (exfalso; apply hA1; ext v; fin_cases v <;> simp [h0, h1, h2, h3] <;> done)
    | norm_num [Fin.exists_fin_succ, h0, h1, h2, h3]

open scoped Classical in
theorem sides_fail : demand ends sides {3} = 0 ∧ demand grp (fun _ => 1) {3} = 1 := by
  unfold demand Splits grp ends sides
  constructor <;> simp [Fin.sum_univ_six, Fin.exists_fin_succ]

theorem sides_cost : ∑ e, cost (Real.sqrt 3 / 3) e * sides e = 3 / 2 := by
  simp only [Fin.sum_univ_six, cost, sides]
  norm_num

/-- **Equilateral gap.** At `r = √3/3` the cut optimum `1 + √3/3` exceeds `3/2`. -/
theorem equilateral_gap : (3 : ℝ) / 2 < 1 + Real.sqrt 3 / 3 ∧ 1 / 2 ≤ Real.sqrt 3 / 3 := by
  have h : (3 : ℝ) / 2 < Real.sqrt 3 := by
    rw [show (3 : ℝ) / 2 = Real.sqrt (9 / 4) by
      rw [show (9 : ℝ) / 4 = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor <;> linarith

end Cutgeo.Centre
