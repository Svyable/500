/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import Mathlib

/-!
# Exact reachable-error budgets

Finite independent additive corrections in a real normed vector space
fill precisely the closed norm-ball whose radius is the sum of the
nonnegative stage radii. The proof gives an explicit proportional witness.

Membership in an arbitrary target set is consequently equivalent to
finding a target point inside that budget; integer targets recover
the return condition for real turn coordinates. Correlation can destroy
the converse, as the two-stage cancellation example shows.
-/

open scoped BigOperators

namespace ReachableError

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Independent budget constraints. -/
def Fits (r : ι → ℝ) (e : ι → E) : Prop :=
  ∀ i, ‖e i‖ ≤ r i

/-- The explicit proportional allocation, including a zero sum of radii. -/
noncomputable def proportional (r : ι → ℝ) (x : E) (i : ι) : E :=
  (r i / ∑ j, r j) • x

lemma proportional_fits_and_sum (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (x : E) (hx : ‖x‖ ≤ ∑ i, r i) :
    Fits r (proportional r x) ∧ (∑ i, proportional r x i) = x := by
  have hR : 0 ≤ ∑ i, r i := Finset.sum_nonneg fun i _ ↦ hr i
  by_cases hz : (∑ i, r i) = 0
  · have hnorm : ‖x‖ = 0 := le_antisymm (hz ▸ hx) (norm_nonneg _)
    have hzero : x = 0 := norm_eq_zero.mp hnorm
    subst x
    refine ⟨fun i ↦ ?_, ?_⟩
    · simp [proportional, hr]
    · simp [proportional]
  have hp : 0 < ∑ i, r i := lt_of_le_of_ne hR (Ne.symm hz)
  constructor
  · intro i
    unfold proportional
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hr i) hR)]
    calc
      _ ≤ (r i / ∑ j, r j) * (∑ j, r j) :=
        mul_le_mul_of_nonneg_left hx (div_nonneg (hr i) hR)
      _ = r i := div_mul_cancel₀ _ hz
  · unfold proportional
    rw [← Finset.sum_smul, ← Finset.sum_div, div_self hz, one_smul]

omit [NormedSpace ℝ E] in
lemma norm_sum_le_budget (r : ι → ℝ) (e : ι → E) (he : Fits r e) :
    ‖∑ i, e i‖ ≤ ∑ i, r i := by
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ he i)

/-- Exact reachable set, not merely a triangle-inequality upper bound. -/
lemma norm_le_budget_iff (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (x : E) :
    ‖x‖ ≤ ∑ i, r i ↔ ∃ e : ι → E, Fits r e ∧ (∑ i, e i) = x := by
  constructor
  · intro hx
    exact ⟨proportional r x, proportional_fits_and_sum r hr x hx⟩
  · rintro ⟨e, he, hsum⟩
    rw [← hsum]
    exact norm_sum_le_budget r e he

lemma reachable_eq_closedBall (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) :
    {x : E | ∃ e : ι → E, Fits r e ∧ (∑ i, e i) = x} =
      Metric.closedBall (0 : E) (∑ i, r i) := by
  ext x
  simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_budget_iff r hr x).symm

/-- The exact endpoint condition for any target set, including lattices. -/
lemma endpoint_iff (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (x : E) (L : Set E) :
    (∃ e : ι → E, Fits r e ∧ x + ∑ i, e i ∈ L) ↔
      ∃ y ∈ L, ‖y - x‖ ≤ ∑ i, r i := by
  constructor
  · rintro ⟨e, he, hl⟩
    refine ⟨x + ∑ i, e i, hl, ?_⟩
    rw [add_sub_cancel_left]
    exact norm_sum_le_budget r e he
  · rintro ⟨y, hy, hnorm⟩
    obtain ⟨e, he, hsum⟩ := (norm_le_budget_iff r hr (y - x)).1 hnorm
    refine ⟨e, he, ?_⟩
    rw [hsum, add_comm, sub_add_cancel]
    exact hy

/-- Real lift of a circle return. The turns are measured in units of
one full revolution, so the target set consists of integer values. -/
lemma turn_return_iff (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (t : ℝ) :
    (∃ e : ι → ℝ, (∀ i, |e i| ≤ r i) ∧
      ∃ k : ℤ, t + ∑ i, e i = k) ↔
      ∃ k : ℤ, |(k : ℝ) - t| ≤ ∑ i, r i := by
  let L : Set ℝ := Set.range (fun k : ℤ ↦ (k : ℝ))
  have he := endpoint_iff r hr t L
  constructor
  · rintro ⟨e, hf, k, hk⟩
    obtain ⟨y, ⟨j, rfl⟩, hy⟩ := he.1
      ⟨e, (by simpa only [Fits, Real.norm_eq_abs] using hf), ⟨k, hk.symm⟩⟩
    exact ⟨j, by simpa only [Real.norm_eq_abs] using hy⟩
  · rintro ⟨k, hk⟩
    obtain ⟨e, hf, ⟨j, hj⟩⟩ := he.2
      ⟨(k : ℝ), ⟨k, rfl⟩, by simpa only [Real.norm_eq_abs] using hk⟩
    exact ⟨e, by simpa only [Fits, Real.norm_eq_abs] using hf, j, hj.symm⟩

omit [NormedSpace ℝ E] in
/-- An empty stage family can reach only zero. -/
lemma empty_budget [IsEmpty ι] (r : ι → ℝ) (x : E) :
    (∃ e : ι → E, Fits r e ∧ (∑ i, e i) = x) ↔ x = 0 := by
  constructor
  · rintro ⟨e, _, hs⟩
    simpa using hs.symm
  · intro h
    subst x
    exact ⟨fun _ ↦ 0, fun i ↦ isEmptyElim i, by simp⟩

/-- Zero radius at every stage has the same exact boundary. -/
lemma zero_budget (x : E) :
    (∃ e : ι → E, Fits (fun _ ↦ (0 : ℝ)) e ∧ (∑ i, e i) = x) ↔ x = 0 := by
  rw [← norm_le_budget_iff _ (fun _ ↦ le_rfl)]
  simp [norm_le_zero_iff]

/-- Two positively budgeted corrections can attain one unit if independent. -/
lemma independent_pair_attains :
    ∃ e : Bool → ℝ, Fits (fun _ ↦ (1 : ℝ)) e ∧ (∑ i, e i) = 1 := by
  apply (norm_le_budget_iff _ (fun _ ↦ zero_le_one) _).1
  norm_num

/-- The exact same marginal budgets cannot attain one unit if the
second correction is constrained to cancel the first. -/
lemma cancelling_pair_falsifier :
    ¬ ∃ e : Bool → ℝ, Fits (fun _ ↦ (1 : ℝ)) e ∧
      e false = -e true ∧ (∑ i, e i) = 1 := by
  rintro ⟨e, _, hc, hs⟩
  have hu : (Finset.univ : Finset Bool) = {true, false} := by decide
  rw [hu] at hs
  simp [hc] at hs

/-- Nonuniform radii yield the exact return threshold in the real lift. -/
lemma unequal_radii_return :
    ∃ e : Bool → ℝ, (∀ i, |e i| ≤ if i then (1/10 : ℝ) else 1/5) ∧
      ∃ k : ℤ, (7/10 : ℝ) + ∑ i, e i = k := by
  apply (turn_return_iff _ (by intro i; cases i <;> norm_num) _).2
  refine ⟨1, ?_⟩
  have hu : (Finset.univ : Finset Bool) = {true, false} := by decide
  norm_num [hu]

end ReachableError

#print axioms ReachableError.proportional_fits_and_sum
#print axioms ReachableError.norm_sum_le_budget
#print axioms ReachableError.norm_le_budget_iff
#print axioms ReachableError.reachable_eq_closedBall
#print axioms ReachableError.endpoint_iff
#print axioms ReachableError.turn_return_iff
#print axioms ReachableError.empty_budget
#print axioms ReachableError.zero_budget
#print axioms ReachableError.independent_pair_attains
#print axioms ReachableError.cancelling_pair_falsifier
#print axioms ReachableError.unequal_radii_return
