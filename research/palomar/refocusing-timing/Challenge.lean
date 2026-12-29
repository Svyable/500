-- SPDX-License-Identifier: 0BSD
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Optimal balanced refocusing schedules

A fixed number of ideal instantaneous sign reversals in a constant gradient
gives piecewise-affine accumulated phase, with slopes alternating between
`1` and `-1`. The normalized diffusion cost in the free-diffusion model is
the integral of the squared phase. We optimize over every nonnegative
interval schedule with zero phase at both ends, including zero intervals.

No stochastic phase law, Bloch--Torrey PDE, finite pulse dynamics, restricted
diffusion, or material model is asserted. A nonnegative coefficient can
multiply the cost; positive coefficients preserve its optimizers.
-/

@[expose] public noncomputable section
open scoped BigOperators
namespace WaveLib.Refocusing

/-- Signed phase slope in interval i. -/
def sign (i : ℕ) : ℝ := (-1 : ℝ) ^ i

/-- Total duration of n+1 intervals, indexed from 0 through n. -/
def duration (n : ℕ) (l : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), l i

/-- The desired effective interval duration. -/
def meanLength (n : ℕ) (l : ℕ → ℝ) : ℝ := duration n l / (n : ℝ)

/-- Half weights on the first and last intervals. -/
def weight (n i : ℕ) : ℝ := if i = 0 ∨ i = n then 1 / 2 else 1

/-- Endpoint lengths are doubled in the weighted cubic identity. -/
def scaledLength (n : ℕ) (l : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = 0 ∨ i = n then 2 * l i else l i

/-- The exact integral cost of an affine unit-slope segment. -/
def segmentCost (l a b : ℝ) : ℝ := l * ((a + b) / 2) ^ 2 + l ^ 3 / 12

/-- Sum of the n+1 segment costs; q specifies the boundary phases. -/
def timingCost (n : ℕ) (l q : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), segmentCost (l i) (q i) (q (i + 1))

/-- Interior midpoint penalty. Endpoint terms have already been absorbed into the cube. -/
def interiorPenalty (n : ℕ) (l q : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1),
    if i = 0 ∨ i = n then 0 else l i * ((q i + q (i + 1)) / 2) ^ 2

/-- Weighted squared deviations from the optimal effective interval. -/
def squaredDeviation (n : ℕ) (l : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), weight n i * (scaledLength n l i - meanLength n l) ^ 2

/-- Nonnegative weighted cubic defect term. -/
def cubeDefect (n : ℕ) (l : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1),
    weight n i * (scaledLength n l i - meanLength n l) ^ 2 *
      (scaledLength n l i + 2 * meanLength n l)

/-- The optimal cost at the actual total duration. -/
def optimum (n : ℕ) (l : ℕ → ℝ) : ℝ :=
  duration n l ^ 3 / (12 * (n : ℝ) ^ 2)

/-- Admissibility: nonnegative intervals, zero initial/final phase, alternating unit slopes. -/
def Balanced (n : ℕ) (l q : ℕ → ℝ) : Prop :=
  (∀ i < n + 1, 0 ≤ l i) ∧ q 0 = 0 ∧ q (n + 1) = 0 ∧
    ∀ i < n + 1, q (i + 1) = q i + sign i * l i

/-- Ideal half-length endpoints and equal-length interiors, with effective duration m. -/
def idealLength (n : ℕ) (m : ℝ) (i : ℕ) : ℝ :=
  if i = 0 ∨ i = n then m / 2 else m

/-- Alternating boundary phases of the ideal schedule. -/
def idealPhase (n : ℕ) (m : ℝ) (i : ℕ) : ℝ :=
  if i = 0 ∨ i = n + 1 then 0 else sign (i - 1) * m / 2

theorem segment_integral (l a s : ℝ) (hs : s ^ 2 = 1) :
    (∫ t in (0 : ℝ)..l, (a + s * t) ^ 2) = segmentCost l a (a + s * l) := by
  sorry

theorem timingCost_eq_integrals {n : ℕ} {l q : ℕ → ℝ} (h : Balanced n l q) :
    timingCost n l q =
      ∑ i ∈ Finset.range (n + 1), ∫ t in (0 : ℝ)..(l i), (q i + sign i * t) ^ 2 := by
  sorry

theorem timing_gap {n : ℕ} (hn : 0 < n) {l q : ℕ → ℝ} (h : Balanced n l q) :
    timingCost n l q - optimum n l = cubeDefect n l / 12 + interiorPenalty n l q := by
  sorry

theorem timing_stability {n : ℕ} (hn : 0 < n) {l q : ℕ → ℝ} (h : Balanced n l q) :
    meanLength n l / 6 * squaredDeviation n l ≤ timingCost n l q - optimum n l := by
  sorry

theorem timing_optimal {n : ℕ} (hn : 0 < n) {l q : ℕ → ℝ} (h : Balanced n l q) :
    optimum n l ≤ timingCost n l q := by
  sorry

theorem timing_eq_iff {n : ℕ} (hn : 0 < n) {l q : ℕ → ℝ} (h : Balanced n l q) :
    timingCost n l q = optimum n l ↔
      ∀ i < n + 1, l i = idealLength n (meanLength n l) i := by
  sorry

theorem ideal_attains {n : ℕ} (hn : 0 < n) (T : ℝ) (hT : 0 ≤ T) :
    let m := T / (n : ℝ)
    Balanced n (idealLength n m) (idealPhase n m) ∧
    duration n (idealLength n m) = T ∧
    timingCost n (idealLength n m) (idealPhase n m) = T ^ 3 / (12 * (n : ℝ) ^ 2) := by
  sorry

theorem scaled_cost_eq_iff {n : ℕ} (hn : 0 < n) {l q : ℕ → ℝ} (h : Balanced n l q)
    (factor : ℝ) :
    factor * timingCost n l q = factor * optimum n l ↔
      factor = 0 ∨ ∀ i < n + 1, l i = idealLength n (meanLength n l) i := by
  sorry

theorem asymmetric_two :
    let l : ℕ → ℝ := fun i => if i = 0 then 3 / 2 else if i = 1 then 2 else 1 / 2
    let q : ℕ → ℝ := fun i => if i = 1 then 3 / 2 else if i = 2 then -1 / 2 else 0
    Balanced 2 l q ∧ duration 2 l = 4 ∧ timingCost 2 l q = 7 / 3 ∧ optimum 2 l = 4 / 3 := by
  sorry

end WaveLib.Refocusing
