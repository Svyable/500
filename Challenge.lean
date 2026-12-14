module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Card

/-!
# Finite upper bounds for ternary trifferent codes

Write μ = |C| (2/3)^n. Every three distinct words must take three
distinct values somewhere. There are no linearity or distance assumptions.

The first inequality gives μ ≤ 4√2/√n − 16/n + 48√2/(n√n).
The second states the strict leading bound directly. Both apply to an
extremal code. Neither changes the exponential base 3/2.
-/

public section

namespace Trifference

/-- An explicit remainder after the first two terms, with denominators cleared. -/
theorem explicit_bound (n : ℕ) (hn : 768 ≤ n) (C : Finset (Fin n → Fin 3))
    (h : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ y → x ≠ z → y ≠ z →
      ∃ i, x i ≠ y i ∧ x i ≠ z i ∧ y i ≠ z i) :
    Real.sqrt n * ((n : ℝ) * (C.card * (2/3:ℝ)^n) + 16) ≤
      4 * Real.sqrt 2 * ((n : ℝ) + 12) := by
  sorry

/-- Every trifferent code at length at least 768 lies strictly below the leading envelope. -/
theorem four_sqrt_two (n : ℕ) (hn : 768 ≤ n) (C : Finset (Fin n → Fin 3))
    (h : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ y → x ≠ z → y ≠ z →
      ∃ i, x i ≠ y i ∧ x i ≠ z i ∧ y i ≠ z i) :
    Real.sqrt n * (C.card * (2/3:ℝ)^n) < 4 * Real.sqrt 2 := by
  sorry

/-- The strict leading envelope already holds from length 39. -/
theorem four_sqrt_two_from_39 (n : ℕ) (hn : 39 ≤ n) (C : Finset (Fin n → Fin 3))
    (h : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ y → x ≠ z → y ≠ z →
      ∃ i, x i ≠ y i ∧ x i ≠ z i ∧ y i ≠ z i) :
    Real.sqrt n * (C.card * (2/3:ℝ)^n) < 4 * Real.sqrt 2 := by
  sorry

end Trifference
