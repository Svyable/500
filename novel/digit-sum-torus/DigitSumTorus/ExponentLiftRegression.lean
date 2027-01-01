/-
SPDX-License-Identifier: Apache-2.0
AI-assisted formalization by Sven Hardy Benson.
-/

module

public import DigitSumTorus.ExponentLift

@[expose] public section

namespace DigitSumTorus

/-- Every residue class in the fifth-power classification is attained. -/
theorem fifth_residue_controls :
    (11 : ℕ) ^ 5 % 11 = 0 ∧ (3 : ℕ) ^ 5 % 11 = 1 ∧ (2 : ℕ) ^ 5 % 11 = 10 := by
  decide +kernel

/-- The union contains distinct composite multiples, not just prime exponents. -/
theorem covered_composite_controls (n : ℕ) :
    (Nat.digits 12 (n ^ 15)).sum ≠ 4 ∧
    (Nat.digits 12 (n ^ 25)).sum ≠ 4 ∧
    (Nat.digits 12 (n ^ 8)).sum ≠ 4 ∧
    (Nat.digits 12 (n ^ 94)).sum ≠ 4 ∧
    (Nat.digits 12 (n ^ 706)).sum ≠ 4 ∧
    (Nat.digits 12 (n ^ 6122)).sum ≠ 4 := by
  exact ⟨covered_exponent_digitSum_ne_four (k := 15) (by decide) n,
    covered_exponent_digitSum_ne_four (k := 25) (by decide) n,
    covered_exponent_digitSum_ne_four (k := 8) (by decide) n,
    covered_exponent_digitSum_ne_four (k := 94) (by decide) n,
    covered_exponent_digitSum_ne_four (k := 706) (by decide) n,
    covered_exponent_digitSum_ne_four (k := 6122) (by decide) n⟩

/-- Exponent zero gives one, including the natural convention 0^0 = 1. -/
theorem zero_exponent_control (n : ℕ) :
    (Nat.digits 12 (n ^ 0)).sum ≠ 4 :=
  covered_exponent_digitSum_ne_four (k := 0) (by decide) n

/-- Dropping the covered-exponent premise is unsound: a square has digit sum
four. Exponent seven is also outside this finite collection, but no
existence or nonexistence result for seven follows from this observation. -/
theorem uncovered_controls :
    ¬ CoveredExponent 2 ∧ ¬ CoveredExponent 7 ∧
      (Nat.digits 12 ((2 : ℕ) ^ 2)).sum = 4 := by decide +kernel

end DigitSumTorus
