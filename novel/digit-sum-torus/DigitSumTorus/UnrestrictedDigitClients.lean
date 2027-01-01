/-
SPDX-License-Identifier: Apache-2.0
AI-assisted formalization by Sven Hardy Benson.
Finite covering data and base-12 normalization credited to Victor Logvinovich
in the imported modules. No all-exponent claim.
-/

module

public import DigitSumTorus
public import DigitSumTorus.ValuationNormalization
import Mathlib.Tactic.NormNum

@[expose] public section

namespace DigitSumTorus

/-- All repetitions and common powers are allowed; n=0 is also covered. -/
theorem cube_digitSum_ne_four (n : ℕ) : (Nat.digits 12 (n ^ 3)).sum ≠ 4 := by
  intro h
  obtain ⟨q, a, b, c, _, heq⟩ := digitSum_four_reduces_normalized (by decide : 3 ≤ 3) h
  exact cube_normalized q a b c heq

theorem fourth_digitSum_ne_four (n : ℕ) : (Nat.digits 12 (n ^ 4)).sum ≠ 4 := by
  intro h
  obtain ⟨q, a, b, c, _, heq⟩ := digitSum_four_reduces_normalized (by decide : 3 ≤ 4) h
  exact fourth_normalized q a b c heq

theorem power47_digitSum_ne_four (n : ℕ) : (Nat.digits 12 (n ^ 47)).sum ≠ 4 := by
  intro h
  obtain ⟨q, a, b, c, _, heq⟩ := digitSum_four_reduces_normalized (by decide : 3 ≤ 47) h
  exact power47_normalized q a b c heq

theorem power353_digitSum_ne_four (n : ℕ) : (Nat.digits 12 (n ^ 353)).sum ≠ 4 := by
  intro h
  obtain ⟨q, a, b, c, _, heq⟩ := digitSum_four_reduces_normalized (by decide : 3 ≤ 353) h
  exact power353_normalized q a b c heq

theorem power3061_digitSum_ne_four (n : ℕ) : (Nat.digits 12 (n ^ 3061)).sum ≠ 4 := by
  intro h
  obtain ⟨q, a, b, c, _, heq⟩ := digitSum_four_reduces_normalized (by decide : 3 ≤ 3061) h
  exact power3061_normalized q a b c heq

/-- The one-unit case does not introduce either prime. -/
theorem one_unit_control :
    (powerSum 12 [0, 1, 2, 3]).factorization 2 = 0 ∧
      (powerSum 12 [0, 1, 2, 3]).factorization 3 = 0 := by
  simpa [zeroCount] using normalized_factorization_profile [0, 1, 2, 3] (by decide) (by decide)

/-- Three unit terms have 3-adic valuation one even when the other exponent
is exactly one, as well as when it is larger. -/
theorem three_unit_controls :
    (powerSum 12 [0, 0, 0, 1]).factorization 2 = 0 ∧
    (powerSum 12 [0, 0, 0, 1]).factorization 3 = 1 ∧
    (powerSum 12 [0, 0, 0, 2]).factorization 2 = 0 ∧
    (powerSum 12 [0, 0, 0, 2]).factorization 3 = 1 := by
  have h1 := normalized_factorization_profile [0, 0, 0, 1] (by decide) (by decide)
  have h2 := normalized_factorization_profile [0, 0, 0, 2] (by decide) (by decide)
  have h1' : (powerSum 12 [0, 0, 0, 1]).factorization 2 = 0 ∧
        (powerSum 12 [0, 0, 0, 1]).factorization 3 = 1 := by
    simpa [zeroCount] using h1
  have h2' : (powerSum 12 [0, 0, 0, 2]).factorization 2 = 0 ∧
        (powerSum 12 [0, 0, 0, 2]).factorization 3 = 1 := by
    simpa [zeroCount] using h2
  exact ⟨h1'.1, h1'.2, h2'.1, h2'.2⟩

/-- The all-unit square is a sharp counterexample below exponent three. -/
theorem square_boundary_control : (Nat.digits 12 ((2 : ℕ) ^ 2)).sum = 4 := by
  decide +kernel

end DigitSumTorus
