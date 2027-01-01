/-
SPDX-License-Identifier: Apache-2.0
AI-assisted formalization by Sven Hardy Benson.
Finite cover data credited to Victor Logvinovich in DigitSumTorus.
-/

module

public import DigitSumTorus
public import DigitSumTorus.DigitBridge

@[expose] public section

namespace DigitSumTorus

/-- Native digit-sum consumer of the cube torus certificate. The case where
the entire power is divisible by 12 is deliberately not covered. -/
theorem cube_digitSum_ne_four_of_not_dvd (n : ℕ) (hnd : ¬ 12 ∣ n ^ 3) :
    (Nat.digits 12 (n ^ 3)).sum ≠ 4 := by
  intro h
  obtain ⟨a, b, c, heq⟩ := digitSum_four_normalized_of_not_dvd (B := 12) (by decide) hnd h
  exact cube_normalized n a b c heq

theorem fourth_digitSum_ne_four_of_not_dvd (n : ℕ) (hnd : ¬ 12 ∣ n ^ 4) :
    (Nat.digits 12 (n ^ 4)).sum ≠ 4 := by
  intro h
  obtain ⟨a, b, c, heq⟩ := digitSum_four_normalized_of_not_dvd (B := 12) (by decide) hnd h
  exact fourth_normalized n a b c heq

theorem power47_digitSum_ne_four_of_not_dvd (n : ℕ) (hnd : ¬ 12 ∣ n ^ 47) :
    (Nat.digits 12 (n ^ 47)).sum ≠ 4 := by
  intro h
  obtain ⟨a, b, c, heq⟩ := digitSum_four_normalized_of_not_dvd (B := 12) (by decide) hnd h
  exact power47_normalized n a b c heq

theorem power353_digitSum_ne_four_of_not_dvd (n : ℕ) (hnd : ¬ 12 ∣ n ^ 353) :
    (Nat.digits 12 (n ^ 353)).sum ≠ 4 := by
  intro h
  obtain ⟨a, b, c, heq⟩ := digitSum_four_normalized_of_not_dvd (B := 12) (by decide) hnd h
  exact power353_normalized n a b c heq

theorem power3061_digitSum_ne_four_of_not_dvd (n : ℕ) (hnd : ¬ 12 ∣ n ^ 3061) :
    (Nat.digits 12 (n ^ 3061)).sum ≠ 4 := by
  intro h
  obtain ⟨a, b, c, heq⟩ := digitSum_four_normalized_of_not_dvd (B := 12) (by decide) hnd h
  exact power3061_normalized n a b c heq

end DigitSumTorus
