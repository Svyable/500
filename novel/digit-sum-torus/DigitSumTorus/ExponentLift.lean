/-
SPDX-License-Identifier: Apache-2.0
Independent Lean implementation by Sven Hardy Benson (AI-assisted).
The base-12 modulo-eleven obstruction is credited to Victor Logvinovich,
Dr-Logvinovich/solved-number-theory-problems@fa0c3bd05ecaa8fa5ac547928c03e1e67c5d89d1,
problem 04 (MIT). No donor code is copied.
-/

module

public import DigitSumTorus.UnrestrictedDigitClients

@[expose] public section

namespace DigitSumTorus

/-- Any excluded exponent also excludes all of its natural multiples,
with no primality or positivity restriction on the exponent. -/
theorem digitSum_exclusion_of_exponent_dvd {B q k : ℕ} (h : q ∣ k)
    (hq : ∀ x : ℕ, (Nat.digits B (x ^ q)).sum ≠ 4) (n : ℕ) :
    (Nat.digits B (n ^ k)).sum ≠ 4 := by
  obtain ⟨m, rfl⟩ := h
  rw [Nat.mul_comm q m, pow_mul]
  exact hq (n ^ m)

/-- Kernel-checked fifth-power residue classification at modulus eleven.
The zero residue is included. -/
theorem fifth_residue_fin :
    ∀ r : Fin 11,
      r.val ^ 5 % 11 = 0 ∨ r.val ^ 5 % 11 = 1 ∨ r.val ^ 5 % 11 = 10 := by
  decide +kernel

/-- Reduce an arbitrary natural base to one of the eleven checked residues. -/
theorem fifth_residue_mod11 (n : ℕ) :
    n ^ 5 % 11 = 0 ∨ n ^ 5 % 11 = 1 ∨ n ^ 5 % 11 = 10 := by
  simp only [Nat.pow_mod n 5 11]
  exact fifth_residue_fin ⟨n % 11, Nat.mod_lt _ (by decide)⟩

/-- At base twelve the digit sum is congruent to the number modulo eleven.
A fifth power cannot have residue four, excluding digit sum exactly four. -/
theorem fifth_digitSum_ne_four (n : ℕ) : (Nat.digits 12 (n ^ 5)).sum ≠ 4 := by
  intro h
  have hm := digitSum_modEq (B := 12) (by decide) (n ^ 5)
  rw [h] at hm
  change n ^ 5 % 11 = 4 at hm
  rcases fifth_residue_mod11 n with h0 | h1 | h10 <;> omega

/-- The presently covered exponent set, closed upwards under divisibility.
No claim is made about the other registry primes or the analytic ceiling. -/
abbrev CoveredExponent (k : ℕ) : Prop :=
  3 ∣ k ∨ 4 ∣ k ∨ 5 ∣ k ∨ 47 ∣ k ∨ 353 ∣ k ∨ 3061 ∣ k

/-- Every natural power in the covered exponent set has base-12 digit sum
different from four. The theorem also handles exponent zero and zero input. -/
theorem covered_exponent_digitSum_ne_four {k : ℕ} (h : CoveredExponent k) (n : ℕ) :
    (Nat.digits 12 (n ^ k)).sum ≠ 4 := by
  rcases h with h | h | h | h | h | h
  · exact digitSum_exclusion_of_exponent_dvd h cube_digitSum_ne_four n
  · exact digitSum_exclusion_of_exponent_dvd h fourth_digitSum_ne_four n
  · exact digitSum_exclusion_of_exponent_dvd h fifth_digitSum_ne_four n
  · exact digitSum_exclusion_of_exponent_dvd h power47_digitSum_ne_four n
  · exact digitSum_exclusion_of_exponent_dvd h power353_digitSum_ne_four n
  · exact digitSum_exclusion_of_exponent_dvd h power3061_digitSum_ne_four n

end DigitSumTorus
