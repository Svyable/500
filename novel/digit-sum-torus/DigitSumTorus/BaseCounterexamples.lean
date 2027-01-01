/-
SPDX-License-Identifier: Apache-2.0
Sven Hardy Benson (AI-assisted). Elementary positive controls for the
scope of the base-specific digit-sum exclusions. No priority claim.
-/

module

public import DigitSumTorus.DigitBridge
import Mathlib.Tactic.Ring

@[expose] public section

namespace DigitSumTorus

/-- Every N≥8 has digit sum four in base N−3: one copy of the
base and three units, without any carrying. -/
theorem digitSum_four_base_sub_three {N : ℕ} (hN : 8 ≤ N) :
    (Nat.digits (N - 3) N).sum = 4 := by
  apply (digitSum_four_iff (by omega : 4 < N - 3)).mpr
  refine ⟨1, 0, 0, 0, ?_⟩
  simp only [pow_one, pow_zero]
  omega

/-- Base 24 is a genuine counterexample to an indiscriminate higher-power
exclusion: 3³=27, with base-24 digits (least significant first) 3,1. -/
theorem base24_cube_control :
    Nat.digits 24 ((3 : ℕ) ^ 3) = [3, 1] ∧
      (Nat.digits 24 ((3 : ℕ) ^ 3)).sum = 4 := by decide +kernel

/-- For every odd n≥3 and every k≥3, there is an even base B>4 in
which n^k has digit sum four. This changes the base along with n and k,
rather than asserting that any particular fixed base has infinitely many solutions. -/
theorem even_base_power_counterexample {n k : ℕ} (hn : 3 ≤ n) (hk : 3 ≤ k)
    (hodd : n % 2 = 1) :
    4 < n ^ k - 3 ∧ 2 ∣ n ^ k - 3 ∧
      (Nat.digits (n ^ k - 3) (n ^ k)).sum = 4 := by
  have hsmall : 27 ≤ n ^ 3 := Nat.pow_le_pow_left hn 3
  have hpos : 1 ≤ n ^ (k - 3) := pow_pos (by omega) _
  have hlarge : 27 ≤ n ^ k := by
    calc
      27 ≤ n ^ 3 := hsmall
      _ ≤ n ^ 3 * n ^ (k - 3) := by
        simpa only [mul_one] using Nat.mul_le_mul_left (n ^ 3) hpos
      _ = n ^ k := by rw [← pow_add, show 3 + (k - 3) = k by omega]
  have hm : n ^ k % 2 = 1 := by
    rw [Nat.pow_mod, hodd, one_pow]
  exact ⟨by omega, by omega, digitSum_four_base_sub_three (by omega)⟩


/-- Every base at least three displays the square of its successor as 121. -/
theorem restart_square_digits {B : ℕ} (hB : 3 ≤ B) :
    Nat.digits B ((B + 1) ^ 2) = [1, 2, 1] := by
  have he : (B + 1) ^ 2 = 1 + B * (2 + B * 1) := by ring
  rw [he, Nat.digits_add B (by omega) 1 (2 + B * 1) (by omega) (Or.inl (by decide)),
    Nat.digits_add B (by omega) 2 1 (by omega) (Or.inl (by decide)),
    Nat.digits_of_lt B 1 (by decide) (by omega)]

/-- Every m≥2 gives a fourth power with digit sum four in base m²−1. -/
theorem fourth_power_restart_base {m : ℕ} (hm : 2 ≤ m) :
    Nat.digits (m ^ 2 - 1) (m ^ 4) = [1, 2, 1] ∧
      (Nat.digits (m ^ 2 - 1) (m ^ 4)).sum = 4 := by
  have hp : 4 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
  have h : (m ^ 2 - 1 + 1) ^ 2 = m ^ 4 := by
    rw [show m ^ 2 - 1 + 1 = m ^ 2 by omega, ← pow_mul]
  have hd := restart_square_digits (B := m ^ 2 - 1) (by omega)
  rw [h] at hd
  exact ⟨hd, by rw [hd]; decide⟩

/-- 7⁴=2401 is 121 in base 48, so its digit sum is exactly four. -/
theorem base48_fourth_control :
    Nat.digits 48 ((7 : ℕ) ^ 4) = [1, 2, 1] ∧
      (Nat.digits 48 ((7 : ℕ) ^ 4)).sum = 4 := by decide +kernel

end DigitSumTorus
