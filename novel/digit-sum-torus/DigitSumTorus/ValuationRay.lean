/-
SPDX-License-Identifier: Apache-2.0
Independent general valuation-ray extension by Sven Hardy Benson (AI-assisted).
The fixed-base-12 profile and modular covering method are credited to
Victor Logvinovich, Dr-Logvinovich/solved-number-theory-problems
@fa0c3bd05ecaa8fa5ac547928c03e1e67c5d89d1 (MIT).
The extra mod-9 guard, generalized residual factor and sharp boundary
below are independently derived. No historical priority claim.
-/

module

public import DigitSumTorus.EqualValuation
import Mathlib.Tactic.Linarith

@[expose] public section

namespace DigitSumTorus

/-- The extra condition on a multiple of twelve is exactly exclusion of
the exceptional residue six modulo nine. -/
theorem ray_guard_iff_mod9 (u : ℕ) :
    (¬3 ∣ 1 + 4 * u) ↔ (12 * u) % 9 ≠ 6 := by omega

/-- The four-term multiplicity profile persists for a multiple of twelve
unless its residue modulo nine is six. -/
theorem ray_normalized_profile {B u : ℕ} (hB : B = 12 * u)
    (hU : ¬3 ∣ 1 + 4 * u) (xs : List ℕ) (hlen : xs.length = 4)
    (hz : 0 < zeroCount xs) :
    (zeroCount xs = 1 ∧ (powerSum B xs).factorization 2 = 0 ∧
      (powerSum B xs).factorization 3 = 0) ∨
    (zeroCount xs = 2 ∧ (powerSum B xs).factorization 2 = 1 ∧
      (powerSum B xs).factorization 3 = 0) ∨
    (zeroCount xs = 3 ∧ (powerSum B xs).factorization 2 = 0 ∧
      (powerSum B xs).factorization 3 = 1) ∨
    (zeroCount xs = 4 ∧ (powerSum B xs).factorization 2 = 2 ∧
      (powerSum B xs).factorization 3 = 0) := by
  let t := u * powerSum B (predPositive xs)
  have hc := split_count xs
  have hs : powerSum B xs = zeroCount xs + 12 * t := by
    calc
      powerSum B xs = zeroCount xs + B * powerSum B (predPositive xs) := split_value B xs
      _ = zeroCount xs + (12 * u) * powerSum B (predPositive xs) :=
        congrArg (fun z => zeroCount xs + z * powerSum B (predPositive xs)) hB
      _ = zeroCount xs + 12 * t := by simp only [t, Nat.mul_assoc]
  have hcases : zeroCount xs = 1 ∨ zeroCount xs = 2 ∨
      zeroCount xs = 3 ∨ zeroCount xs = 4 := by omega
  rcases hcases with h | h | h | h
  · refine Or.inl ⟨h, ?_, ?_⟩
    · apply Nat.factorization_eq_zero_of_not_dvd
      rw [hs, h]
      rintro ⟨u, hu⟩
      omega
    · apply Nat.factorization_eq_zero_of_not_dvd
      rw [hs, h]
      rintro ⟨u, hu⟩
      omega
  · refine Or.inr (Or.inl ⟨h, ?_, ?_⟩)
    · have he : powerSum B xs = 2 * (1 + 6 * t) := by rw [hs, h]; omega
      have hn : ¬2 ∣ 1 + 6 * t := by rintro ⟨u, hu⟩; omega
      rw [he, Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
        Nat.Prime.factorization_self (by decide : Nat.Prime 2),
        Nat.factorization_eq_zero_of_not_dvd hn, add_zero]
    · apply Nat.factorization_eq_zero_of_not_dvd
      rw [hs, h]
      rintro ⟨u, hu⟩
      omega
  · refine Or.inr (Or.inr (Or.inl ⟨h, ?_, ?_⟩))
    · apply Nat.factorization_eq_zero_of_not_dvd
      rw [hs, h]
      rintro ⟨u, hu⟩
      omega
    · have hl : (predPositive xs).length = 1 := by omega
      obtain ⟨e, he⟩ := List.length_eq_one_iff.mp hl
      have ht : t = u * B ^ e := by simp [t, he, powerSum]
      have hn : ¬3 ∣ 1 + 4 * t := by
        rw [ht]
        cases e with
        | zero => simpa only [pow_zero, mul_one] using hU
        | succ e =>
          have hB3 : 3 ∣ B := by
            rw [hB]
            exact dvd_mul_of_dvd_left (by decide : 3 ∣ 12) u
          have hp3 : 3 ∣ B ^ (e + 1) := by
            rw [pow_succ]
            exact dvd_mul_of_dvd_right hB3 (B ^ e)
          have hmul := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hp3 u) 4
          intro h
          exact (by decide : ¬ (3 : ℕ) ∣ 1)
            ((Nat.dvd_add_iff_left (m := 1) hmul).mpr h)
      have heq : powerSum B xs = 3 * (1 + 4 * t) := by rw [hs, h]; omega
      rw [heq, Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
        Nat.Prime.factorization_self (by decide : Nat.Prime 3),
        Nat.factorization_eq_zero_of_not_dvd hn, add_zero]
  · have hl : (predPositive xs).length = 0 := by omega
    have hnil := List.eq_nil_of_length_eq_zero hl
    have ht : t = 0 := by simp [t, hnil, powerSum]
    have heq : powerSum B xs = 4 := by rw [hs, h, ht]
    refine Or.inr (Or.inr (Or.inr ⟨h, ?_, ?_⟩))
    · rw [heq]
      exact Nat.factorization_pow_self (n := 2) (by decide : Nat.Prime 2)
    · rw [heq]
      exact Nat.factorization_eq_zero_of_not_dvd (by decide)


/-- On the guarded valuation ray v₂(B)=2v₃(B), the normalized minimum
multiplicity of a higher power is exactly one. -/
theorem ray_unique_min {B u n k d : ℕ} {xs : List ℕ}
    (hB : B = 12 * u) (hBpos : 1 < B) (hU : ¬3 ∣ 1 + 4 * u)
    (hmatch : B.factorization 2 = 2 * B.factorization 3) (hk : 3 ≤ k)
    (hlen : xs.length = 4) (hz : 0 < zeroCount xs)
    (heq : n ^ k = B ^ d * powerSum B xs) : zeroCount xs = 1 := by
  have hpos : powerSum B xs ≠ 0 := by
    have h := length_le_powerSum hBpos xs
    omega
  have h2 := congrArg (fun z : ℕ => z.factorization 2) heq
  have h3 := congrArg (fun z : ℕ => z.factorization 3) heq
  have hp : B ^ d ≠ 0 := pow_ne_zero _ (by omega)
  rw [power_factorization_apply, Nat.factorization_mul hp hpos,
    Finsupp.add_apply, power_factorization_apply, hmatch] at h2
  rw [power_factorization_apply, Nat.factorization_mul hp hpos,
    Finsupp.add_apply, power_factorization_apply] at h3
  have hdiff : k * n.factorization 2 + 2 * (powerSum B xs).factorization 3 =
      k * (2 * n.factorization 3) + (powerSum B xs).factorization 2 := by
    nlinarith only [h2, h3]
  have hmod : (2 * (powerSum B xs).factorization 3) % k =
      (powerSum B xs).factorization 2 % k := by
    simpa only [Nat.mul_add_mod_self_left] using congrArg (fun z : ℕ => z % k) hdiff
  rcases ray_normalized_profile hB hU xs hlen hz with h | h | h | h
  · exact h.1
  · rw [h.2.1, h.2.2, mul_zero, Nat.zero_mod, Nat.mod_eq_of_lt (by omega : 1 < k)] at hmod
    omega
  · rw [h.2.1, h.2.2, mul_one, Nat.zero_mod, Nat.mod_eq_of_lt (by omega : 2 < k)] at hmod
    omega
  · rw [h.2.1, h.2.2, mul_zero, Nat.zero_mod, Nat.mod_eq_of_lt (by omega : 2 < k)] at hmod
    omega

/-- Arbitrary guarded ray bases reduce digit sum four to a normalized
power equation. The previously certified gcd-root lemma handles all
additional base factors without assuming the base is a pure 2,3-power. -/
theorem ray_reduces_normalized {B u n k : ℕ}
    (hB : B = 12 * u) (hBpos : 4 < B) (hU : ¬3 ∣ 1 + 4 * u)
    (hmatch : B.factorization 2 = 2 * B.factorization 3)
    (hk : 3 ≤ k) (hdigit : (Nat.digits B (n ^ k)).sum = 4) :
    ∃ q a b c : ℕ, q ^ k = 1 + B ^ a + B ^ b + B ^ c := by
  obtain ⟨xs, hlen, hv⟩ := exists_canonical_powerSum B (n ^ k)
  rw [hdigit] at hlen
  have hn : n ≠ 0 := by
    intro h
    have hl := length_le_powerSum (by omega : 1 < B) xs
    rw [h, zero_pow (by omega : k ≠ 0)] at hv
    omega
  have hne : xs ≠ [] := by intro h; simp [h] at hlen
  obtain ⟨d, hd, hmin⟩ := exists_min_exponent xs hne
  let ys := xs.map (fun e => e - d)
  have hy : ys.length = 4 := by simpa [ys] using hlen
  have hz : 0 ∈ ys := List.mem_map.mpr ⟨d, hd, Nat.sub_self d⟩
  have hfull : n ^ k = B ^ d * powerSum B ys :=
    hv.symm.trans (powerSum_factor_min B d xs hmin)
  have hm := ray_unique_min hB (by omega) hU hmatch hk hy
    (zeroCount_pos_of_mem_zero ys hz) hfull
  have hs : powerSum B ys = 1 + B * powerSum B (predPositive ys) := by
    rw [split_value, hm]
  have hq := residual_power_of_unit (by omega : 0 < k) hn (by omega : B ≠ 0) hs hfull
  have hnd : ¬ B ∣ (Nat.gcd n (powerSum B ys)) ^ k := by
    rw [hq, hs, Nat.add_comm]
    intro h
    have hh := (Nat.dvd_add_iff_right (n := 1)
      (dvd_mul_right B (powerSum B (predPositive ys)))).mpr h
    have hle := Nat.le_of_dvd (by decide : 0 < 1) hh
    omega
  have hsum : (Nat.digits B ((Nat.gcd n (powerSum B ys)) ^ k)).sum = 4 := by
    rw [hq, no_carry_powerCount (by omega : 1 < B) (by omega : ys.length < B), hy]
  obtain ⟨a, b, c, he⟩ := digitSum_four_normalized_of_not_dvd hBpos hnd hsum
  exact ⟨_, a, b, c, he⟩

/-- Sharp guard falsifier: 3372 lies on the valuation ray, but its residue
modulo nine is six and 15³=3375=3372+3 has digit sum four. -/
theorem ray_boundary_control :
    (3372 : ℕ).factorization 2 = 2 * (3372 : ℕ).factorization 3 ∧
      (3372 : ℕ) % 9 = 6 ∧ (Nat.digits 3372 ((15 : ℕ) ^ 3)).sum = 4 := by
  constructor
  · change (12 * 281 : ℕ).factorization 2 = 2 * (12 * 281 : ℕ).factorization 3
    rw [Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Finsupp.add_apply, factor_twelve_two, factor_twelve_three,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (2 : ℕ) ∣ 281),
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (3 : ℕ) ∣ 281)]
    decide
  · decide +kernel

end DigitSumTorus
