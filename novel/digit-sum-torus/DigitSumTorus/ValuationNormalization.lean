/-
SPDX-License-Identifier: Apache-2.0
Independent Lean implementation by Sven Hardy Benson (AI-assisted).
The base-12 valuation reduction is credited to Victor Logvinovich,
Dr-Logvinovich/solved-number-theory-problems@fa0c3bd05ecaa8fa5ac547928c03e1e67c5d89d1,
problem 04 (MIT). No donor code is copied.
-/

module

public import DigitSumTorus.DigitBridge
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace DigitSumTorus

/-- A nonempty finite list of exponents has an attained minimum. -/
theorem exists_min_exponent (xs : List ℕ) (hne : xs ≠ []) :
    ∃ d ∈ xs, ∀ e ∈ xs, d ≤ e := by
  induction xs with
  | nil => exact False.elim (hne rfl)
  | cons a xs ih =>
    by_cases hx : xs = []
    · subst xs
      refine ⟨a, by simp, fun e he => ?_⟩
      have he' : e = a := by simpa using he
      omega
    obtain ⟨d, hd, hmin⟩ := ih hx
    by_cases h : a ≤ d
    · refine ⟨a, by simp, fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact le_rfl
      · exact h.trans (hmin e he)
    · refine ⟨d, List.mem_cons_of_mem _ hd, fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | he
      · omega
      · exact hmin e he

/-- Factor a common least exponent out of every term. -/
theorem powerSum_factor_min (B d : ℕ) (xs : List ℕ)
    (hd : ∀ e ∈ xs, d ≤ e) :
    powerSum B xs = B ^ d * powerSum B (xs.map (fun e => e - d)) := by
  induction xs with
  | nil => simp [powerSum]
  | cons a xs ih =>
    have ha := hd a List.mem_cons_self
    have hr : ∀ e ∈ xs, d ≤ e := fun e he => hd e (List.mem_cons_of_mem _ he)
    have hp : B ^ a = B ^ d * B ^ (a - d) := by
      rw [← pow_add]
      congr 1
      omega
    simp only [powerSum, List.map_cons]
    rw [ih hr, hp, Nat.mul_add]

/-- An occurring zero exponent contributes positive multiplicity. -/
theorem zeroCount_pos_of_mem_zero (xs : List ℕ) (hz : 0 ∈ xs) : 0 < zeroCount xs := by
  induction xs with
  | nil => simp at hz
  | cons a xs ih =>
    cases a with
    | zero => simp [zeroCount]
    | succ a =>
      have h : 0 ∈ xs := by simpa using hz
      exact ih h

/-- Read one component of the ordinary prime factorization of a power. -/
theorem power_factorization_apply (n k p : ℕ) :
    (n ^ k).factorization p = k * n.factorization p := by
  rw [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_id]

private theorem factor_two : (2 : ℕ).factorization 2 = 1 := by
  simpa only [pow_one] using
    (Nat.factorization_pow_self (n := 1) (by decide : Nat.Prime 2))

private theorem factor_three : (3 : ℕ).factorization 3 = 1 := by
  simpa only [pow_one] using
    (Nat.factorization_pow_self (n := 1) (by decide : Nat.Prime 3))

private theorem factor_four_two : (4 : ℕ).factorization 2 = 2 :=
  Nat.factorization_pow_self (n := 2) (by decide : Nat.Prime 2)

theorem factor_twelve_two : (12 : ℕ).factorization 2 = 2 := by
  change (4 * 3 : ℕ).factorization 2 = 2
  rw [Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply, factor_four_two,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (2 : ℕ) ∣ 3)]

theorem factor_twelve_three : (12 : ℕ).factorization 3 = 1 := by
  change (4 * 3 : ℕ).factorization 3 = 1
  rw [Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply, factor_three,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (3 : ℕ) ∣ 4)]

/-- Multiplying by a common power of twelve leaves the signed difference
of the two prime valuations unchanged. -/
theorem common_power_valuation_difference (d S : ℕ) (hS : S ≠ 0) :
    ((12 ^ d * S).factorization 2 : ℤ) - 2 * ((12 ^ d * S).factorization 3 : ℤ) =
      (S.factorization 2 : ℤ) - 2 * (S.factorization 3 : ℤ) := by
  have hp : (12 : ℕ) ^ d ≠ 0 := pow_ne_zero _ (by decide)
  rw [Nat.factorization_mul hp hS, Finsupp.add_apply, Finsupp.add_apply,
    power_factorization_apply, power_factorization_apply, factor_twelve_two,
    factor_twelve_three]
  omega

/-- The exact valuation cases for a four-term normalized sum containing a unit
term. The zero count is the multiplicity of the minimum exponent. In the
three-unit case the remaining term is a genuine positive base power. -/
theorem normalized_factorization_profile (xs : List ℕ) (hlen : xs.length = 4)
    (hz : 0 < zeroCount xs) :
    (zeroCount xs = 1 ∧ (powerSum 12 xs).factorization 2 = 0 ∧
      (powerSum 12 xs).factorization 3 = 0) ∨
    (zeroCount xs = 2 ∧ (powerSum 12 xs).factorization 2 = 1 ∧
      (powerSum 12 xs).factorization 3 = 0) ∨
    (zeroCount xs = 3 ∧ (powerSum 12 xs).factorization 2 = 0 ∧
      (powerSum 12 xs).factorization 3 = 1) ∨
    (zeroCount xs = 4 ∧ (powerSum 12 xs).factorization 2 = 2 ∧
      (powerSum 12 xs).factorization 3 = 0) := by
  let t := powerSum 12 (predPositive xs)
  have hc := split_count xs
  have hs : powerSum 12 xs = zeroCount xs + 12 * t := split_value 12 xs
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
    · have he : powerSum 12 xs = 2 * (1 + 6 * t) := by rw [hs, h]; omega
      have hn : ¬2 ∣ 1 + 6 * t := by rintro ⟨u, hu⟩; omega
      rw [he, Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
        factor_two, Nat.factorization_eq_zero_of_not_dvd hn, add_zero]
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
      have ht : t = 12 ^ e := by simp [t, he, powerSum]
      have hn : ¬3 ∣ 1 + 4 * t := by
        rw [ht]
        cases e with
        | zero => decide
        | succ e =>
          rw [Nat.pow_succ]
          rintro ⟨u, hu⟩
          omega
      have heq : powerSum 12 xs = 3 * (1 + 4 * t) := by rw [hs, h]; omega
      rw [heq, Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
        factor_three, Nat.factorization_eq_zero_of_not_dvd hn, add_zero]
  · have hl : (predPositive xs).length = 0 := by omega
    have hnil := List.eq_nil_of_length_eq_zero hl
    have ht : t = 0 := by simp [t, hnil, powerSum]
    have heq : powerSum 12 xs = 4 := by rw [hs, h, ht]
    refine Or.inr (Or.inr (Or.inr ⟨h, ?_, ?_⟩))
    · rw [heq]
      exact factor_four_two
    · rw [heq]
      exact Nat.factorization_eq_zero_of_not_dvd (by decide)

/-- The factorization profile forces a unique minimum whenever the original
sum is a kth power with k at least three. The resulting exact prime valuations
of n identify the removable common base-12 power. -/
theorem force_unique_minimum {n k d : ℕ} {xs : List ℕ} (hk : 3 ≤ k)
    (hlen : xs.length = 4) (hz : 0 < zeroCount xs)
    (heq : n ^ k = 12 ^ d * powerSum 12 xs) :
    zeroCount xs = 1 ∧ d = k * n.factorization 3 ∧
      n.factorization 2 = 2 * n.factorization 3 := by
  have hpos : powerSum 12 xs ≠ 0 := by
    have h := length_le_powerSum (by decide : 1 < 12) xs
    omega
  have h2 := congrArg (fun z : ℕ => z.factorization 2) heq
  have h3 := congrArg (fun z : ℕ => z.factorization 3) heq
  have hp12 : (12 : ℕ) ^ d ≠ 0 := pow_ne_zero _ (by decide)
  rw [power_factorization_apply, Nat.factorization_mul hp12 hpos,
    Finsupp.add_apply, power_factorization_apply, factor_twelve_two] at h2
  rw [power_factorization_apply, Nat.factorization_mul hp12 hpos,
    Finsupp.add_apply, power_factorization_apply, factor_twelve_three] at h3
  have hdiff : k * n.factorization 2 + 2 * (powerSum 12 xs).factorization 3 =
      k * (2 * n.factorization 3) + (powerSum 12 xs).factorization 2 := by
    nlinarith only [h2, h3]
  have hmod : (2 * (powerSum 12 xs).factorization 3) % k =
      (powerSum 12 xs).factorization 2 % k := by
    simpa only [Nat.mul_add_mod_self_left] using congrArg (fun z : ℕ => z % k) hdiff
  rcases normalized_factorization_profile xs hlen hz with h | h | h | h
  · obtain ⟨hm, hs2, hs3⟩ := h
    rw [hs2] at h2
    rw [hs3] at h3
    have hd : d = k * n.factorization 3 := by omega
    have hm2 : k * n.factorization 2 = k * (2 * n.factorization 3) := by
      nlinarith only [h2, h3]
    exact ⟨hm, hd, Nat.mul_left_cancel (by omega) hm2⟩
  · obtain ⟨_, hs2, hs3⟩ := h
    rw [hs2, hs3, mul_zero, Nat.zero_mod, Nat.mod_eq_of_lt (by omega : 1 < k)] at hmod
    omega
  · obtain ⟨_, hs2, hs3⟩ := h
    rw [hs2, hs3, mul_one, Nat.zero_mod, Nat.mod_eq_of_lt (by omega : 2 < k)] at hmod
    omega
  · obtain ⟨_, hs2, hs3⟩ := h
    rw [hs2, hs3, mul_zero, Nat.zero_mod, Nat.mod_eq_of_lt (by omega : 2 < k)] at hmod
    omega

/-- A base-12 power with the two prime valuations matched is divisible by the
full common base power, and its quotient is coprime to six. -/
theorem factor_matched_twelve {n : ℕ} (hn : n ≠ 0)
    (hmatch : n.factorization 2 = 2 * n.factorization 3) :
    ∃ q : ℕ, n = 12 ^ n.factorization 3 * q ∧
      q = n / 12 ^ n.factorization 3 ∧ Nat.Coprime q 6 := by
  let t := n.factorization 3
  have h2 : 2 ^ (2 * t) ∣ n :=
    (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 2) hn).2
      (by simp [t, hmatch])
  have h3 : 3 ^ t ∣ n :=
    (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 3) hn).2 le_rfl
  have hc : Nat.Coprime (2 ^ (2 * t)) (3 ^ t) :=
    ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  have hp : 12 ^ t = 2 ^ (2 * t) * 3 ^ t := by
    rw [pow_mul, ← mul_pow]
    norm_num
  have hd : 12 ^ t ∣ n := hp.symm ▸ hc.mul_dvd_of_dvd_of_dvd h2 h3
  obtain ⟨q, hq⟩ := hd
  have hqne : q ≠ 0 := by
    intro hz
    apply hn
    rw [hq, hz, mul_zero]
  have hf2 := congrArg (fun z : ℕ => z.factorization 2) hq
  have hf3 := congrArg (fun z : ℕ => z.factorization 3) hq
  rw [Nat.factorization_mul (pow_ne_zero _ (by decide : (12 : ℕ) ≠ 0)) hqne, Finsupp.add_apply,
    power_factorization_apply, factor_twelve_two] at hf2
  rw [Nat.factorization_mul (pow_ne_zero _ (by decide : (12 : ℕ) ≠ 0)) hqne, Finsupp.add_apply,
    power_factorization_apply, factor_twelve_three] at hf3
  have hq2 : q.factorization 2 = 0 := by
    dsimp [t] at hf2
    omega
  have hq3 : q.factorization 3 = 0 := by
    dsimp [t] at hf3
    omega
  have hnd2 : ¬2 ∣ q := by
    intro hd2
    have := (Nat.Prime.dvd_iff_one_le_factorization (by decide : Nat.Prime 2) hqne).1 hd2
    omega
  have hnd3 : ¬3 ∣ q := by
    intro hd3
    have := (Nat.Prime.dvd_iff_one_le_factorization (by decide : Nat.Prime 3) hqne).1 hd3
    omega
  have hc2 := (Nat.coprime_or_dvd_of_prime (by decide : Nat.Prime 2) q).resolve_right hnd2
  have hc3 := (Nat.coprime_or_dvd_of_prime (by decide : Nat.Prime 3) q).resolve_right hnd3
  have hc6 : Nat.Coprime (2 * 3) q := Nat.coprime_mul_iff_left.mpr ⟨hc2, hc3⟩
  refine ⟨q, hq, ?_, hc6.symm⟩
  exact (Nat.div_eq_of_eq_mul_right (pow_pos (by decide : 0 < (12 : ℕ)) _) hq).symm

/-- Collapse any four-term base-12 power sum of exponent at least three to a
normalized power sum with one unit term. The common exponent is the attained
minimum and equals k times the 3-adic valuation of n. The quotient is
coprime to six. -/
theorem collapse_four_powerSum {n k : ℕ} (hk : 3 ≤ k) (xs : List ℕ)
    (hlen : xs.length = 4) (heq : n ^ k = powerSum 12 xs) :
    ∃ d q : ℕ, d ∈ xs ∧ (∀ e ∈ xs, d ≤ e) ∧
      d = k * n.factorization 3 ∧ n.factorization 2 = 2 * n.factorization 3 ∧
      q = n / 12 ^ n.factorization 3 ∧ n = 12 ^ n.factorization 3 * q ∧
      Nat.Coprime q 6 ∧ zeroCount (xs.map (fun e => e - d)) = 1 ∧
      q ^ k = powerSum 12 (xs.map (fun e => e - d)) ∧
      ¬12 ∣ q ^ k ∧ (Nat.digits 12 (q ^ k)).sum = 4 := by
  have hn : n ≠ 0 := by
    intro hz
    have hl := length_le_powerSum (by decide : 1 < 12) xs
    rw [hz, zero_pow (by omega : k ≠ 0)] at heq
    omega
  have hne : xs ≠ [] := by
    intro h
    simp [h] at hlen
  obtain ⟨d, hd, hmin⟩ := exists_min_exponent xs hne
  let ys := xs.map (fun e => e - d)
  have hys : ys.length = 4 := by simpa [ys] using hlen
  have hzmem : 0 ∈ ys := by
    apply List.mem_map.mpr
    exact ⟨d, hd, Nat.sub_self d⟩
  have hz := zeroCount_pos_of_mem_zero ys hzmem
  have hfull : n ^ k = 12 ^ d * powerSum 12 ys :=
    heq.trans (powerSum_factor_min 12 d xs hmin)
  obtain ⟨hm, hde, hmatch⟩ := force_unique_minimum hk hys hz hfull
  obtain ⟨q, hnq, hq, hc⟩ := factor_matched_twelve hn hmatch
  have hpow : n ^ k = 12 ^ d * q ^ k := by
    calc
      n ^ k = (12 ^ n.factorization 3 * q) ^ k := congrArg (fun z : ℕ => z ^ k) hnq
      _ = 12 ^ d * q ^ k := by rw [mul_pow, ← pow_mul, hde, Nat.mul_comm (n.factorization 3) k]
  have hqpow : q ^ k = powerSum 12 ys :=
    Nat.mul_left_cancel (pow_pos (by decide : 0 < (12 : ℕ)) _) (hpow.symm.trans hfull)
  have hnd2 : ¬2 ∣ powerSum 12 ys := by
    rw [split_value, hm]
    rintro ⟨u, hu⟩
    omega
  have hnd : ¬12 ∣ q ^ k := by
    rw [hqpow]
    exact fun hdvd => hnd2 (dvd_trans (by decide : 2 ∣ 12) hdvd)
  have hdigit : (Nat.digits 12 (q ^ k)).sum = 4 := by
    rw [hqpow, no_carry_powerCount (by decide : 1 < 12) (by omega : ys.length < 12), hys]
  exact ⟨d, q, hd, hmin, hde, hmatch, hq, hnq, hc, hm, hqpow, hnd, hdigit⟩

/-- Each normalized exclusion can now be lifted to arbitrary base-12 digit
sum four, without the former nondivisibility hypothesis on n itself. -/
theorem digitSum_four_reduces_normalized {n k : ℕ} (hk : 3 ≤ k)
    (h : (Nat.digits 12 (n ^ k)).sum = 4) :
    ∃ q a b c : ℕ, Nat.Coprime q 6 ∧ q ^ k = 1 + 12 ^ a + 12 ^ b + 12 ^ c := by
  obtain ⟨xs, hlen, hv⟩ := exists_canonical_powerSum 12 (n ^ k)
  rw [h] at hlen
  obtain ⟨_, q, _, _, _, _, _, _, hc, _, _, hnd, hdigit⟩ :=
    collapse_four_powerSum hk xs hlen hv.symm
  obtain ⟨a, b, c, heq⟩ :=
    digitSum_four_normalized_of_not_dvd (B := 12) (by decide) hnd hdigit
  exact ⟨q, a, b, c, hc, heq⟩

end DigitSumTorus
