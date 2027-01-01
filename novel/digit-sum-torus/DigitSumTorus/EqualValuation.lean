/-
SPDX-License-Identifier: Apache-2.0
Independent research by Sven Hardy Benson (AI-assisted).
The normalization and modular-torus method is motivated by Victor Logvinovich's
base-12 work (fa0c3bd05ecaa8fa5ac547928c03e1e67c5d89d1, MIT).
The generalized valuation argument and base-36 covers below are independently
derived. Related sparse-power theory: Bennett, Bugeaud and Mignotte (2013),
Ann. Sc. Norm. Super. Pisa 12, 941–953,
https://numdam.org/item/ASNSP_2013_5_12_4_941_0/.
No historical priority claim.
-/

module

public import DigitSumTorus.ValuationNormalization
public import DigitSumTorus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

@[expose] public section

namespace DigitSumTorus

/-- If 36 divides the base, the normalized valuations depend only on the
number of unit terms: the 2- and 3-adic profiles are exact. -/
theorem normalized_profile_multiple36 {B : ℕ} (hB : 36 ∣ B) (xs : List ℕ)
    (hlen : xs.length = 4) (hz : 0 < zeroCount xs) :
    (zeroCount xs = 1 ∧ (powerSum B xs).factorization 2 = 0 ∧
      (powerSum B xs).factorization 3 = 0) ∨
    (zeroCount xs = 2 ∧ (powerSum B xs).factorization 2 = 1 ∧
      (powerSum B xs).factorization 3 = 0) ∨
    (zeroCount xs = 3 ∧ (powerSum B xs).factorization 2 = 0 ∧
      (powerSum B xs).factorization 3 = 1) ∨
    (zeroCount xs = 4 ∧ (powerSum B xs).factorization 2 = 2 ∧
      (powerSum B xs).factorization 3 = 0) := by
  obtain ⟨u, hu⟩ := hB
  let t := u * powerSum B (predPositive xs)
  have hs : powerSum B xs = zeroCount xs + 36 * t := by
    calc
      powerSum B xs = zeroCount xs + B * powerSum B (predPositive xs) := split_value B xs
      _ = zeroCount xs + (36 * u) * powerSum B (predPositive xs) := by
        exact congrArg (fun z => zeroCount xs + z * powerSum B (predPositive xs)) hu
      _ = zeroCount xs + 36 * t := by simp only [t, Nat.mul_assoc]
  have hc := split_count xs
  have hcases : zeroCount xs = 1 ∨ zeroCount xs = 2 ∨
      zeroCount xs = 3 ∨ zeroCount xs = 4 := by omega
  rcases hcases with h | h | h | h
  · refine Or.inl ⟨h, ?_, ?_⟩
    all_goals
      apply Nat.factorization_eq_zero_of_not_dvd
      rw [hs, h]
      rintro ⟨v, hv⟩
      omega
  · refine Or.inr (Or.inl ⟨h, ?_, ?_⟩)
    · have he : powerSum B xs = 2 * (1 + 18 * t) := by rw [hs, h]; omega
      have hn : ¬2 ∣ 1 + 18 * t := by rintro ⟨v, hv⟩; omega
      rw [he, Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
        Nat.Prime.factorization_self (by decide : Nat.Prime 2),
        Nat.factorization_eq_zero_of_not_dvd hn, add_zero]
    · apply Nat.factorization_eq_zero_of_not_dvd
      rw [hs, h]
      rintro ⟨v, hv⟩
      omega
  · refine Or.inr (Or.inr (Or.inl ⟨h, ?_, ?_⟩))
    · apply Nat.factorization_eq_zero_of_not_dvd
      rw [hs, h]
      rintro ⟨v, hv⟩
      omega
    · have he : powerSum B xs = 3 * (1 + 12 * t) := by rw [hs, h]; omega
      have hn : ¬3 ∣ 1 + 12 * t := by rintro ⟨v, hv⟩; omega
      rw [he, Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
        Nat.Prime.factorization_self (by decide : Nat.Prime 3),
        Nat.factorization_eq_zero_of_not_dvd hn, add_zero]
  · have hl : (predPositive xs).length = 0 := by omega
    have ht : t = 0 := by simp [t, List.eq_nil_of_length_eq_zero hl, powerSum]
    have he : powerSum B xs = 4 := by rw [hs, h, ht]
    refine Or.inr (Or.inr (Or.inr ⟨h, ?_, ?_⟩))
    · rw [he]
      exact Nat.factorization_pow_self (n := 2) (by decide : Nat.Prime 2)
    · rw [he]
      exact Nat.factorization_eq_zero_of_not_dvd (by decide)

/-- For equal 2- and 3-adic base valuations, a kth power with k≥3
cannot have two, three or four minimum terms. -/
theorem equal_valuation_unique_min {B n k d : ℕ} {xs : List ℕ}
    (hB : 36 ∣ B) (hBpos : 1 < B) (hmatch : B.factorization 2 = B.factorization 3)
    (hk : 3 ≤ k) (hlen : xs.length = 4) (hz : 0 < zeroCount xs)
    (heq : n ^ k = B ^ d * powerSum B xs) : zeroCount xs = 1 := by
  have hs : powerSum B xs ≠ 0 := by
    have h := length_le_powerSum hBpos xs
    omega
  have hp : B ^ d ≠ 0 := pow_ne_zero _ (by omega)
  have h2 := congrArg (fun z : ℕ => z.factorization 2) heq
  have h3 := congrArg (fun z : ℕ => z.factorization 3) heq
  rw [power_factorization_apply, Nat.factorization_mul hp hs, Finsupp.add_apply,
    power_factorization_apply, hmatch] at h2
  rw [power_factorization_apply, Nat.factorization_mul hp hs, Finsupp.add_apply,
    power_factorization_apply] at h3
  have hd : k * n.factorization 2 + (powerSum B xs).factorization 3 =
      k * n.factorization 3 + (powerSum B xs).factorization 2 := by omega
  have hm : (powerSum B xs).factorization 3 % k =
      (powerSum B xs).factorization 2 % k := by
    simpa only [Nat.mul_add_mod_self_left] using congrArg (fun z : ℕ => z % k) hd
  rcases normalized_profile_multiple36 hB xs hlen hz with h | h | h | h
  · exact h.1
  · rw [h.2.1, h.2.2, Nat.zero_mod, Nat.mod_eq_of_lt (by omega : 1 < k)] at hm
    omega
  · rw [h.2.1, h.2.2, Nat.zero_mod, Nat.mod_eq_of_lt (by omega : 1 < k)] at hm
    omega
  · rw [h.2.1, h.2.2, Nat.zero_mod, Nat.mod_eq_of_lt (by omega : 2 < k)] at hm
    omega

/-- A coprime residual factor of a genuine kth power is itself a kth power.
The explicit root gcd(n,S) avoids choosing any prime-factorization witness. -/
theorem residual_power_of_unit {B n k d S t : ℕ} (hk : 0 < k)
    (hn : n ≠ 0) (hB : B ≠ 0) (hS : S = 1 + B * t)
    (heq : n ^ k = B ^ d * S) : (Nat.gcd n S) ^ k = S := by
  have hs : S ≠ 0 := by omega
  have hg : Nat.gcd n S ≠ 0 := by
    intro h
    exact hn (Nat.gcd_eq_zero_iff.mp h).1
  apply Nat.eq_of_factorization_eq (pow_ne_zero _ hg) hs
  intro p
  rw [power_factorization_apply, Nat.factorization_gcd hn hs]
  change k * min (n.factorization p) (S.factorization p) = S.factorization p
  by_cases hprime : p.Prime
  · by_cases hpB : p ∣ B
    · have hnd : ¬ p ∣ S := by
        rw [hS, Nat.add_comm]
        exact fun h => hprime.not_dvd_one
          ((Nat.dvd_add_iff_right (n := 1) (dvd_mul_of_dvd_left hpB t)).mpr h)
      rw [Nat.factorization_eq_zero_of_not_dvd hnd, min_zero, mul_zero]
    · have h := congrArg (fun z : ℕ => z.factorization p) heq
      rw [power_factorization_apply, Nat.factorization_mul (pow_ne_zero _ hB) hs,
        Finsupp.add_apply, power_factorization_apply,
        Nat.factorization_eq_zero_of_not_dvd hpB, mul_zero, zero_add] at h
      have hle : n.factorization p ≤ S.factorization p := by
        rw [← h]
        simpa only [one_mul] using Nat.mul_le_mul_right (n.factorization p) (show 1 ≤ k by omega)
      rw [min_eq_left hle, h]
  · rw [Nat.factorization_eq_zero_of_not_prime n hprime,
      Nat.factorization_eq_zero_of_not_prime S hprime, min_self, mul_zero]

/-- Every base divisible by 36 and with equal 2- and 3-adic valuations
has a normalized four-term representation whenever a kth power has digit sum four. -/
theorem equal_valuation_reduces_normalized {B n k : ℕ}
    (hB : 36 ∣ B) (hBpos : 4 < B) (hmatch : B.factorization 2 = B.factorization 3)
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
  have hm := equal_valuation_unique_min hB (by omega) hmatch hk hy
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

/-- A shared power of a reference base modulo every prime transports its torus
obstruction. The same exponent multiplier is essential at all moduli. -/
theorem excludes_normalized_power_congruent {B C M k : ℕ} {ws : List Spec}
    (hM : 0 < M) (hk : 0 < k) (hv : ∀ w ∈ ws, Valid C M k w)
    (hc : ∀ a b c : Fin M, survives C ws a.val b.val c.val = false)
    (r : ℕ) (hcast : ∀ w ∈ ws, (B : ZMod w.1) = (C : ZMod w.1) ^ r)
    (n a b c : ℕ) : n ^ k ≠ 1 + B ^ a + B ^ b + B ^ c := by
  intro heq
  have htrue : survives C ws ((r * a) % M) ((r * b) % M) ((r * c) % M) = true := by
    unfold survives
    apply List.all_eq_true.mpr
    intro w hw
    obtain ⟨p, e⟩ := w
    obtain ⟨hp, hke, he, hf, hper⟩ := hv (p, e) hw
    have hBper : B ^ M % p = 1 := by
      have hCp : (C : ZMod p) ^ M = 1 := by
        have h := (ZMod.natCast_eq_natCast_iff' (C ^ M) 1 p).2
          (by rw [hper, Nat.mod_eq_of_lt hp.one_lt])
        simpa only [Nat.cast_pow, Nat.cast_one] using h
      have h := (ZMod.natCast_eq_natCast_iff' (B ^ M) 1 p).mp (by
        simp only [Nat.cast_pow, Nat.cast_one, hcast (p, e) hw, ← pow_mul]
        rw [Nat.mul_comm r M, pow_mul, hCp, one_pow])
      simpa only [Nat.mod_eq_of_lt hp.one_lt] using h
    have hpass := passes_of_power hk
      (show Valid B M k (p, e) from ⟨hp, hke, he, hf, hBper⟩) heq
    have hmod : residue B p a b c = residue C p (r * a) (r * b) (r * c) := by
      unfold residue
      apply (ZMod.natCast_eq_natCast_iff' _ _ p).mp
      simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, hcast (p, e) hw, ← pow_mul]
    have hpc : passes B (p, e) a b c = passes C (p, e) (r * a) (r * b) (r * c) := by
      unfold passes
      rw [hmod]
    rw [← passes_periodic (a := r * a) (b := r * b) (c := r * c) hp.one_lt hper,
      ← hpc, passes_periodic (a := a) (b := b) (c := c) hp.one_lt hBper]
    exact hpass
  have hfalse := hc ⟨(r * a) % M, Nat.mod_lt _ hM⟩
    ⟨(r * b) % M, Nat.mod_lt _ hM⟩ ⟨(r * c) % M, Nat.mod_lt _ hM⟩
  rw [htrue] at hfalse
  contradiction

end DigitSumTorus
