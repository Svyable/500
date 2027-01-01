/-
SPDX-License-Identifier: Apache-2.0
Independent base-family transfer by Sven Hardy Benson (AI-assisted).
All five modular covers and the mod-11 fifth-power obstruction are credited
to Victor Logvinovich in the already verified imported modules.
The guarded valuation ray and infinite base-family statements are a new
application of those certified mechanisms. No historical priority claim.
-/

module

public import DigitSumTorus.ValuationRay
public import DigitSumTorus.ExponentLift
import Mathlib.Tactic.NormNum

@[expose] public section

namespace DigitSumTorus

/-- All primes of the already certified fixed-base-12 modular cover cohort,
together with eleven for the fifth-power obstruction. -/
def base12CertificatePrimes : List ℕ :=
  [19, 37, 157, 1801, 80749, 5, 13, 29, 89, 233, 659, 4943, 477517, 11]

/-- The mod-11 obstruction needs only the base to be one modulo eleven;
it requires neither a valuation condition nor normalization. -/
theorem fifth_digitSum_ne_four_mod11 {B : ℕ} (hB : 4 < B)
    (hb : B ≡ 1 [MOD 11]) (n : ℕ) : (Nat.digits B (n ^ 5)).sum ≠ 4 := by
  intro h
  obtain ⟨a, b, c, d, heq⟩ := (digitSum_four_iff hB).mp h
  have hs : (1 : ℕ) + 1 + 1 + 1 = 4 := by decide
  have hm : B ^ a + B ^ b + B ^ c + B ^ d ≡ 4 [MOD 11] := by
    simpa only [one_pow, hs] using (((hb.pow a).add (hb.pow b)).add (hb.pow c)).add (hb.pow d)
  rw [← heq] at hm
  change n ^ 5 % 11 = 4 at hm
  rcases fifth_residue_mod11 n with h0 | h1 | h10 <;> omega

/-- The already certified six exponent families transfer to any guarded
valuation-ray base that shares a common power of 12 at every certificate prime.
The congruence exponent r is the same across primes. -/
theorem congruent_base12_ray_digitSum_ne_four {B u k : ℕ}
    (hB : B = 12 * u) (hBpos : 4 < B) (hU : ¬3 ∣ 1 + 4 * u)
    (hmatch : B.factorization 2 = 2 * B.factorization 3)
    (r : ℕ) (hcast : ∀ p ∈ base12CertificatePrimes, (B : ZMod p) = (12 : ZMod p) ^ r)
    (hk : CoveredExponent k) (n : ℕ) : (Nat.digits B (n ^ k)).sum ≠ 4 := by
  have step {q M : ℕ} {ws : List Spec} (hq : 3 ≤ q) (hM : 0 < M)
      (hv : ∀ w ∈ ws, Valid 12 M q w)
      (hc : ∀ a b c : Fin M, survives 12 ws a.val b.val c.val = false)
      (hsub : ∀ w ∈ ws, w.1 ∈ base12CertificatePrimes)
      (hd : q ∣ k) : (Nat.digits B (n ^ k)).sum ≠ 4 := by
    apply digitSum_exclusion_of_exponent_dvd hd _ n
    intro x h
    obtain ⟨y, a, b, c, he⟩ := ray_reduces_normalized hB hBpos hU hmatch hq h
    exact excludes_normalized_power_congruent hM (by omega) hv hc r
      (fun w hw => hcast w.1 (hsub w hw)) y a b c he
  rcases hk with h | h | h | h | h | h
  · apply step (q := 3) (by decide) (by decide) cubes_valid cubes_empty _ h
    intro w hw
    simp only [cubes, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> decide
  · apply step (q := 4) (by decide) (by decide) fourths_valid fourths_empty _ h
    intro w hw
    simp only [fourths, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> decide
  · have h11 := hcast 11 (by decide)
    rw [show (12 : ZMod 11) = 1 by decide +kernel, one_pow] at h11
    have hb : B ≡ 1 [MOD 11] := (ZMod.natCast_eq_natCast_iff B 1 11).mp (by
      simpa only [Nat.cast_one] using h11)
    exact digitSum_exclusion_of_exponent_dvd h (fifth_digitSum_ne_four_mod11 hBpos hb) n
  · apply step (q := 47) (by decide) (by decide) single47_valid single47_empty _ h
    intro w hw
    simp only [single47, List.mem_cons, List.not_mem_nil, or_false] at hw
    subst w
    decide
  · apply step (q := 353) (by decide) (by decide) single353_valid single353_empty _ h
    intro w hw
    simp only [single353, List.mem_cons, List.not_mem_nil, or_false] at hw
    subst w
    decide
  · apply step (q := 3061) (by decide) (by decide) single3061_valid single3061_empty _ h
    intro w hw
    simp only [single3061, List.mem_cons, List.not_mem_nil, or_false] at hw
    subst w
    decide

/-- Every positive integral power of base twelve inherits the six exclusions. -/
theorem base12_power_family_digitSum_ne_four {r k : ℕ} (hr : 0 < r)
    (hk : CoveredExponent k) (n : ℕ) : (Nat.digits (12 ^ r) (n ^ k)).sum ≠ 4 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have hB : (12 : ℕ) ^ (j + 1) = 12 * 12 ^ j := by rw [pow_succ, Nat.mul_comm]
  have hpos : 4 < (12 : ℕ) ^ (j + 1) := by
    rw [pow_succ]
    have h := pow_pos (by decide : 0 < (12 : ℕ)) j
    omega
  have hU : ¬3 ∣ 1 + 4 * (12 : ℕ) ^ j := by
    cases j with
    | zero => decide
    | succ j =>
      rw [pow_succ]
      rintro ⟨v, hv⟩
      omega
  have hmatch : ((12 : ℕ) ^ (j + 1)).factorization 2 =
      2 * ((12 : ℕ) ^ (j + 1)).factorization 3 := by
    rw [power_factorization_apply, power_factorization_apply, factor_twelve_two,
      factor_twelve_three]
    omega
  apply congruent_base12_ray_digitSum_ne_four hB hpos hU hmatch (j + 1) _ hk n
  intro p _
  exact Nat.cast_pow 12 (j + 1)

/-- Product of the distinct certificate primes. -/
def base12PrimeProduct : ℕ := 10735460363805245257970423469142745

/-- An explicit infinite progression of bases, including bases with additional
prime factors, inherits every currently certified base-12 exponent family. -/
theorem base12_progression_digitSum_ne_four (t : ℕ) {k : ℕ}
    (hk : CoveredExponent k) (n : ℕ) :
    (Nat.digits (12 * (1 + 6 * base12PrimeProduct * t)) (n ^ k)).sum ≠ 4 := by
  let u := 1 + 6 * base12PrimeProduct * t
  let B := 12 * u
  have hpos : 4 < B := by dsimp [B, u]; omega
  have hU : ¬3 ∣ 1 + 4 * u := by
    dsimp [u]
    rw [Nat.mul_assoc]
    rintro ⟨v, hv⟩
    omega
  have hmatch : B.factorization 2 = 2 * B.factorization 3 := by
    have hu : u = 1 + 6 * (base12PrimeProduct * t) := by simp only [u, Nat.mul_assoc]
    have h2 : ¬2 ∣ u := by rw [hu]; rintro ⟨v, hv⟩; omega
    have h3 : ¬3 ∣ u := by rw [hu]; rintro ⟨v, hv⟩; omega
    have une : u ≠ 0 := by rw [hu]; omega
    change (12 * u).factorization 2 = 2 * (12 * u).factorization 3
    rw [Nat.factorization_mul (by decide) une, Finsupp.add_apply,
      Finsupp.add_apply, factor_twelve_two, factor_twelve_three,
      Nat.factorization_eq_zero_of_not_dvd h2, Nat.factorization_eq_zero_of_not_dvd h3]
    decide
  apply congruent_base12_ray_digitSum_ne_four (show B = 12 * u from rfl)
    hpos hU hmatch 1 _ hk n
  intro p hp
  have hP : (base12PrimeProduct : ZMod p) = 0 := by
    simp only [base12CertificatePrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  simp only [B, u, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hP, mul_zero, zero_mul,
    add_zero, mul_one, pow_one]
  norm_num

end DigitSumTorus
