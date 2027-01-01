/-
SPDX-License-Identifier: Apache-2.0
Independent base-36 finite covers by Sven Hardy Benson (AI-assisted);
see EqualValuation.lean for method and prior-art credits.
-/

module

public import DigitSumTorus.EqualValuation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace DigitSumTorus

def cube36 : List Spec := [(7, 2)]

theorem cube36_valid : ∀ w ∈ cube36, Valid 36 1 3 w := by
  intro w hw
  simp only [cube36, List.mem_cons, List.not_mem_nil, or_false] at hw
  subst w
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem cube36_empty : ∀ a b c : Fin 1, survives 36 cube36 a.val b.val c.val = false := by
  decide +kernel

def fourth36 : List Spec := [(5, 1)]

theorem fourth36_valid : ∀ w ∈ fourth36, Valid 36 1 4 w := by
  intro w hw
  simp only [fourth36, List.mem_cons, List.not_mem_nil, or_false] at hw
  subst w
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem fourth36_empty : ∀ a b c : Fin 1, survives 36 fourth36 a.val b.val c.val = false := by
  decide +kernel

def fifth36 : List Spec := [(101, 20), (311, 62)]

theorem fifth36_valid : ∀ w ∈ fifth36, Valid 36 5 5 w := by
  intro w hw
  simp only [fifth36, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  all_goals
    refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
    decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem fifth36_empty : ∀ a b c : Fin 5, survives 36 fifth36 a.val b.val c.val = false := by
  intro a
  fin_cases a <;> decide +kernel

def seventh36 : List Spec := [(29, 4), (197, 28), (281, 40), (337, 48)]

theorem seventh36_valid : ∀ w ∈ seventh36, Valid 36 28 7 w := by
  intro w hw
  simp only [seventh36, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  all_goals
    refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
    decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
theorem seventh36_empty : ∀ a b c : Fin 28, survives 36 seventh36 a.val b.val c.val = false := by
  intro a
  fin_cases a <;> decide +kernel

def thirteenth36 : List Spec := [(53, 4), (937, 72), (3433, 264)]

theorem thirteenth36_valid : ∀ w ∈ thirteenth36, Valid 36 13 13 w := by
  intro w hw
  simp only [thirteenth36, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  all_goals
    refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
    decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem thirteenth36_empty : ∀ a b c : Fin 13, survives 36 thirteenth36 a.val b.val c.val = false := by
  intro a
  fin_cases a <;> decide +kernel

/-- The union of primes used by our five independently found covers. -/
def base36CertificatePrimes : List ℕ := [7, 5, 101, 311, 29, 197, 281, 337, 53, 937, 3433]

/-- The exponent family certified here, not a claim about all higher powers. -/
abbrev Covered36 (k : ℕ) : Prop :=
  3 ∣ k ∨ 4 ∣ k ∨ 5 ∣ k ∨ 7 ∣ k ∨ 13 ∣ k

/-- A simultaneous common-power congruence suffices for all five covers. -/
theorem congruent_base36_digitSum_ne_four {B k : ℕ}
    (hB : 36 ∣ B) (hBpos : 4 < B) (hmatch : B.factorization 2 = B.factorization 3)
    (r : ℕ) (hcast : ∀ p ∈ base36CertificatePrimes, (B : ZMod p) = (36 : ZMod p) ^ r)
    (hk : Covered36 k) (n : ℕ) : (Nat.digits B (n ^ k)).sum ≠ 4 := by
  have step {q M : ℕ} {ws : List Spec} (hq : 3 ≤ q) (hM : 0 < M)
      (hv : ∀ w ∈ ws, Valid 36 M q w)
      (hc : ∀ a b c : Fin M, survives 36 ws a.val b.val c.val = false)
      (hsub : ∀ w ∈ ws, w.1 ∈ base36CertificatePrimes)
      (hd : q ∣ k) : (Nat.digits B (n ^ k)).sum ≠ 4 := by
    intro h
    obtain ⟨j, rfl⟩ := hd
    rw [Nat.mul_comm q j, pow_mul] at h
    obtain ⟨x, a, b, c, he⟩ := equal_valuation_reduces_normalized hB hBpos hmatch hq h
    exact excludes_normalized_power_congruent hM (by omega) hv hc r
      (fun w hw => hcast w.1 (hsub w hw)) x a b c he
  rcases hk with h | h | h | h | h
  · apply step (q := 3) (by decide) (by decide) cube36_valid cube36_empty _ h
    intro w hw
    simp only [cube36, List.mem_cons, List.not_mem_nil, or_false] at hw
    subst w
    decide
  · apply step (q := 4) (by decide) (by decide) fourth36_valid fourth36_empty _ h
    intro w hw
    simp only [fourth36, List.mem_cons, List.not_mem_nil, or_false] at hw
    subst w
    decide
  · apply step (q := 5) (by decide) (by decide) fifth36_valid fifth36_empty _ h
    intro w hw
    simp only [fifth36, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> decide
  · apply step (q := 7) (by decide) (by decide) seventh36_valid seventh36_empty _ h
    intro w hw
    simp only [seventh36, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> decide
  · apply step (q := 13) (by decide) (by decide) thirteenth36_valid thirteenth36_empty _ h
    intro w hw
    simp only [thirteenth36, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> decide

theorem base36_factorizations :
    (36 : ℕ).factorization 2 = 2 ∧ (36 : ℕ).factorization 3 = 2 := by
  constructor
  · change (4 * 9 : ℕ).factorization 2 = 2
    rw [Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      show (4 : ℕ).factorization 2 = 2 from
        Nat.factorization_pow_self (n := 2) (by decide : Nat.Prime 2),
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (2 : ℕ) ∣ 9), add_zero]
  · change (4 * 9 : ℕ).factorization 3 = 2
    rw [Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (3 : ℕ) ∣ 4),
      show (9 : ℕ).factorization 3 = 2 from
        Nat.factorization_pow_self (n := 2) (by decide : Nat.Prime 3), zero_add]

/-- Every positive integral power of base 36 inherits all five exclusions. -/
theorem base36_power_digitSum_ne_four {r k : ℕ} (hr : 0 < r)
    (hk : Covered36 k) (n : ℕ) : (Nat.digits (36 ^ r) (n ^ k)).sum ≠ 4 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have hpos : 4 < (36 : ℕ) ^ (j + 1) := by
    rw [pow_succ]
    have h := pow_pos (by decide : 0 < (36 : ℕ)) j
    omega
  apply congruent_base36_digitSum_ne_four
    (show 36 ∣ 36 ^ (j + 1) from ⟨36 ^ j, by rw [pow_succ, Nat.mul_comm]⟩) hpos
    (by rw [power_factorization_apply, power_factorization_apply,
      base36_factorizations.1, base36_factorizations.2]) (j + 1) _ hk n
  intro p _
  exact Nat.cast_pow 36 (j + 1)

/-- Product of the distinct certificate primes. -/
def base36PrimeProduct : ℕ := 101400364446113395138805

/-- An explicit infinite arithmetic family of bases with equal valuations
and the same residues as 36 at every certificate prime. -/
theorem base36_progression_digitSum_ne_four (t : ℕ) {k : ℕ}
    (hk : Covered36 k) (n : ℕ) :
    (Nat.digits (36 * (1 + 6 * base36PrimeProduct * t)) (n ^ k)).sum ≠ 4 := by
  let B := 36 * (1 + 6 * base36PrimeProduct * t)
  have hpos : 4 < B := by dsimp [B]; omega
  have hmatch : B.factorization 2 = B.factorization 3 := by
    let u := base36PrimeProduct * t
    have hu : B = 36 * (1 + 6 * u) := by simp only [B, u, Nat.mul_assoc]
    have h2 : ¬2 ∣ 1 + 6 * u := by rintro ⟨v, hv⟩; omega
    have h3 : ¬3 ∣ 1 + 6 * u := by rintro ⟨v, hv⟩; omega
    rw [hu, Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
      Finsupp.add_apply, base36_factorizations.1, base36_factorizations.2,
      Nat.factorization_eq_zero_of_not_dvd h2, Nat.factorization_eq_zero_of_not_dvd h3]
  apply congruent_base36_digitSum_ne_four
    (show 36 ∣ B from ⟨_, rfl⟩) hpos hmatch 1 _ hk n
  intro p hp
  have hP : (base36PrimeProduct : ZMod p) = 0 := by
    simp only [base36CertificatePrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  simp only [B, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hP, mul_zero, zero_mul, add_zero,
    mul_one, pow_one]
  norm_num

/-- Dropping the equal-valuation condition is a real failure, not just a
defect of the proof: the cube 12^3 is exactly four units in base 432. -/
theorem unequal_base_control :
    (Nat.digits 432 ((12 : ℕ) ^ 3)).sum = 4 := by decide +kernel

/-- Every retained prime in the reduced fifth-power cover is necessary. -/
theorem fifth36_drop_controls :
    survives 36 [(101, 20)] 0 0 1 = true ∧
    survives 36 [(311, 62)] 0 2 4 = true := by decide +kernel

end DigitSumTorus
