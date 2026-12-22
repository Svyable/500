module
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section
namespace Erdos709
open Finset

theorem divisor_power (p : ℕ) (hp : 0 < p) :
    ∃ B : ℕ, 0 < B ∧ ∀ n : ℕ, 0 < n → n.divisors.card^p ≤ B*n := by
  refine ⟨(p^p)^(2^p),pow_pos (pow_pos hp _) _,?_⟩
  intro n hn
  have small (e : ℕ) : (e+1)^p ≤ p^p * 2^e := by
    have h : e+1 ≤ p*(e/p+1) := by
      have := Nat.mod_add_div e p
      have := Nat.mod_lt e hp
      rw [mul_add,mul_one]
      omega
    calc
      _ ≤ (p*(2^(e/p)))^p := Nat.pow_le_pow_left
        (h.trans (Nat.mul_le_mul_left p (Nat.lt_two_pow_self (n := e/p)))) _
      _ = p^p * 2^(p*(e/p)) := by rw [mul_pow,← pow_mul,mul_comm (e/p)]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.mul_div_le e p))
  have bound (q : ℕ) (hq : q ∈ n.primeFactors) (e : ℕ) :
      (e+1)^p ≤ (if q < 2^p then p^p else 1)*q^e := by
    split
    · exact (small e).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hq).two_le _))
    · rename_i h
      rw [one_mul]
      calc
        _ ≤ (2^e)^p := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := e)) p
        _ = (2^p)^e := by rw [← pow_mul,mul_comm e, pow_mul]
        _ ≤ _ := Nat.pow_le_pow_left (le_of_not_gt h) e
  rw [Nat.card_divisors hn.ne',← prod_pow]
  refine (Finset.prod_le_prod (fun q hq => bound q hq (n.factorization q))).trans ?_
  rw [prod_mul_distrib, ← prod_filter, prod_const]
  have eq : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n := by
    rw [← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hn.ne'
  rw [eq]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (pow_pos hp _)
  simpa only [card_range] using card_le_card
    (show (n.primeFactors.filter fun q => q < 2^p) ⊆ range (2^p) from
      fun q h => mem_range.mpr (mem_filter.mp h).2)
end Erdos709
