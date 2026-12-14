import Strip

namespace PrimePatterns.Selection
open Finset

abbrev triple := skew 2310
abbrev strip := rail 2310 11

theorem strip_ok : Admissible strip := by
  apply rail_ok (by decide : 0 < 2310)
  intro p h hp
  have h2 := hp.two_le
  have avoid : p ≠ 4 ∧ p ≠ 6 ∧ p ≠ 8 ∧ p ≠ 9 ∧ p ≠ 10 := by
    refine ⟨?_,?_,?_,?_,?_⟩ <;> intro e <;> subst p <;> revert hp <;> decide
  have cases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl <;> decide

theorem strip_cost {B : Finset ℕ} (hn : ¬ Contains B triple) :
    4 ≤ (strip \ B).card := by
  have h : 2*11 ≤ 5*(strip \ B).card + 6 := rail_cost (by decide : 0 < 2310) 11 hn
  omega

theorem asymmetric (e : ℕ → ℕ) (growth : ∀ b, ∃ L, ∀ k ≥ L, b ≤ e k)
    {p q : ℕ} (hq : 0 < q) (h : 11*p < 4*q) :
    Achievable triple p q e := by
  refine amplify_witness hq ?_ e growth
  refine ⟨strip,strip_ok,?_⟩
  intro B _ hn
  rw [show strip.card = 11 from rail_size (by decide : 0 < 2310) 11,Nat.mul_comm p]
  exact h.trans_le (by rw [Nat.mul_comm 4]; exact Nat.mul_le_mul_left _ (strip_cost hn))

end PrimePatterns.Selection
