import Transfer

namespace PrimePatterns.Selection
open Finset

def triple : Finset ℕ := {0,2310,6930}
def strip : Finset ℕ := {0,2310,4620,6930,9240,11550,13860,16170,18480,20790,23100}

theorem strip_ok : Admissible strip := by
  intro p hp
  by_cases h : 11 < p
  · exact large_prime (by rw [show strip.card = 11 by decide]; exact h)
  have cases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 := by
    have h2 := hp.two_le
    have avoid : p ≠ 4 ∧ p ≠ 6 ∧ p ≠ 8 ∧ p ≠ 9 ∧ p ≠ 10 := by
      refine ⟨?_,?_,?_,?_,?_⟩ <;> intro e <;> subst p <;> revert hp <;> decide
    omega
  rcases cases with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨1,by decide,by simp [strip]⟩

private def bit (b : Bool) : ℕ := if b then 1 else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem eleven : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool,
    (b0 = true ∨ b1 = true ∨ b3 = true) →
    (b1 = true ∨ b2 = true ∨ b4 = true) →
    (b2 = true ∨ b3 = true ∨ b5 = true) →
    (b3 = true ∨ b4 = true ∨ b6 = true) →
    (b4 = true ∨ b5 = true ∨ b7 = true) →
    (b5 = true ∨ b6 = true ∨ b8 = true) →
    (b6 = true ∨ b7 = true ∨ b9 = true) →
    (b7 = true ∨ b8 = true ∨ b10 = true) →
    4 ≤ bit b0 + bit b1 + bit b2 + bit b3 + bit b4 + bit b5 + bit b6 + bit b7 + bit b8 + bit b9 + bit b10 := by decide +kernel

theorem strip_cost {B : Finset ℕ} (hn : ¬ Contains B triple) :
    4 ≤ (strip \ B).card := by
  let b := fun a : ℕ => decide (a ∉ B)
  have row (x : ℕ) : b x = true ∨ b (x+2310) = true ∨ b (x+6930) = true := by
    by_contra! h
    simp only [b,decide_eq_true_eq,not_not] at h
    exact hn ⟨x,by simp [triple,h.1,h.2.1,h.2.2]⟩
  have count := eleven
    (b 0) (b 2310) (b 4620) (b 6930) (b 9240) (b 11550) (b 13860) (b 16170) (b 18480) (b 20790) (b 23100)
    (row 0) (row 2310) (row 4620) (row 6930) (row 9240) (row 11550) (row 13860) (row 16170)
  have he : strip \ B = strip.filter (fun a => a ∉ B) := by ext a; simp
  rw [he,card_filter]
  simpa [strip,bit,b,add_assoc] using count

theorem asymmetric (e : ℕ → ℕ) (growth : ∀ b, ∃ L, ∀ k ≥ L, b ≤ e k)
    {p q : ℕ} (hq : 0 < q) (h : 11*p < 4*q) :
    Achievable triple p q e := by
  refine amplify_witness hq ?_ e growth
  refine ⟨strip,strip_ok,?_⟩
  intro B _ hn
  rw [show strip.card = 11 by decide,Nat.mul_comm p]
  exact h.trans_le (by rw [Nat.mul_comm 4]; exact Nat.mul_le_mul_left _ (strip_cost hn))

end PrimePatterns.Selection
