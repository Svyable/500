import Mathlib.Data.Finset.Card

set_option autoImplicit false
set_option warningAsError true

namespace Kleitman13

/-- A branch proves that no candidate missing-set D of size at most cap
can extend the current forced state while meeting every legal clause.
The excluded block's closure retains deductions across all later nodes. -/
inductive Obstruction {α : Type*} [DecidableEq α]
    (legal : Finset α → Prop) (force : α → Finset α) (cap : ℕ) :
    Finset α → Prop
  | overflow {M} : cap < M.card → Obstruction legal force cap M
  | split {M} (blocks : Finset α) :
      legal blocks →
      (∀ b ∈ blocks, Obstruction legal force cap (M ∪ force b)) →
      Obstruction legal force cap M

/-- Each branch checks the same actual D: coverage is not merely local. -/
theorem obstruction_sound {α : Type*} [DecidableEq α]
    {legal : Finset α → Prop} {force : α → Finset α}
    {cap : ℕ} {M D : Finset α} (cert : Obstruction legal force cap M)
    (hcard : D.card ≤ cap) (hM : M ⊆ D)
    (hmeet : ∀ Q, legal Q → ∃ q ∈ Q, q ∈ D)
    (hforce : ∀ q ∈ D, force q ⊆ D) : False := by
  induction cert with
  | overflow h => exact (Nat.not_lt_of_ge (Finset.card_le_card hM |>.trans hcard)) h
  | split Q hQ _ ih =>
    obtain ⟨q, hq, hqD⟩ := hmeet Q hQ
    exact ih q hq (Finset.union_subset hM (hforce q hqD))

#print axioms obstruction_sound

end Kleitman13
