import Range
import Core22
import Core25
import Core28
import Core31

namespace EK19.Line
open EK19.Big

theorem exact_range (s : Nat) (lo : 6 ≤ s) (hi : s ≤ 10) :
    (∀ f, Valid s f → f.length ≤ size s) ∧
    (∃ f, Valid s f ∧ f.length = size s) := by
  refine ⟨?_,attain s (by omega)⟩
  intro f h
  have cases : s=6 ∨ s=7 ∨ s=8 ∨ s=9 ∨ s=10 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · exact upper19 f h.1 h.2.1 h.2.2
  · exact N22.upper22 f h.1 h.2.1 h.2.2
  · exact N25.upper25 f h.1 h.2.1 h.2.2
  · exact N28.upper28 f h.1 h.2.1 h.2.2
  · exact N31.upper31 f h.1 h.2.1 h.2.2

theorem transition (s : Nat) (lo : 3 ≤ s) (hi : s ≤ 10) :
    (∀ f, Valid s f → f.length ≤ size s) ↔ 6 ≤ s := by
  constructor
  · intro bound
    apply Classical.byContradiction
    intro h
    obtain ⟨f,hf,gt⟩ := beaten s lo (by omega)
    exact Nat.not_lt_of_ge (bound f hf) gt
  · intro h
    exact (exact_range s h hi).1

#print axioms exact_range
#print axioms transition
end EK19.Line
