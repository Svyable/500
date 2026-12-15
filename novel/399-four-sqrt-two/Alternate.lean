module

public import Packing

@[expose] public section
namespace Contact399
variable {n : ℕ}

/-- A second mask on the same exterior supports the triple and an extra direction. -/
def Extendible (C : Finset (W n)) (q : W n) (a b c : Fin n) : Prop :=
  Valid C q a b c ∧ ∃ r, q ≠ r ∧ Same a b c q r ∧ Valid C r a b c ∧ 4 ≤ (dirs C r).card

end Contact399
