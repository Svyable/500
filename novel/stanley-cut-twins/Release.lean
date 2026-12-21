import PartitionMultiplicity

namespace CutTwins.Release
open CutTwins CutTwins.Graph CutTwins.Graph.Painted

/-- Ordinary uncoloured cut multiplicities, with the empty cut included. -/
def Counterexample (v m : Nat) : Prop :=
    ∃ a b : Tree, size a = v ∧ size b = v ∧
      (∀ x y, Reach (full a) x y) ∧ (∀ x y, Reach (full b) x y) ∧
      AcyclicByPeeling a ∧ AcyclicByPeeling b ∧
      (∀ x : V a, (neighbours x).length ≤ 3) ∧
      (∀ x : V b, (neighbours x).length ≤ 3) ∧
      ¬ Nonempty (UnrootedIso a b) ∧
      (∀ k ≤ m, ∀ parts, partitionCoeff a k parts = partitionCoeff b k parts) ∧
      v < 6 * 2^(m/2) - 2

theorem fourteen : Counterexample 511 14 := witness14
theorem thirty : Counterexample 8191 30 := conjecture15_falsifier

#print axioms fourteen
#print axioms thirty
#print axioms CutTwins.Graph.Painted.book_tower
end CutTwins.Release
