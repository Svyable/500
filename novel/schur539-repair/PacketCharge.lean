import RepairCharge

namespace SchurRepair

/-- Class-separated obligations can be charged simultaneously. The hypotheses
require disjointness only within each old color, not between unrelated
recoloring events. All blockers from the same old color must be pooled. -/
theorem class_packet_charge {ι α χ : Type*}
    [DecidableEq ι] [DecidableEq α] [DecidableEq χ]
    (I : Finset ι) (S : ι → Finset α) (D : Finset α)
    (old : α → χ) (cls : ι → χ)
    (hcolor : ∀ i ∈ I, ∀ x ∈ S i, old x = cls i)
    (hwithin : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → cls i = cls j →
      Disjoint (S i) (S j))
    (hhit : ∀ i ∈ I, ∃ x, x ∈ S i ∧ x ∈ D) :
    I.card ≤ D.card := by
  apply disjoint_hit_card I S D _ hhit
  intro i hi j hj hij
  by_cases hc : cls i = cls j
  · exact hwithin i hi j hj hij hc
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    exact hc ((hcolor i hi x hx).symm.trans (hcolor j hj x hy))

end SchurRepair

#print axioms SchurRepair.class_packet_charge
