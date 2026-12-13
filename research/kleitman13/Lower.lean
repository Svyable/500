import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

namespace Kleitman13

abbrev Ground := Fin 13
abbrev Family := Finset (Finset Ground)

/-- Four distinct members, pairwise disjoint. Injection matters if the empty set is present. -/
def HasFour (F : Family) : Prop :=
  ∃ A : Fin 4 → Finset Ground, Function.Injective A ∧
    (∀ i, A i ∈ F) ∧ Pairwise (fun i j => Disjoint (A i) (A j))

def core : Finset Ground := {0,1}
def witness : Family :=
  (Finset.univ : Finset Ground).powerset.filter fun A => 4 ≤ A.card + (A ∩ core).card

theorem witness_noFour : ¬ HasFour witness := by
  rintro ⟨A, _, hA, hdis⟩
  let U := (Finset.univ : Finset (Fin 4))
  have hwt (i : Fin 4) : 4 ≤ (A i).card + (A i ∩ core).card :=
    (Finset.mem_filter.mp (hA i)).2
  have hD : (↑U : Set (Fin 4)).PairwiseDisjoint A := by
    intro i _ j _ hne
    exact hdis hne
  have hD' : (↑U : Set (Fin 4)).PairwiseDisjoint (fun i => A i ∩ core) := by
    intro i _ j _ hne
    exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hdis hne)
  have h₁ : ∑ i ∈ U, (A i).card ≤ 13 := by
    rw [← Finset.card_biUnion hD]
    exact Finset.card_le_univ _
  have h₂ : ∑ i ∈ U, (A i ∩ core).card ≤ 2 := by
    rw [← Finset.card_biUnion hD']
    exact (Finset.card_le_card (Finset.biUnion_subset.mpr
      (fun _ _ => Finset.inter_subset_right))).trans (by decide : core.card ≤ 2)
  have h₃ : (∑ _i ∈ U, 4) ≤ ∑ i ∈ U, ((A i).card + (A i ∩ core).card) :=
    Finset.sum_le_sum (fun i _ => hwt i)
  rw [Finset.sum_add_distrib] at h₃
  have hU : (∑ _i ∈ U, 4) = 16 := by decide
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness_card : witness.card = 7936 := by decide +kernel

#print axioms witness_noFour
#print axioms witness_card

end Kleitman13
