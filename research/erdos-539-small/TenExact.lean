/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import NineComplete
open Finset Erdos539Small Erdos539Nine
namespace Erdos539Ten
noncomputable section
open Classical

theorem cofactor_mono {A B : Finset ℕ} (h : A⊆B) : cofactorSet A⊆cofactorSet B := by
  intro z hz
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hz
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨h ha,h hb⟩,rfl⟩

/-- The ten-point lower bound is the nine-point theorem, not another
search. Cofactor cardinality is monotone under restriction. -/
theorem ten_lower {A : Finset ℕ} (hA : 10≤A.card) : 8≤(cofactorSet A).card := by
  obtain ⟨B,hBA,hB⟩ := exists_subset_card_eq (show 9≤A.card by omega)
  exact (nine_exact.2 (show (cofactorSet B).card∈{q : ℕ | ∃ A : Finset ℕ,A.card=9 ∧ (cofactorSet A).card=q} from
    ⟨B,hB,rfl⟩)).trans (card_le_card (cofactor_mono hBA))

def tenWitness : Finset ℕ := {4,6,8,9,12,18,24,27,36,54}

set_option maxRecDepth 10000 in
theorem ten_witness : (∀ a∈tenWitness,0<a) ∧ tenWitness.card=10 ∧
    cofactorSet tenWitness={1,2,3,4,6,8,9,27} := by decide

set_option maxRecDepth 10000 in
theorem ten_exact_positive :
    IsLeast {q : ℕ | ∃ A : Finset ℕ,(∀ a∈A,0<a) ∧ A.card=10 ∧ (cofactorSet A).card=q} 8 := by
  refine ⟨⟨tenWitness,ten_witness.1,ten_witness.2.1,?_⟩,?_⟩
  · rw [ten_witness.2.2]; decide
  · rintro q ⟨A,_,ha,rfl⟩
    exact ten_lower ha.ge

set_option maxRecDepth 10000 in
theorem ten_exact : IsLeast {q : ℕ | ∃ A : Finset ℕ,A.card=10 ∧ (cofactorSet A).card=q} 8 := by
  refine ⟨⟨tenWitness,ten_witness.2.1,?_⟩,?_⟩
  · rw [ten_witness.2.2]; decide
  · rintro q ⟨A,hA,rfl⟩
    exact ten_lower hA.ge

#print axioms ten_lower
#print axioms ten_witness
#print axioms ten_exact_positive
#print axioms ten_exact
end
end Erdos539Ten
