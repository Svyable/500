/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import Model539
import Close539Fast
open Finset Erdos539Small
namespace Erdos539Exact

theorem no_six_with_five_cofactors (A : Finset ℕ) (hp : ∀ a ∈ A, 0 < a)
    (hn : A.card = 6) : 6 ≤ (cofactorSet A).card := by
  by_contra h
  have h5 := at_least_five A hp (by omega)
  have hQ : (cofactorSet A).card = 5 := by omega
  obtain ⟨s⟩ := actual_model A hp hn hQ
  exact no_model s

theorem attain_six : ∃ A : Finset ℕ, (∀ a ∈ A, 0 < a) ∧ A.card = 6 ∧
    (cofactorSet A).card = 6 := by
  exact ⟨{1,2,4,8,16,32},by decide,by decide,by decide⟩

theorem h6_exact : IsLeast {q : ℕ | ∃ A : Finset ℕ, (∀ a ∈ A, 0 < a) ∧ A.card = 6 ∧
    (cofactorSet A).card = q} 6 := by
  refine ⟨attain_six, ?_⟩
  rintro q ⟨A,ha,hn,rfl⟩
  exact no_six_with_five_cofactors A ha hn

theorem positive_lower (A : Finset ℕ) (hp : ∀ a ∈ A, 0 < a)
    (hn : A.card ≤ 7) : min 6 A.card ≤ (cofactorSet A).card := by
  by_cases hA6 : A.card = 6
  · have hh := no_six_with_five_cofactors A hp hA6
    omega
  by_cases hA7 : A.card = 7
  · have hh := at_least_six A hp (by omega)
    omega
  by_contra h
  have hc : (cofactorSet A).card ≤ 4 := by omega
  have hh := cofactor_small_bound A hp (cofactorSet A).card (by omega) le_rfl
  simp [show (cofactorSet A).card ≠ 5 by omega] at hh
  omega

theorem cofactor_mono {A B : Finset ℕ} (hAB : A ⊆ B) :
    cofactorSet A ⊆ cofactorSet B := by
  intro x hx
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hx
  exact cofactor_mem (hAB (mem_product.mp hab).1) (hAB (mem_product.mp hab).2)

theorem zero_inclusive_lower (A : Finset ℕ) (hn : A.card ≤ 7) :
    min 6 A.card ≤ (cofactorSet A).card := by
  by_cases hz : 0 ∈ A
  · let B := A.erase 0
    have hp : ∀ a ∈ B, 0 < a := by intro a ha; exact Nat.pos_of_ne_zero (ne_of_mem_erase ha)
    have hb : B.card + 1 = A.card := card_erase_add_one hz
    have hlow := positive_lower B hp (by omega)
    have h0 : 0 ∈ cofactorSet A := by
      simpa using cofactor_mem hz hz
    have hn0 : 0 ∉ cofactorSet B := fun h => (Nat.lt_irrefl 0) (cofactor_pos hp h)
    have hsub : insert 0 (cofactorSet B) ⊆ cofactorSet A :=
      insert_subset h0 (cofactor_mono (erase_subset _ _))
    have hc := card_le_card hsub
    rw [card_insert_of_notMem hn0] at hc
    omega
  · exact positive_lower A (by intro a ha; exact Nat.pos_of_ne_zero (by rintro rfl; exact hz ha)) hn

/-- Exact first seven values for positive integers, and also for the zero-inclusive
definition in Formal Conjectures. The corner-deleted 3×3 box attains h(7)=6. -/
theorem first_seven (n : ℕ) (hn : n ≤ 7) :
    IsLeast {q : ℕ | ∃ A : Finset ℕ, A.card = n ∧ (cofactorSet A).card = q} (min 6 n) := by
  constructor
  · interval_cases n
    · exact ⟨∅,by decide,by decide⟩
    · exact ⟨{1},by decide,by decide⟩
    · exact ⟨{1,2},by decide,by decide⟩
    · exact ⟨{1,2,4},by decide,by decide⟩
    · exact ⟨{1,2,4,8},by decide,by decide⟩
    · exact ⟨{1,2,4,8,16},by decide,by decide⟩
    · exact ⟨{1,2,4,8,16,32},by decide,by decide⟩
    · exact ⟨{2,3,4,6,9,12,18},by decide,by decide⟩
  · rintro q ⟨A,rfl,rfl⟩
    exact zero_inclusive_lower A hn

theorem first_seven_positive (n : ℕ) (hn : n ≤ 7) :
    IsLeast {q : ℕ | ∃ A : Finset ℕ, (∀ a ∈ A, 0 < a) ∧ A.card = n ∧
      (cofactorSet A).card = q} (min 6 n) := by
  constructor
  · interval_cases n
    · exact ⟨∅,by decide,by decide,by decide⟩
    · exact ⟨{1},by decide,by decide,by decide⟩
    · exact ⟨{1,2},by decide,by decide,by decide⟩
    · exact ⟨{1,2,4},by decide,by decide,by decide⟩
    · exact ⟨{1,2,4,8},by decide,by decide,by decide⟩
    · exact ⟨{1,2,4,8,16},by decide,by decide,by decide⟩
    · exact ⟨{1,2,4,8,16,32},by decide,by decide,by decide⟩
    · exact ⟨{2,3,4,6,9,12,18},by decide,by decide,by decide⟩
  · rintro q ⟨A,hp,rfl,rfl⟩
    exact positive_lower A hp hn

#print axioms no_six_with_five_cofactors
#print axioms h6_exact
#print axioms zero_inclusive_lower
#print axioms first_seven
#print axioms first_seven_positive
end Erdos539Exact
