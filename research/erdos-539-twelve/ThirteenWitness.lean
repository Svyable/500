/-
Copyright 2026 Sven Hardy Benson. AI-assisted.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import Erdos539
open Finset Erdos539Small
namespace Erdos539Thirteen
set_option maxRecDepth 10000

theorem thirteen_attains :
    ∃ A : Finset ℕ, (∀ a∈A,0<a) ∧ A.card=13 ∧ (cofactorSet A).card=10 :=
  ⟨{8,12,16,18,24,27,36,48,54,72,81,108,162},by decide,by decide,by decide⟩

theorem cofactor_mono {A B : Finset ℕ} (h : A⊆B) : cofactorSet A⊆cofactorSet B := by
  intro z hz
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hz
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨h ha,h hb⟩,rfl⟩

/-- One witness extends the entire exact table as soon as h(12)=10 is certified. -/
theorem thirteen_exact_of_twelve
    (h12 : ∀ A : Finset ℕ, A.card=12 → 10≤(cofactorSet A).card) :
    IsLeast {q : ℕ | ∃ A : Finset ℕ,A.card=13 ∧ (cofactorSet A).card=q} 10 := by
  obtain ⟨A,_,hA,hQ⟩ := thirteen_attains
  refine ⟨⟨A,hA,hQ⟩,?_⟩
  rintro q ⟨B,hB,rfl⟩
  obtain ⟨S,hSB,hS⟩ := exists_subset_card_eq (s:=B) (n:=12) (by omega)
  exact (h12 S hS).trans (card_le_card (cofactor_mono hSB))

theorem thirteen_exact_positive_of_twelve
    (h12 : ∀ A : Finset ℕ, A.card=12 → 10≤(cofactorSet A).card) :
    IsLeast {q : ℕ | ∃ A : Finset ℕ,(∀ a∈A,0<a) ∧ A.card=13 ∧ (cofactorSet A).card=q} 10 := by
  refine ⟨thirteen_attains,?_⟩
  rintro q ⟨B,_,hB,rfl⟩
  obtain ⟨S,hSB,hS⟩ := exists_subset_card_eq (s:=B) (n:=12) (by omega)
  exact (h12 S hS).trans (card_le_card (cofactor_mono hSB))

#print axioms thirteen_attains
#print axioms thirteen_exact_of_twelve
#print axioms thirteen_exact_positive_of_twelve
end Erdos539Thirteen
