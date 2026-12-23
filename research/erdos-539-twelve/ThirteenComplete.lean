/-
Copyright 2026 Sven Hardy Benson. AI-assisted.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRComplete
import ThirteenWitness
open Finset Erdos539Small
namespace Erdos539Thirteen

theorem thirteen_exact :
    IsLeast {q : ℕ | ∃ A : Finset ℕ,A.card=13 ∧ (cofactorSet A).card=q} 10 :=
  thirteen_exact_of_twelve
    (Erdos539Twelve.twelve_zero_from_bound Erdos539Twelve.twelve_shadow_bound)

theorem thirteen_exact_positive :
    IsLeast {q : ℕ | ∃ A : Finset ℕ,(∀ a∈A,0<a) ∧ A.card=13 ∧ (cofactorSet A).card=q} 10 :=
  thirteen_exact_positive_of_twelve
    (Erdos539Twelve.twelve_zero_from_bound Erdos539Twelve.twelve_shadow_bound)

#print axioms thirteen_exact
#print axioms thirteen_exact_positive
end Erdos539Thirteen
