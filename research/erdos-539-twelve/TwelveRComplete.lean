/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRKernelComplete
import TwelveRestrictedCert
open Finset Erdos539Small
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem twelve_shadow_bound {ι : Type*} (F : Finset (V ι)) (hF : F.card=12) : 10≤(shadow F).card :=
  twelve_restricted_from_certificate rnodes rnodes_checked rnodes_linked rnodes_init rnodes_end F hF
theorem twelve_exact_positive : IsLeast {q : ℕ | ∃ A : Finset ℕ,(∀ a∈A,0<a) ∧ A.card=12 ∧ (cofactorSet A).card=q} 10 := by
  refine ⟨attainable_twelve,?_⟩
  rintro q ⟨A,hp,hA,rfl⟩
  exact twelve_positive_from_bound twelve_shadow_bound A hp hA
theorem twelve_exact : IsLeast {q : ℕ | ∃ A : Finset ℕ,A.card=12 ∧ (cofactorSet A).card=q} 10 := by
  obtain ⟨A,_,hA,hQ⟩ := attainable_twelve
  refine ⟨⟨A,hA,hQ⟩,?_⟩
  rintro q ⟨B,hB,rfl⟩
  exact twelve_zero_from_bound twelve_shadow_bound B hB
#print axioms twelve_shadow_bound
#print axioms twelve_exact_positive
#print axioms twelve_exact
end Erdos539Twelve
