/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Actual finite exclusion from verified graph bridge, canonical census, and
23 witnessed trees. -/
import CycleNineM9T4TreeNative
import CycleNineM9T4Census23
import C9CollisionDemandAll23
namespace Erdos934Subcubic
open SimpleGraph Finset
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace Cycle9Frame
namespace NineSpokeFourContext
variable {G : SimpleGraph (Fin 32)} [DecidableRel G.Adj]
variable {T : Cycle9Frame G}

theorem no_nine_spoke_four_direct_fin32 (hd : ∀ v,(G.neighborFinset v).card=3)
    (F : NineSpokeFourContext T) : False := by
  obtain ⟨A,FA,K,_,_,hm⟩ := F.actual_canonical_remaining23 hd
  have hf : K.localFrame=K.zeroBudgetFrame := rfl
  have hr : C9Collision.residualNine23=NativeCoreContext.residual23 := rfl
  have hm' : K.localFrame∈C9Collision.residualNine23 := by rw [hf,hr]; exact hm
  obtain ⟨reqs,c,hv,hc⟩ := C9Collision.certificates23 K.localFrame hm'
  exact K.native_tree_false hd reqs c hv hc

end NineSpokeFourContext
end Cycle9Frame
end Erdos934Subcubic

#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.no_nine_spoke_four_direct_fin32
