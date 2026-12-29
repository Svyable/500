/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Actual finite nine-spoke three-direct exclusion (unverified draft). -/
import CycleNineM9T3CensusNative
import C9ThreeDemandAll417
namespace Erdos934Subcubic
open SimpleGraph Finset
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace Cycle9Frame
namespace NineSpokeThreeContext
variable {G : SimpleGraph (Fin 32)} [DecidableRel G.Adj]
variable {T : Cycle9Frame G}
theorem no_nine_spoke_three_direct_fin32 (hd : ∀ v,(G.neighborFinset v).card=3)
    (F : NineSpokeThreeContext T) : False := by
  obtain ⟨A,FA,K,_,_,hm⟩ := F.actual_canonical_frame
  obtain ⟨reqs,c,hv,hc⟩ := C9Collision.certificates417 K.localFrame hm
  exact K.native_tree_false hd reqs c hv hc
end NineSpokeThreeContext
end Cycle9Frame
end Erdos934Subcubic
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.no_nine_spoke_three_direct_fin32
