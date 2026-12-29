/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Actual graph-to-explicit-frame coverage for all three-direct cases.
Conditional on the verified finite table and the actual native premises. -/
import CycleNineM9T3TreeNative
import C9NineThreeCensus
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 12000000
set_option linter.unusedSectionVars false
namespace Cycle9Frame
namespace NineSpokeThreeContext
open NineSpokeFourContext
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {T : Cycle9Frame G} (F : NineSpokeThreeContext T)
include F

theorem actual_canonical_frame :
    ∃ (A : Cycle9Frame G) (FA : NineSpokeThreeContext A)
      (K : NativeCoreContext FA),A.X9s=T.X9s ∧ A.C9s=T.C9s ∧ K.localFrame∈C9NineThree.frames := by
  obtain ⟨A,⟨D⟩,hX,hC,hcan⟩ := F.directContext.exists_canonical
  let FA : NineSpokeThreeContext A :=
    ⟨D.cubic,D.girth,D.edges,D.noFar,D.spokes,D.direct⟩
  obtain ⟨K⟩ := FA.exists_NativeCoreContext
  refine ⟨A,FA,K,hX,hC,?_⟩
  apply C9NineThree.explicit_frame_of_facts
  · exact sorted_sublist
  · exact FA.directContext.sorted_length
  · exact K.frame_directGood hcan
  · exact shared_sublist
  · exact FA.shared_loss_le
  · exact K.frameGood_native

end NineSpokeThreeContext
end Cycle9Frame
end Erdos934Subcubic
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.actual_canonical_frame
