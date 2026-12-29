/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
The final static unweighted PP predicate is necessary for actual graphs. -/
import CycleNineM9T3EdgeCounts
import CycleNineM9T3Capacity
import C9NineThreeFinal
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option linter.unusedSectionVars false
namespace Cycle9Frame
namespace NineSpokeThreeContext
namespace NativeCoreContext
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {T : Cycle9Frame G} {F : NineSpokeThreeContext T}
variable (K : NativeCoreContext F)
include K

theorem actual_bbLegal : C9NineThree.bbLegal K.localFrame K.bbList=true := by
  have hs := congrArg Option.isSome K.bb_safe
  unfold C9NineThree.bbLegal
  apply Bool.and_eq_true.mpr
  refine ⟨?_,by simpa using hs⟩
  apply List.all_eq_true.mpr
  intro b hb
  exact decide_eq_true (K.bb_degree_le3 (List.mem_range.mp hb))

theorem actual_survivesBB :
    C9NineThree.survivesBB K.localFrame K.d K.localPPData=true := by
  apply List.any_eq_true.mpr
  refine ⟨K.bbList,?_,K.actual_can_select⟩
  exact C9NineThree.bbChoices_complete _ _ _ K.bb_unweighted_sublist K.actual_BB_length K.actual_bbLegal

theorem actual_finalOK :
    C9NineThree.finalOK K.localFrame K.d K.localPPData=true := by
  unfold C9NineThree.finalOK
  have hn := K.actual_BB_nonnegative
  have hpp : K.localPPData.pp=K.ppList := rfl
  rw [hpp]
  simp [K.all_ppCover,K.localCross_native,hn,K.actual_survivesBB]

end NativeCoreContext
end NineSpokeThreeContext
end Cycle9Frame
end Erdos934Subcubic
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.actual_bbLegal
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.actual_survivesBB
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.actual_finalOK
