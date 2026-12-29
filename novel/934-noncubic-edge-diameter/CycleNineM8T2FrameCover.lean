/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Actual eight-spoke/two-direct graph frame belongs to the verified 108-frame census.
This module needs the full numeric census, not its definition-only diagnostics.
-/
import CycleNineM8T2FrameGood
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option linter.unusedSectionVars false
namespace Cycle9Frame
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable (T : Cycle9Frame G)

theorem actual_frame_cover8 (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0}) :
    T.numericFrame8∈C9EightTwo.frames := by
  apply C9EightTwo.explicit_frame_of_facts
  · exact T.actual_directAllowed8 F hD
  · exact T.numericDirect8_count F hD
  · exact T.actual_directGood8 F hD
  · exact T.actual_sharedAllowed8 F hD
  · change T.numericShared8.length≤2
    rw [T.numericShared8_count F hD]
    exact F.cost_and_count.1
  · exact T.actual_frameGood8 F hD

#print axioms actual_frame_cover8
end Cycle9Frame
end Erdos934Subcubic
