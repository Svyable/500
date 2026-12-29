/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Optional native Hall certificate, not needed by the exact capacity search. -/
import CycleNineM9T3Blank
import C9NineThreeNativeHall
namespace Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext
open Finset SimpleGraph
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {T : Cycle9Frame G} {F : NineSpokeThreeContext T}
variable (K : NativeCoreContext F)
include K
theorem no_actual_hall_cut (U : List Nat) (hn : U.Nodup)
    (hU : ∀ b∈U,b<C9NineThree.Z K.localFrame)
    (hbad : C9NineThree.hallCapacity K.localFrame K.localPPData
       (C9NineThree.domains K.localFrame K.d K.localPPData K.bbList) U <
      C9NineThree.hallNeed K.bbList U) : False :=
  no_t3_hall_selection_of_cut K.localFrame K.localPPData K.bbList _
    K.crossSelection U hn hU hbad (fun _ hb=>K.crossSelection_bounds hb)
    (fun _ hb=>K.crossSelection_card hb)
    (fun _ hb _ hu=>K.crossSelection_support hb hu)
    (fun _ hu=>K.crossSelection_cap hu)


end Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.no_actual_hall_cut
