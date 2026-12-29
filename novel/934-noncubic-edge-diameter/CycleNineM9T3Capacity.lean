/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Actual finite cross-domain capacity selection. No Hall sufficiency, no
full PB graph enumeration, no optimistic far and no weighted PP cap. -/
import CycleNineM9T3Blank
import C9StaticCapacity
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false

theorem filter_map_length934 {A B : Type*} (xs : List A) (f : A→B) (p : B→Bool) :
    ((xs.map f).filter p).length=(xs.filter (fun a=>p (f a))).length := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    cases h : p (f a) <;> simp [h,ih]

namespace Cycle9Frame
namespace NineSpokeThreeContext
namespace NativeCoreContext
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {T : Cycle9Frame G} {F : NineSpokeThreeContext T}
variable (K : NativeCoreContext F)
include K

noncomputable def actualCrossRows (K : NativeCoreContext F) : List (List Nat) :=
  (List.range (C9NineThree.Z K.localFrame)).map
    (fun b=>K.blankRow (blankLab T b))

theorem actualCrossRows_length :
    K.actualCrossRows.length=C9NineThree.Z K.localFrame := by simp [actualCrossRows]

theorem actualCrossRows_at {b : Nat} (hb : b<C9NineThree.Z K.localFrame) :
    K.actualCrossRows.getD b []=K.blankRow (blankLab T b) := by
  unfold actualCrossRows
  rw [C9NineFourKey.getD_at _ _ _ (by simpa using hb)]
  simp

theorem local_rem_length :
    K.localPPData.rem.length=C9NineThree.P K.localFrame := by
  simp [localPPData,localFrame,C9NineThree.P]

theorem actualCrossRows_uses (u : Nat) :
    C9StaticCapacity.uses K.actualCrossRows u =
      ((Finset.range (C9NineThree.Z K.localFrame)).filter
        (fun b=>u∈K.crossSelection b)).card := by
  unfold C9StaticCapacity.uses actualCrossRows
  rw [filter_map_length934]
  rw [←List.toFinset_card_of_nodup (List.nodup_range.filter _),List.toFinset_filter]
  have hr : (List.range (C9NineThree.Z K.localFrame)).toFinset=
      Finset.range (C9NineThree.Z K.localFrame) := by ext b; simp
  rw [hr]
  congr 1
  ext b
  simp [crossSelection,List.contains_iff_mem]

theorem actual_can_select :
    C9StaticCapacity.canSelect
      (C9NineThree.domains K.localFrame K.d K.localPPData K.bbList)
      K.localPPData.rem=true := by
  apply C9StaticCapacity.canSelect_of_selection _ _ K.actualCrossRows
  · rw [K.actualCrossRows_length]
    simp [C9NineThree.domains]
  · intro b hb
    rw [K.actualCrossRows_length] at hb
    rw [K.actualCrossRows_at hb]
    exact K.crossSelection_domain hb
  · intro s hs u hu
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hs
    have h := (K.blankRow_mem _ _).mp hu
    rw [K.local_rem_length]
    change u<F.nativeParents.length
    rw [←K.len_parents]
    exact h.1
  · intro u hu
    rw [K.local_rem_length] at hu
    rw [K.actualCrossRows_uses]
    exact K.crossSelection_cap hu

end NativeCoreContext
end NineSpokeThreeContext
end Cycle9Frame
end Erdos934Subcubic
#print axioms Erdos934Subcubic.filter_map_length934
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.actualCrossRows_length
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.actualCrossRows_at
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.local_rem_length
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.actualCrossRows_uses
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.actual_can_select
