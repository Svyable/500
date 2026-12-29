/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Held exact finite parent/raw-data to actual graph correspondence candidate.
-/
import CycleNineR2NativeCore
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
namespace Cycle9Frame

def frameRaw9 (f : C9Loss4.Frame) (i : Fin 10) : List Nat :=
  C9Loss4.rawLabels f ((C9Loss4.parents f).getD i.val [])

theorem frameData_guard9 (f : C9Loss4.Frame) (hf : f∈C9Loss4.residualFrames) :
    ∀ i : Fin 10,
      (C9Loss4.frameData f).q.getD i.val 0=(toMask9 ((C9Loss4.parents f).getD i.val [])).card ∧
      (C9Loss4.frameData f).ell.getD i.val 0=(toMask9 (frameRaw9 f i)).card ∧
      (C9Loss4.frameData f).a2.getD i.val 0=C9Loss4.arc2 (frameRaw9 f i) ∧
      (C9Loss4.frameData f).a4.getD i.val 0=C9Loss4.arc4 (frameRaw9 f i) ∧
      toMask9 (frameRaw9 f i)=univ.filter (fun j=>spokeRep9 (frameDouble9 f) j∈
        toMask9 ((C9Loss4.parents f).getD i.val [])) ∧
      (∀ j : Fin 9,j∈toMask9 (frameRaw9 f i) ↔ j.val∈frameRaw9 f i) := by
  simp only [C9Loss4.residualFrames,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals (subst f; decide +kernel)

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable (T : Cycle9Frame G)

/-- Native parent masks identify each raw cycle label exactly. -/
theorem actual_frame_raw9 (hc : CubicOnSupport G) (hg : GirthSix G)
    (f : C9Loss4.Frame) (hf : f∈C9Loss4.residualFrames) (hD : frameDouble9 f=T.DoubleSet)
    (P : Fin 10 ↪ V)
    (hP : ∀ i : Fin 10,T.childLabels9 (P i)=toMask9 ((C9Loss4.parents f).getD i.val []))
    (i : Fin 10) :
    T.directLabels9 (P i)=toMask9 (frameRaw9 f i) := by
  rw [(frameData_guard9 f hf i).2.2.2.2.1]
  ext j
  rw [T.maskRaw_mem9 hc hg (P i) j,hP i,hD]
  simp

theorem actual_frame_data9 (hc : CubicOnSupport G) (hg : GirthSix G)
    (f : C9Loss4.Frame) (hf : f∈C9Loss4.residualFrames) (hD : frameDouble9 f=T.DoubleSet)
    (P : Fin 10 ↪ V)
    (hP : ∀ i : Fin 10,T.childLabels9 (P i)=toMask9 ((C9Loss4.parents f).getD i.val []))
    (i : Fin 10) :
    (C9Loss4.frameData f).q.getD i.val 0=T.qR1 (P i) ∧
    (C9Loss4.frameData f).ell.getD i.val 0=T.lR1 (P i) ∧
    (C9Loss4.frameData f).a2.getD i.val 0=C9Loss4.arc2 (frameRaw9 f i) ∧
    (C9Loss4.frameData f).a4.getD i.val 0=C9Loss4.arc4 (frameRaw9 f i) ∧
    (∀ j : Fin 9,j∈T.directLabels9 (P i) ↔ j.val∈frameRaw9 f i) := by
  have hd := frameData_guard9 f hf i
  have hq := T.childLabels9_card_eq_q9 hc hg (P i)
  have hr := T.actual_frame_raw9 hc hg f hf hD P hP i
  refine ⟨?_,?_,hd.2.2.1,hd.2.2.2.1,?_⟩
  · rw [hd.1,←hP i]
    exact hq
  · rw [hd.2.1,←hr]
    rfl
  · intro j
    rw [hr]
    exact hd.2.2.2.2.2 j

#print axioms frameData_guard9
#print axioms actual_frame_raw9
#print axioms actual_frame_data9
end Cycle9Frame
end Erdos934Subcubic
