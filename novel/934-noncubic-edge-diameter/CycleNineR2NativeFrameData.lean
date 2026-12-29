/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Held exact finite parent/raw-data to actual graph correspondence candidate.
-/
import CycleNineR2NativeCore
import C9Loss4ArcSemantics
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

/-- Static finite bit implications are checked directly against the
exact list arcs, not inferred from the numerical search result. -/
theorem frameData_arc_hits9 (f : C9Loss4.Frame) (hf : f∈C9Loss4.residualFrames) :
    ∀ j : Fin 10,
      (frameRaw9 f j).all (fun k=>decide (k<9))=true ∧
      ∀ i : Fin 9,
      ((∃ k∈toMask9 (frameRaw9 f j),k=i ∨ k=i+1) →
        ((C9Loss4.frameData f).a2.getD j.val 0).testBit i.val=true) ∧
      ((∃ k∈toMask9 (frameRaw9 f j),k=i-1 ∨ k=i ∨ k=i+1 ∨ k=i+2) →
        ((C9Loss4.frameData f).a4.getD j.val 0).testBit i.val=true) := by
  simp only [C9Loss4.residualFrames,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals (subst f; decide +kernel)

theorem frameData_bounded_arcs9 (f : C9Loss4.Frame) (hf : f∈C9Loss4.residualFrames) :
    (∀ j : Nat,C9Loss4.Bounded9 ((C9Loss4.frameData f).a2.getD j 0)) ∧
    (∀ j : Nat,C9Loss4.Bounded9 ((C9Loss4.frameData f).a4.getD j 0)) := by
  have hlen := (frame_child_data9 f hf).1
  have h2len : (C9Loss4.frameData f).a2.length=10 := by simp [C9Loss4.frameData,hlen]
  have h4len : (C9Loss4.frameData f).a4.length=10 := by simp [C9Loss4.frameData,hlen]
  constructor
  · intro j
    by_cases hj : j<10
    · let k : Fin 10 := ⟨j,hj⟩
      change C9Loss4.Bounded9 ((C9Loss4.frameData f).a2.getD k.val 0)
      rw [(frameData_guard9 f hf k).2.2.1]
      apply C9Loss4.arc2_bounded
      intro p hp
      exact of_decide_eq_true ((List.all_eq_true.mp (frameData_arc_hits9 f hf k).1) p hp)
    · have hz : (C9Loss4.frameData f).a2.getD j 0=0 := by
        rw [List.getD_eq_getElem?_getD]
        simp [h2len,hj]
      rw [hz]
      intro k hk
      simp
  · intro j
    by_cases hj : j<10
    · let k : Fin 10 := ⟨j,hj⟩
      change C9Loss4.Bounded9 ((C9Loss4.frameData f).a4.getD k.val 0)
      rw [(frameData_guard9 f hf k).2.2.2.1]
      apply C9Loss4.arc4_bounded
      intro p hp
      exact of_decide_eq_true ((List.all_eq_true.mp (frameData_arc_hits9 f hf k).1) p hp)
    · have hz : (C9Loss4.frameData f).a4.getD j 0=0 := by
        rw [List.getD_eq_getElem?_getD]
        simp [h4len,hj]
      rw [hz]
      intro k hk
      simp

theorem native_frame_arc_hits9 (hc : CubicOnSupport G) (hg : GirthSix G)
    (f : C9Loss4.Frame) (hf : f∈C9Loss4.residualFrames) (hD : frameDouble9 f=T.DoubleSet)
    (P : Fin 10 ↪ V)
    (hP : ∀ i : Fin 10,T.childLabels9 (P i)=toMask9 ((C9Loss4.parents f).getD i.val []))
    (j : Fin 10) (i : Fin 9) :
    ((∃ k∈T.directLabels9 (P j),k=i ∨ k=i+1) →
      ((C9Loss4.frameData f).a2.getD j.val 0).testBit i.val=true) ∧
    ((∃ k∈T.directLabels9 (P j),k=i-1 ∨ k=i ∨ k=i+1 ∨ k=i+2) →
      ((C9Loss4.frameData f).a4.getD j.val 0).testBit i.val=true) := by
  rw [T.actual_frame_raw9 hc hg f hf hD P hP j]
  exact (frameData_arc_hits9 f hf j).2 i

#print axioms frameData_arc_hits9
#print axioms frameData_bounded_arcs9
#print axioms native_frame_arc_hits9

#print axioms frameData_guard9
#print axioms actual_frame_raw9
#print axioms actual_frame_data9
end Cycle9Frame
end Erdos934Subcubic
