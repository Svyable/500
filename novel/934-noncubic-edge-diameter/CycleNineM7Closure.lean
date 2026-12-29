/- Copyright 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0 -/
import CycleNineR2NativeHallWitness
import C9Loss4NativeHallClosure

namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
namespace Cycle9Frame
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable (T : Cycle9Frame G)

/-- Actual seven-spoke cubic 48-edge graphs of girth at least six
cannot obstruct a far-edge pair. No assumption of a labelled numeric
completion is made: the coordinates and the Hall cut are derived. -/
theorem seven_spoke_exclusion9
    (hc : CubicOnSupport G) (hg : GirthSix G)
    (hm : G.edgeFinset.card=48) (hf : ¬HasFarEdges G 4)
    (hs : T.X9s.card=7) : False := by
  obtain ⟨T',a,b,c,d,_hC,hX,hDcases,hM,_hOK,hmCode⟩ :=
    T.actual_m7_mask_table9 hc hg hm hf hs
  have hs' : T'.X9s.card=7 := by rw [hX,hs]
  let F : T'.R2EdgeContext := ⟨hc,hg,hm,hf,hs'⟩
  obtain ⟨f,hframe,hD,hMasks⟩ := table_matches_frame9 T'.DoubleSet hDcases a b c d hmCode
  have hMasks' : frameMasks9 f=T'.multiMasks9 := hMasks.trans hM.symm
  obtain ⟨P,hP,hlabels⟩ := R2EdgeContext.actual_positive_embedding9 T' F f hframe hD hMasks'
  obtain ⟨path,B,hB,hshape⟩ := R2EdgeContext.actual_blank_coordinates T' F
  let pp := nativePPList (G:=G) P
  let p := R2EdgeContext.actualPPData9 (G:=G) P f
  let S := nativeCross (G:=G) P B
  have hpp : pp ∈ C9Loss4.ppChoices := F.nativePP_choice_of_image9 P hP
  have hp : C9Loss4.preparePP true (C9Loss4.frameData f) pp=some p := by
    exact F.actual_preparePP9 P hP B hB f hframe hD hlabels
  obtain ⟨hrow,hsize,hDom,hcap⟩ :=
    F.actual_Hall_inputs9 P hP B hB path hshape f hframe hD hlabels
  exact no_native_hall_selection f hframe pp hpp p hp path S hrow hsize hDom hcap

/-- Equivalent direct exclusion of a seven-spoke frame under noFar. -/
theorem seven_spoke_far_edge9 (hc : CubicOnSupport G) (hg : GirthSix G)
    (hm : G.edgeFinset.card=48) (hs : T.X9s.card=7) : HasFarEdges G 4 := by
  by_contra h
  exact T.seven_spoke_exclusion9 hc hg hm h hs

#print axioms seven_spoke_exclusion9
#print axioms seven_spoke_far_edge9
end Cycle9Frame
end Erdos934Subcubic
