/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0 -/
import CycleNineResidualContract
import CycleNineM7Closure
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem obstruction_residual934 (hc : CubicOnSupport G) (hg : GirthSix G)
    (hm : G.edgeFinset.card=48) (hf : ¬HasFarEdges G 4) :
    ∃ T : Cycle9Frame G,T.residual934 :=
  obstruction_residual934_of_seven_cut hc hg hm hf
    (fun T h=>T.seven_spoke_exclusion9 hc hg hm hf h)

theorem threshold_47_iff_residual934 : Threshold934 47 ↔ Residual934Goal := by
  constructor
  · intro h H _ T hd hg hT
    exact (threshold_47_iff_fin32.mp h) H hd hg
  · intro h
    apply threshold_47_iff_fin32.mpr
    intro H _ hd hg
    by_contra hf
    have hc : CubicOnSupport H := fun _ b _=>hd b
    have hm := cubic_fin32_edges H hd
    obtain ⟨T,hT⟩ := obstruction_residual934 hc hg hm hf
    exact hf (h H T hd hg hT)

#print axioms obstruction_residual934
#print axioms threshold_47_iff_residual934
end Erdos934Subcubic
