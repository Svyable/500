/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Exact residual endpoint after native seven-spoke and eight-spoke/three-direct cuts.
This is a reduction, not the proof of the remaining eight cases. -/
import Endpoint47Bridge
import NoNineBudget
import CycleNineM7Closure
import CycleNineM8T3

namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Ordered internal incidences of any finite vertex set are twice
the number of edges of its induced graph. -/
theorem induced_ordered_even934 (S : Finset V) :
    ∃ e : Nat,(∑ z∈S,degIn G S z)=2*e := by
  classical
  let A : Set V := (↑S : Set V)
  let H := G.induce A
  let _ : Fintype A := Subtype.fintype (Membership.mem A)
  have hloc : ∀ v : A,H.degree v=degIn G S v := by
    intro v
    have hm := congrArg Finset.card (G.map_neighborFinset_induce (s:=A) v)
    rw [card_map,card_neighborFinset_eq_degree] at hm
    change H.degree v=(G.neighborFinset (v:V)∩S).card
    simpa [A,H] using hm
  have hbridge : (∑ v : A,degIn G S v)=∑ z∈S,degIn G S z :=
    (Finset.sum_subtype S (fun _=>Iff.rfl) (degIn G S)).symm
  have hd := H.sum_degrees_eq_twice_card_edges
  rw [sum_congr rfl (fun v _=>hloc v),hbridge] at hd
  exact ⟨H.edgeFinset.card,hd⟩

def Cycle9Frame.directCount934 (T : Cycle9Frame G) : Nat :=
  ∑ x∈T.X9s,degIn G T.X9s x

/-- The residual eight classes, given as ordered spoke-edge counts. -/
def Cycle9Frame.residual934 (T : Cycle9Frame G) : Prop :=
  (T.X9s.card=8 ∧
    (T.directCount934=0 ∨ T.directCount934=2 ∨ T.directCount934=4)) ∨
  (T.X9s.card=9 ∧
    (T.directCount934=0 ∨ T.directCount934=2 ∨ T.directCount934=4 ∨
     T.directCount934=6 ∨ T.directCount934=8))

/-- Every genuine 48-edge no-far obstruction of girth at least six
must contain an actual C9 frame in one of the eight residual classes. -/
theorem obstruction_residual934 (hc : CubicOnSupport G) (hg : GirthSix G)
    (hm : G.edgeFinset.card=48) (hf : ¬HasFarEdges G 4) :
    ∃ T : Cycle9Frame G,T.residual934 := by
  classical
  have hn : ¬NoNineCycle G := by
    intro h
    have hle := cubic_no_nine_le45 G hc hf h
    omega
  have hex : ∃ a : V,∃ p : G.Walk a a,p.IsCycle ∧ p.length=9 := by
    by_contra h
    apply hn
    intro a p hp hl
    exact h ⟨a,p,hp,hl⟩
  obtain ⟨a,p,hcycle,hlen⟩ := hex
  obtain ⟨T⟩ := cycle9_frame_of_walk G hc p hcycle hlen
  refine ⟨T,?_⟩
  have hlo := T.seven_spokes_of_48 hc hg hm hf
  have hhi : T.X9s.card≤9 := by
    change ((univ : Finset (Fin 9)).image T.X).card≤9
    exact le_trans card_image_le (by simp)
  have h7 : T.X9s.card≠7 := fun h=>T.seven_spoke_exclusion9 hc hg hm hf h
  have hb := T.outer9_parity_spoke_budget hc hg hm hf
  obtain ⟨k,hk⟩ := induced_ordered_even934 (G:=G) T.X9s
  change T.directCount934=2*k at hk
  change 780+34*T.directCount934≤124*T.X9s.card at hb
  unfold Cycle9Frame.residual934
  by_cases h8:T.X9s.card=8
  · have h6 := T.eight_spoke_no_three_direct9 hc hg hm hf h8
    change T.directCount934≠6 at h6
    exact Or.inl ⟨h8,by omega⟩
  · exact Or.inr ⟨by omega,by omega⟩

/-- Exactly the unresolved finite no-far classes; no statement
about this proposition's actual proof status is included. -/
def Residual934Goal : Prop :=
  ∀ (H : SimpleGraph (Fin 32)) [DecidableRel H.Adj] (T : Cycle9Frame H),
    (∀ v,(H.neighborFinset v).card=3) →
    GirthSix H → T.residual934 → HasFarEdges H 4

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

#print axioms induced_ordered_even934
#print axioms obstruction_residual934
#print axioms threshold_47_iff_residual934
end Erdos934Subcubic
