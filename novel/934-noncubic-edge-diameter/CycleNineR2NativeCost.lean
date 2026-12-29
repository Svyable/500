/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Held actual PP neighbor degree and weighted cost transport candidate.
-/
import CycleNineR2NativePP
import CycleNineR2NativeFrameData
import C9Loss4CoreRows
import C9Loss4NativeChoices
import C9Loss4NativeCost
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
namespace Cycle9Frame
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable (T : Cycle9Frame G)
namespace R2EdgeContext
variable {T} (F : T.R2EdgeContext)
include F

theorem nativePP_choice_of_image9 (P : Fin 10 ↪ V) (hP : univ.image P=T.L9s) :
    nativePPList (G:=G) P ∈ C9Loss4.ppChoices := by
  apply nativePPList_choice
  rw [hP]
  exact F.two_PP_BB.1

theorem nativePP_neighbour_mem9 (P : Fin 10 ↪ V) (u v : Fin 10) :
    v.val∈C9Loss4.neighbours (nativePPList (G:=G) P) u.val ↔ G.Adj (P u) (P v) := by
  rw [C9Loss4.mem_neighbours_iff,nativePPList_adj (G:=G) P u v]

theorem nativePP_neighbour_bound9 (P : Fin 10 ↪ V) (u : Fin 10)
    {v : Nat} (hv : v∈C9Loss4.neighbours (nativePPList (G:=G) P) u.val) : v<10 := by
  rcases (C9Loss4.mem_neighbours_iff _ _ _).mp hv with h|h
  · exact (nativePPList_guard P h).2.1
  · exact (nativePPList_guard P h).1

/-- Exact image, degree and weighted-neighbor cost correspondence
for the actual selected PP list. -/
theorem nativePP_degree_mass9 (P : Fin 10 ↪ V) (hP : univ.image P=T.L9s)
    (f : C9Loss4.Frame) (hf : f∈C9Loss4.residualFrames) (hD : frameDouble9 f=T.DoubleSet)
    (hlabels : ∀ i : Fin 10,T.childLabels9 (P i)=toMask9 ((C9Loss4.parents f).getD i.val []))
    (u : Fin 10) :
    (C9Loss4.neighbours (nativePPList (G:=G) P) u.val).length=T.dL1 (P u) ∧
      ((C9Loss4.neighbours (nativePPList (G:=G) P) u.val).map
        (fun v=>(C9Loss4.frameData f).ell.getD v 0)).sum=T.massR1 (P u) := by
  classical
  let N := C9Loss4.neighbours (nativePPList (G:=G) P) u.val
  let S := N.toFinset
  have hn : N.Nodup := (C9Loss4.ppChoices_edges _ (F.nativePP_choice_of_image9 P hP)).2.2 u.val u.isLt
  have hin : ∀ v∈S,v<10 := fun v hv=>F.nativePP_neighbour_bound9 P u (List.mem_toFinset.mp hv)
  let lab : {v // v∈S}→V := fun v=>P ⟨v.val,hin v.val v.property⟩
  have him : S.attach.image lab=G.neighborFinset (P u)∩T.L9s := by
    ext x
    constructor
    · intro hx
      obtain ⟨v,_,rfl⟩ := mem_image.mp hx
      have hv : v.val∈N := List.mem_toFinset.mp v.property
      have he := (F.nativePP_neighbour_mem9 P u ⟨v.val,hin v.val v.property⟩).mp hv
      refine mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he,?_⟩
      rw [←hP]
      exact mem_image.mpr ⟨⟨v.val,hin v.val v.property⟩,mem_univ _,rfl⟩
    · intro hx
      obtain ⟨he,hxL⟩ := mem_inter.mp hx
      rw [←hP] at hxL
      obtain ⟨v,_,rfl⟩ := mem_image.mp hxL
      have hv : v.val∈S := List.mem_toFinset.mpr
        ((F.nativePP_neighbour_mem9 P u v).mpr ((G.mem_neighborFinset _ _).mp he))
      exact mem_image.mpr ⟨⟨v.val,hv⟩,mem_attach _ _,rfl⟩
  have hinj : Set.InjOn lab (S.attach : Set {v // v∈S}) := by
    intro a ha b hb he
    exact Subtype.ext (congrArg Fin.val (P.injective he))
  have hcard := card_image_iff.mpr hinj
  rw [him,card_attach] at hcard
  constructor
  · change N.length=T.dL1 (P u)
    change T.dL1 (P u)=S.card at hcard
    rw [hcard]
    exact (List.toFinset_card_of_nodup hn).symm
  · change (N.map (fun v=>(C9Loss4.frameData f).ell.getD v 0)).sum=T.massR1 (P u)
    rw [←List.sum_toFinset _ hn,T.massL_R1,←him,sum_image hinj]
    rw [←Finset.sum_attach S]
    apply sum_congr rfl
    intro v hv
    exact (T.actual_frame_data9 F.cubic F.girth f hf hD P hlabels
      ⟨v.val,hin v.val v.property⟩).2.1

/-- Numeric two-edge tariff inherits the exact native q*mass cap. -/
theorem nativePP_cost9 (P : Fin 10 ↪ V) (hP : univ.image P=T.L9s)
    (f : C9Loss4.Frame) (hf : f∈C9Loss4.residualFrames) (hD : frameDouble9 f=T.DoubleSet)
    (hlabels : ∀ i : Fin 10,T.childLabels9 (P i)=toMask9 ((C9Loss4.parents f).getD i.val [])) :
    C9Loss4.ppCost (C9Loss4.frameData f) (nativePPList (G:=G) P)≤6 := by
  classical
  rw [C9Loss4.ppCost_eq_incidence_of_choice _ _ (F.nativePP_choice_of_image9 P hP)]
  rw [←Fin.sum_univ_eq_sum_range]
  have hloc : ∀ u : Fin 10,
      (C9Loss4.frameData f).q.getD u.val 0 *
        ((C9Loss4.neighbours (nativePPList (G:=G) P) u.val).map
          (fun v=>(C9Loss4.frameData f).ell.getD v 0)).sum =
      T.qR1 (P u)*T.massR1 (P u) := by
    intro u
    rw [(T.actual_frame_data9 F.cubic F.girth f hf hD P hlabels u).1,
      (F.nativePP_degree_mass9 P hP f hf hD hlabels u).2]
  rw [sum_congr rfl (fun u _=>hloc u)]
  have he : (∑ u : Fin 10,T.qR1 (P u)*T.massR1 (P u))=
      ∑ z∈T.L9s,T.qR1 z*T.massR1 z := by
    rw [←hP,sum_image]
    intro u hu v hv hh
    exact P.injective hh
  rw [he]
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>Nat.zero_le _)).trans F.cost_budget

end R2EdgeContext
#print axioms R2EdgeContext.nativePP_choice_of_image9
#print axioms R2EdgeContext.nativePP_neighbour_mem9
#print axioms R2EdgeContext.nativePP_degree_mass9
#print axioms R2EdgeContext.nativePP_cost9
end Cycle9Frame
end Erdos934Subcubic
