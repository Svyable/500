/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Core row completeness for actual eight-spoke/two-direct-edge geometry.
Held candidate. Positive embedding and index identities remain explicit premises.
-/
import CycleNineM8T2NativeParents
import CycleNineM8T2Demand
import C9Loss4CoreRows
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 12000000
set_option linter.unusedSectionVars false
namespace Cycle9Frame
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable (T : Cycle9Frame G)

theorem rep_value8 : ∀ i : Fin 9,
    (spokeRep9 ({0}:Finset (Fin 9)) i).val=C9EightTwo.rep i.val := by decide +kernel

theorem rep_spoke_fixed8 : ∀ r∈spokeReps9 ({0}:Finset (Fin 9)),
    C9EightTwo.rep r.val=r.val := by decide +kernel

theorem cycle_prev_value8 : ∀ i : Fin 9,((i-1).val+1)%9=i.val := by decide +kernel

theorem nativeBases_complete8 (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0})
    (idx : V→Nat)
    (hC : ∀ i : Fin 9,idx (T.C i)=i.val)
    (hX : ∀ i : Fin 9,idx (T.X i)=C9EightTwo.spoke (C9EightTwo.rep i.val))
    {a b : V} (ha : a∈T.CX9) (hb : b∈T.CX9) (hab : G.Adj a b) :
    (idx a,idx b)∈C9EightTwo.baseEdges T.numericFrame8 ∨
      (idx b,idx a)∈C9EightTwo.baseEdges T.numericFrame8 := by
  rcases mem_union.mp ha with h|h
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    rcases mem_union.mp hb with h|h
    · obtain ⟨j,_,rfl⟩ := mem_image.mp h
      rw [hC,hC]
      rcases (T.cycle9_adj_iff F.cubic F.girth).mp hab with rfl|rfl
      · right
        apply List.mem_append.mpr; left
        exact List.mem_map.mpr ⟨(i-1).val,List.mem_range.mpr (i-1).isLt,
          by simp [cycle_prev_value8]⟩
      · left
        apply List.mem_append.mpr; left
        exact List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩
    · obtain ⟨j,_,rfl⟩ := mem_image.mp h
      rw [hC,hX]
      have he := (T.cycle_spoke9_adj_iff F.cubic F.girth).mp hab
      rw [hD] at he
      have hv := congrArg Fin.val he
      rw [rep_value8,rep_value8] at hv
      left
      apply List.mem_append.mpr; right
      apply List.mem_append.mpr; left
      exact List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,by rw [hv]⟩
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    rcases mem_union.mp hb with h|h
    · obtain ⟨j,_,rfl⟩ := mem_image.mp h
      rw [hC,hX]
      have he := (T.cycle_spoke9_adj_iff F.cubic F.girth).mp hab.symm
      rw [hD] at he
      have hv := congrArg Fin.val he
      rw [rep_value8,rep_value8] at hv
      right
      apply List.mem_append.mpr; right
      apply List.mem_append.mpr; left
      exact List.mem_map.mpr ⟨j.val,List.mem_range.mpr j.isLt,by rw [hv]⟩
    · obtain ⟨j,_,rfl⟩ := mem_image.mp h
      rw [hX,hX]
      let r := spokeRep9 ({0}:Finset (Fin 9)) i
      let s := spokeRep9 ({0}:Finset (Fin 9)) j
      have hr : r∈spokeReps9 {0} := by
        apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
        have ht := spokeRep9_idem T.DoubleSet (T.doubleSet_sparse F.cubic F.girth) i
        rw [hD] at ht
        exact ht
      have hs : s∈spokeReps9 {0} := by
        apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
        have ht := spokeRep9_idem T.DoubleSet (T.doubleSet_sparse F.cubic F.girth) j
        rw [hD] at ht
        exact ht
      have hadj : G.Adj (T.X r) (T.X s) := by
        have hi := T.actual_spoke_rep F.cubic F.girth i
        have hj := T.actual_spoke_rep F.cubic F.girth j
        rw [hD] at hi hj
        exact hi.symm ▸ hj.symm ▸ hab
      have hri : r.val=C9EightTwo.rep i.val := rep_value8 i
      have hsj : s.val=C9EightTwo.rep j.val := rep_value8 j
      rw [←hri,←hsj]
      rcases (T.numericDirect8_adj hr hs).mp hadj with h|h
      · left
        apply List.mem_append.mpr; right
        apply List.mem_append.mpr; right
        exact List.mem_map.mpr ⟨(r.val,s.val),h,rfl⟩
      · right
        apply List.mem_append.mpr; right
        apply List.mem_append.mpr; right
        exact List.mem_map.mpr ⟨(s.val,r.val),h,rfl⟩


theorem nativePositive_complete8 (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0})
    (idx : V→Nat) (P : Fin (C9EightTwo.P T.numericFrame8)↪V)
    (hX : ∀ i : Fin 9,idx (T.X i)=C9EightTwo.spoke (C9EightTwo.rep i.val))
    (hidx : ∀ u,idx (P u)=17+u.val)
    (hP : univ.image P=T.L9s)
    (hlabels : ∀ u,T.childLabels9 (P u)=toMask9 ((C9EightTwo.parents T.numericFrame8).getD u.val []))
    (hbound : ∀ u : Fin (C9EightTwo.P T.numericFrame8),∀ r∈(C9EightTwo.parents T.numericFrame8).getD u.val [],r<9)
    (i : Fin 9) (z : V) (hz : z∈T.L9s) (hadj : G.Adj (T.X i) z) :
    (idx z,idx (T.X i))∈C9EightTwo.positiveEdges T.numericFrame8 := by
  rw [←hP] at hz
  obtain ⟨u,_,rfl⟩ := mem_image.mp hz
  let r := spokeRep9 T.DoubleSet i
  have hr : r∈T.childLabels9 (P u) := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · exact spokeRep9_idem T.DoubleSet (T.doubleSet_sparse F.cubic F.girth) i
    · exact (T.actual_spoke_rep F.cubic F.girth i).symm ▸ hadj
  rw [hlabels u] at hr
  obtain ⟨v,hv,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
  have hv' := hbound u v hv
  have he' := congrArg Fin.val he
  change v%9=r.val at he'
  rw [Nat.mod_eq_of_lt hv'] at he'
  have hrval : r.val=C9EightTwo.rep i.val := by
    change (spokeRep9 T.DoubleSet i).val=C9EightTwo.rep i.val
    rw [hD,rep_value8]
  rw [hidx,hX,←hrval,←he']
  apply List.mem_flatMap.mpr
  exact ⟨u.val,List.mem_range.mpr u.isLt,List.mem_map.mpr ⟨v,hv,rfl⟩⟩

/-- Both row directions are obtained from actual exact edge membership,
using the verified insertion identity for the numeric graph. -/
theorem native_core_edge_bit8 (f : C9EightTwo.Frame) (idx : V→Nat)
    (hvalid : ∀ e∈C9EightTwo.baseEdges f++C9EightTwo.positiveEdges f,
      e.1<32 ∧ e.2<32 ∧ e.1≠e.2)
    {a b : V}
    (h : (idx a,idx b)∈C9EightTwo.baseEdges f++C9EightTwo.positiveEdges f ∨
      (idx b,idx a)∈C9EightTwo.baseEdges f++C9EightTwo.positiveEdges f) :
    ((C9EightTwo.core f).getD (idx a) 0).testBit (idx b)=true := by
  unfold C9EightTwo.core
  apply (C9Loss4.row_addEdges_iff _ _ _ _ (by simpa using hvalid)).mpr
  rcases h with h|h
  · exact Or.inr ⟨(idx a,idx b),h,Or.inl ⟨rfl,rfl⟩⟩
  · exact Or.inr ⟨(idx b,idx a),h,Or.inr ⟨rfl,rfl⟩⟩

theorem numericFrame_demandOK8 (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0})
    (idx : V→Nat) (P : Fin (C9EightTwo.P T.numericFrame8)↪V)
    (hC : ∀ i : Fin 9,idx (T.C i)=i.val)
    (hX : ∀ i : Fin 9,idx (T.X i)=C9EightTwo.spoke (C9EightTwo.rep i.val))
    (hidx : ∀ u,idx (P u)=17+u.val)
    (hP : univ.image P=T.L9s)
    (hlabels : ∀ u,T.childLabels9 (P u)=toMask9 ((C9EightTwo.parents T.numericFrame8).getD u.val []))
    (hbound : ∀ u : Fin (C9EightTwo.P T.numericFrame8),∀ r∈(C9EightTwo.parents T.numericFrame8).getD u.val [],r<9)
    (hvalid : ∀ e∈C9EightTwo.baseEdges T.numericFrame8++C9EightTwo.positiveEdges T.numericFrame8,
      e.1<32 ∧ e.2<32 ∧ e.1≠e.2) :
    C9EightTwo.demandOK (C9EightTwo.core T.numericFrame8)=true := by
  apply T.actual_demandOK8 F T.numericFrame8 idx hC hX
  · intro a ha b hb hab
    apply native_core_edge_bit8 _ idx hvalid
    rcases T.nativeBases_complete8 F hD idx hC hX ha hb hab with h|h
    · exact Or.inl (List.mem_append.mpr (Or.inl h))
    · exact Or.inr (List.mem_append.mpr (Or.inl h))
  · intro i z hz h
    have hm := T.nativePositive_complete8 F hD idx P hX hidx hP hlabels hbound i z hz h
    have hm' : (idx z,idx (T.X i))∈C9EightTwo.baseEdges T.numericFrame8++C9EightTwo.positiveEdges T.numericFrame8 :=
      List.mem_append.mpr (Or.inr hm)
    exact ⟨native_core_edge_bit8 _ idx hvalid (Or.inr hm'),
      native_core_edge_bit8 _ idx hvalid (Or.inl hm')⟩

#print axioms numericFrame_demandOK8
#print axioms rep_value8
#print axioms nativeBases_complete8
end Cycle9Frame
end Erdos934Subcubic
