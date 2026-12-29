/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Actual per-cycle-edge tariff≥15 for the three-direct case.
Reuse exact verified arithmetic, bit reach and indexed-sum helpers from t4. -/
import CycleNineM9T3Demand
import CycleNineM9T4Tariff
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace Cycle9Frame
namespace NineSpokeThreeContext
open NineSpokeFourContext
namespace NativeCoreContext
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {T : Cycle9Frame G} {F : NineSpokeThreeContext T}
variable (K : NativeCoreContext F)
include K
noncomputable abbrev d := C9NineFourKey.data K.g F.nativeParents

theorem positive_vertex_mem {u : Nat} (hu : u<K.xs.length) : K.lab (18+u)∈T.L9s := by
  rw [K.lab_positive hu,←K.image,List.mem_toFinset]
  exact List.get_mem _ _

theorem parent_mem_of_label {u : Nat} (hu : u<K.xs.length) {r : Fin 9}
    (hr : r∈T.directLabels9 (K.lab (18+u))) : r.val∈F.nativeParents.getD u [] := by
  have hp : u<F.nativeParents.length := by rw [←K.len_parents]; exact hu
  have hg := C9NineThreeNativeKey.parents_row_guard _ _ F.native_shared_guard (F.nativeParents.getD u [])
    (by rw [C9NineFourKey.getD_at _ _ _ hp]; exact List.get_mem _ _)
  rw [← C9NineThreeNativeKey.toMask_mem _ hg.2.1 r,←F.native_parent_at K.xs K.masks hu,F.directContext.childLabels_raw9,←K.lab_positive hu]
  exact hr

theorem row_parent_of_label {u : Nat} (hu : u<K.xs.length) {r : Fin 9}
    (hr : r∈T.directLabels9 (K.lab (18+u))) :
    (K.g.getD (18+u) 0).testBit (9+r.val)=true := by
  apply K.row_positive_step hu r
  rw [K.lab_spoke r]
  exact (T.mem_directLabels9.mp hr).symm

theorem parent_to_cycle {u : Nat} (hu : u<K.xs.length) {r : Fin 9}
    (hr : r∈T.directLabels9 (K.lab (18+u))) : C9Loss4.RowWithin K.g (18+u) 2 r.val :=
  C9Loss4.RowWithin.edge
    (C9Loss4.RowWithin.edge C9Loss4.RowWithin.zero (K.row_parent_of_label hu hr))
    (K.row_symm (K.row_spoke_step r))

theorem directCover_raw4 {u : Nat} (hu : u<K.xs.length) (i : Fin 9)
    (h : T.directCover9 i (K.lab (18+u))=true) :
    (C9NineFourKey.raw4 K.g u).testBit i.val=true := by
  apply C9NineFourKey.raw4_hit _ _ _ i.isLt
  rcases (T.directCover9_spec i (K.lab (18+u))).mp h with ⟨r,hr,hk⟩|⟨k,hk,hi⟩
  · have hpath := K.parent_to_cycle hu hr
    rcases hk with rfl|rfl|rfl|rfl
    · have hstep := K.row_cycle_step (i-1)
      have hi : (i-1)+1=i := (by decide : ∀ j : Fin 9,(j-1)+1=j) i
      rw [hi] at hstep
      exact Or.inl (C9Loss4.near_complete _ _ _ _ (C9Loss4.RowWithin.edge hpath hstep))
    · exact Or.inl (C9Loss4.near_complete _ _ _ _ (hpath.pad (by decide : 2≤3)))
    · exact Or.inr (C9Loss4.near_complete _ _ _ _ (hpath.pad (by decide : 2≤3)))
    · have hstep := K.row_cycle_step (i+1)
      have hi : (i+1)+1=i+2 := (by decide : ∀ j : Fin 9,(j+1)+1=j+2) i
      rw [hi] at hstep
      exact Or.inr (C9Loss4.near_complete _ _ _ _
        (C9Loss4.RowWithin.edge hpath (K.row_symm hstep)))
  · obtain ⟨r,hr,hadj⟩ := T.mem_spokePathLabels9.mp hk
    have hpath : C9Loss4.RowWithin K.g (18+u) 3 k.val :=
      C9Loss4.RowWithin.edge
        (C9Loss4.RowWithin.edge
          (C9Loss4.RowWithin.edge C9Loss4.RowWithin.zero (K.row_parent_of_label hu (T.mem_directLabels9.mpr hadj)))
          (K.row_direct_step hr.symm))
        (K.row_symm (K.row_spoke_step k))
    rcases hi with rfl|rfl
    · exact Or.inl (C9Loss4.near_complete _ _ _ _ hpath)
    · exact Or.inr (C9Loss4.near_complete _ _ _ _ hpath)

theorem thirdCover_arc2 {u : Nat} (hu : u<K.xs.length) (i : Fin 9)
    (h : T.thirdCover9 i (K.lab (18+u))=true) :
    (C9Loss4.arc2 (F.nativeParents.getD u [])).testBit i.val=true := by
  obtain ⟨r,hr,he⟩ := (T.thirdCover9_spec i (K.lab (18+u))).mp h
  have hm := K.parent_mem_of_label hu hr
  apply C9NineFourKey.arc2_hit _ 0 _ _ hm
  rcases he with rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr ((by decide : ∀ j : Fin 9,j.val=((j+1).val+8)%9) i)

theorem parent_card {u : Nat} (hu : u<K.xs.length) :
    (F.nativeParents.getD u []).length=T.qR1 (K.lab (18+u)) := by
  have hp : u<F.nativeParents.length := by rw [←K.len_parents]; exact hu
  let ps := F.nativeParents.getD u []
  have hg := C9NineThreeNativeKey.parents_row_guard _ _ F.native_shared_guard ps
    (by unfold ps; rw [C9NineFourKey.getD_at _ _ _ hp]; exact List.get_mem _ _)
  have hn : (ps.map C9NineThreeNativeKey.label9).Nodup := by
    apply List.Nodup.map_on _ hg.1
    intro a ha b hb he
    have hv := congrArg Fin.val he
    simpa [C9NineThreeNativeKey.label9,Nat.mod_eq_of_lt (hg.2.1 a ha),Nat.mod_eq_of_lt (hg.2.1 b hb)] using hv
  have hcard := List.toFinset_card_of_nodup hn
  rw [List.length_map] at hcard
  change (C9NineThreeNativeKey.toMask (F.nativeParents.getD u [])).card=(F.nativeParents.getD u []).length at hcard
  rw [←F.native_parent_at K.xs K.masks hu,←K.lab_positive hu,T.childLabels9_card_eq_q9 F.cubic F.girth] at hcard
  exact hcard.symm

theorem data_q_at {u : Nat} (hu : u<K.xs.length) :
    K.d.q.getD u 0=(F.nativeParents.getD u []).length := by
  have hp : u<F.nativeParents.length := by rw [←K.len_parents]; exact hu
  change (F.nativeParents.map List.length).getD u 0=(F.nativeParents.getD u []).length
  rw [C9NineFourKey.getD_at _ _ _ (by simpa using hp),C9NineFourKey.getD_at _ _ _ hp]
  simp

theorem data_a2_at {u : Nat} (hu : u<K.xs.length) :
    K.d.a2.getD u 0=C9Loss4.arc2 (F.nativeParents.getD u []) := by
  have hp : u<F.nativeParents.length := by rw [←K.len_parents]; exact hu
  change (F.nativeParents.map C9Loss4.arc2).getD u 0=C9Loss4.arc2 (F.nativeParents.getD u [])
  rw [C9NineFourKey.getD_at _ _ _ (by simpa using hp),C9NineFourKey.getD_at _ _ _ hp]
  simp

theorem data_a4_at {u : Nat} (hu : u<K.xs.length) :
    K.d.a4.getD u 0=C9NineFourKey.raw4 K.g u := by
  have hp : u<F.nativeParents.length := by rw [←K.len_parents]; exact hu
  change ((List.range F.nativeParents.length).map (C9NineFourKey.raw4 K.g)).getD u 0=_
  rw [C9NineFourKey.getD_at _ _ _ (by simpa using hp)]
  simp

def actualPrice (T : Cycle9Frame G) (i : Fin 9) (z : V) : Nat :=
  T.dR1 z*((T.directCover9 i z).toNat+2*(T.thirdCover9 i z).toNat)

noncomputable def numericPrice (K : NativeCoreContext F) (i : Fin 9) (u : Nat) : Nat :=
  (3-K.d.q.getD u 0)*((if (K.d.a4.getD u 0).testBit i.val then 1 else 0)+
    2*(if (K.d.a2.getD u 0).testBit i.val then 1 else 0))

theorem price_point (i : Fin 9) (u : Nat) (hu : u<K.xs.length) :
    actualPrice T i (K.lab (18+u))≤K.numericPrice i u := by
  have hz := T.L_outer_R1 (K.positive_vertex_mem hu)
  have hd := F.qd3 hz
  have hq := K.parent_card hu
  have hD : T.dR1 (K.lab (18+u))=3-K.d.q.getD u 0 := by rw [K.data_q_at hu,hq]; omega
  unfold actualPrice numericPrice
  rw [hD]
  apply Nat.mul_le_mul_left
  have h1 : (T.directCover9 i (K.lab (18+u))).toNat≤
      (if (K.d.a4.getD u 0).testBit i.val then 1 else 0) := by
    cases h : T.directCover9 i (K.lab (18+u)) with
    | false => simp
    | true => rw [K.data_a4_at hu,K.directCover_raw4 hu i h]; simp
  have h2 : (T.thirdCover9 i (K.lab (18+u))).toNat≤
      (if (K.d.a2.getD u 0).testBit i.val then 1 else 0) := by
    cases h : T.thirdCover9 i (K.lab (18+u)) with
    | false => simp
    | true => rw [K.data_a2_at hu,K.thirdCover_arc2 hu i h]; simp
  omega

omit K in
theorem outside_price_zero (i : Fin 9) (z : V) (hq : T.qR1 z=0) :
    actualPrice T i z=0 := by
  have hraw : T.directLabels9 z=∅ := card_eq_zero.mp (T.raw_label_zero_of_no_spoke9 hq)
  have hsp : T.spokePathLabels9 z=∅ := by
    ext k
    rw [T.mem_spokePathLabels9]
    constructor
    · rintro ⟨r,_,hr⟩
      have hm := T.mem_directLabels9.mpr hr
      rw [hraw] at hm
      simp at hm
    · intro h
      simp at h
  have hd : T.directCover9 i z=false := by
    cases h : T.directCover9 i z
    · rfl
    · have hf := (T.directCover9_spec i z).mp h
      simp [hraw,hsp] at hf
  have ht : T.thirdCover9 i z=false := by
    cases h : T.thirdCover9 i z
    · rfl
    · have hf := (T.thirdCover9_spec i z).mp h
      simp [hraw] at hf
  simp [actualPrice,hd,ht]

theorem native_tariff_ge (i : Fin 9) : 15≤C9NineFourKey.tariff F.nativeParents K.d i.val := by
  have hglob := T.outer9_boolean_global_charge F.cubic F.noFar i
  have hdeg := T.outer9_degree_total F.cubic F.girth F.edges
  rw [F.spokes,F.direct] at hdeg
  have htotal :
      (∑ z∈T.O9s,actualPrice T i z)=
        (∑ z∈T.O9s,T.dR1 z*(T.directCover9 i z).toNat)+
          2*(∑ z∈T.O9s,T.dR1 z*(T.thirdCover9 i z).toNat) := by
    have hrel : ∀ z : V,actualPrice T i z = T.dR1 z*(T.directCover9 i z).toNat+
      2*(T.dR1 z*(T.thirdCover9 i z).toNat) := by
        intro z
        rw [actualPrice,mul_add,Nat.mul_left_comm (T.dR1 z) 2]
    rw [sum_congr rfl (fun z _=>hrel z),sum_add_distrib,←mul_sum]
  change (∑ z∈T.O9s,T.dR1 z)≤2*(∑ z∈T.O9s,T.dR1 z*(T.directCover9 i z).toNat)+
    4*(∑ z∈T.O9s,T.dR1 z*(T.thirdCover9 i z).toNat) at hglob
  change (∑ z∈T.O9s,T.dR1 z)+6*9=78+6 at hdeg
  have hO : 15≤∑ z∈T.O9s,actualPrice T i z := by omega
  have hfilter := sum_filter_le_of_zero T.O9s (actualPrice T i) (fun z=>0<T.qR1 z)
    (fun z _ h=>outside_price_zero (T:=T) i z (by omega))
  change (∑ z∈T.O9s,actualPrice T i z)=∑ z∈T.L9s,actualPrice T i z at hfilter
  rw [hfilter,←K.image,List.sum_toFinset _ K.nodup] at hO
  have hs := C9NineFourKey.indexed_sum_le K.xs (actualPrice T i) (K.numericPrice i)
    (fun u hu=>by rw [←K.lab_positive hu]; exact K.price_point i u hu)
  have ht : ((List.range K.xs.length).map (K.numericPrice i)).sum=
      C9NineFourKey.tariff F.nativeParents K.d i.val := by
    rw [K.len_parents,C9NineFourKey.tariff,C9NineFourKey.foldAdd_sum,Nat.zero_add]
    rfl
  rw [ht] at hs
  have hO' : 15≤(K.xs.map (actualPrice T i)).sum := hO
  exact le_trans hO' hs

theorem all_tariffs_ge : (List.range 9).all
    (fun i=>decide (15≤C9NineFourKey.tariff F.nativeParents K.d i))=true := by
  apply List.all_eq_true.mpr
  intro i hi
  exact decide_eq_true (K.native_tariff_ge ⟨i,List.mem_range.mp hi⟩)

theorem positive_safe : (C9Loss4.safeEdges (C9NineThree.directGraph (sortedNumericList T))
    F.nativePositiveEdges).isSome=true := by
  have h := F.native_full_safe K.xs K.nodup K.image K.masks K.lengthEq
  have hs := C9NineFourKey.safe_append_suffix (List.replicate 32 0)
    (baseEdges++sortedCoords T) F.nativePositiveEdges _ h
  exact congrArg Option.isSome hs

end NativeCoreContext
end NineSpokeThreeContext
end Cycle9Frame
end Erdos934Subcubic

#print axioms C9NineFourKey.foldBits_preserve
#print axioms C9NineFourKey.foldBits_hit
#print axioms C9NineFourKey.raw4_hit
#print axioms C9NineFourKey.arc2_preserve
#print axioms C9NineFourKey.arc2_hit
#print axioms C9NineFourKey.foldAdd_sum
#print axioms C9NineFourKey.indexed_sum_le
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.positive_vertex_mem
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.parent_mem_of_label
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.row_parent_of_label
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.parent_to_cycle
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.directCover_raw4
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.thirdCover_arc2
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.parent_card
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.data_q_at
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.data_a2_at
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.data_a4_at
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.price_point
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.outside_price_zero
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.native_tariff_ge
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.all_tariffs_ge
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.positive_safe
