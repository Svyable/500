/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
General pair/triple shared parent masks on nine distinct spokes.
The mask encoding uses only actual native child-label finsets. -/
import CycleNineM9T3
import CycleNineM9T4Parents
import C9NineThreeModel
namespace C9NineThreeNativeKey
open Finset C9Loss4
def label9 (u : Nat) : Fin 9 := ⟨u%9,Nat.mod_lt _ (by decide)⟩
def toMask (ls : List Nat) : Finset (Fin 9) := (ls.map label9).toFinset
def maskList (M : Finset (Fin 9)) : List Nat :=
  (List.range 9).filter fun u=>decide (label9 u∈M)

theorem label9_val : ∀ i : Fin 9,label9 i.val=i := by decide +kernel
theorem maskList_mem : ∀ (M : Finset (Fin 9)) (i : Fin 9), i.val∈maskList M↔i∈M := by decide +kernel
theorem maskList_toMask : ∀ M : Finset (Fin 9),toMask (maskList M)=M := by decide +kernel
theorem maskList_length : ∀ M : Finset (Fin 9),(maskList M).length=M.card := by decide +kernel
theorem maskList_candidate : ∀ M : Finset (Fin 9),2≤M.card→M.card≤3→
    maskList M∈C9NineThree.sharedCandidates := by decide +kernel
theorem candidate_nodup : C9NineThree.sharedCandidates.Nodup := by decide +kernel
theorem candidate_reverse :
    C9NineThree.sharedCandidates.all (fun s=>decide (maskList (toMask s)=s))=true := by decide +kernel
theorem candidate_pair_guard :
    C9NineThree.sharedCandidates.all (fun s=>
      (unorderedPairs s).all (fun e=>decide (e.1<9 ∧ e.2<9 ∧ e.1<e.2 ∧ e.1∈s ∧ e.2∈s)))=true := by decide +kernel
theorem candidate_labels_guard :
    C9NineThree.sharedCandidates.all (fun s=>s.all (fun u=>decide (u<9)))=true := by decide +kernel
end C9NineThreeNativeKey

namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace Cycle9Frame
namespace NineSpokeDirectContext
open NineSpokeFourContext
variable {T : Cycle9Frame G} {t : Nat} (F : NineSpokeDirectContext T t)
include F

omit F in
theorem coreLab_spoke (i : Fin 9) : coreLab T (9+i.val)=T.X i := by
  have hn : ¬9+i.val<9 := by omega
  have hv : 9+i.val<18 := by omega
  simp [coreLab,hn,hv]

omit F in
theorem coreLab_mem_CX9 {a : Nat} (ha : a<18) : coreLab T a∈T.CX9 := by
  by_cases h : a<9
  · simpa [coreLab,h] using T.C_mem_CX9 ⟨a,h⟩
  · have hv : a-9<9 := by omega
    simpa [coreLab,h,ha] using T.X_mem_CX9 ⟨a-9,hv⟩

theorem sorted_neighbours_card (u : Fin 9) :
    (C9Loss4.neighbours (sortedNumericList T) u.val).length=(T.directNbr9 u).card := by
  have he : (C9Loss4.neighbours (sortedNumericList T) u.val).toFinset=
      (T.directNbr9 u).image Fin.val := by
    ext v
    rw [List.mem_toFinset,F.sorted_neighbours_mem]
  have hc := congrArg Finset.card he
  rw [List.toFinset_card_of_nodup (F.sorted_neighbours_nodup _),
    card_image_of_injective _ Fin.val_injective] at hc
  exact hc

theorem spare_at_shared {z : V} (hz : z∈T.O9s) {i : Fin 9}
    (ha : G.Adj (T.X i) z) : (C9Loss4.neighbours (sortedNumericList T) i.val).length<2 := by
  rw [F.sorted_neighbours_card,F.directNbr_card]
  have hp := T.spoke_cycle_positive9 (T.X9s_mem i)
  have hd := T.spoke_degree_partition9 F.cubic F.girth (T.X9s_mem i)
  have ho : 0<degIn G T.O9s (T.X i) := card_pos.mpr
    ⟨z,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ha,hz⟩⟩
  omega

theorem directGraph_row (a b : Nat)
    (h : ((C9NineThree.directGraph (sortedNumericList T)).getD a 0).testBit b=true) :
    G.Adj (coreLab T a) (coreLab T b) ∧ a<18 ∧ b<18 := by
  have hp : (baseEdges++sortedCoords T).Perm (coreEdges (T:=T)) :=
    F.sortedCoords_perm.append_left baseEdges
  have hv : ∀ e∈baseEdges++sortedCoords T,
      e.1<(List.replicate 32 (0:Nat)).length ∧ e.2<(List.replicate 32 (0:Nat)).length ∧ e.1≠e.2 := by
    intro e he
    have hb := F.coreEdges_bounds e (hp.mem_iff.mp he)
    exact ⟨by simpa using (lt_trans hb.1 (by decide : 18<32)),
      by simpa using (lt_trans hb.2.1 (by decide : 18<32)),hb.2.2⟩
  change ((C9Loss4.addEdges (List.replicate 32 0) (baseEdges++sortedCoords T)).getD a 0).testBit b=true at h
  rcases C9NineFourKey.addEdges_row_origin _ _ hv a b h with h|⟨e,he,hr|hr⟩
  · have hz : ∀ n k : Nat, (List.replicate n (0:Nat)).getD k 0=0 := by
      intro n
      induction n with
      | zero => intro k; rfl
      | succ n ih =>
        intro k
        cases k with
        | zero => rfl
        | succ k => rw [List.replicate_succ,List.getD_cons_succ]; exact ih k
    rw [hz 32 a] at h
    simp at h
  · have hd := F.coreEdges_bounds e (hp.mem_iff.mp he)
    have ha := F.coreEdges_actual e (hp.mem_iff.mp he)
    rw [←hr] at hd ha
    exact ⟨ha,hd.1,hd.2.1⟩
  · have hd := F.coreEdges_bounds e (hp.mem_iff.mp he)
    have ha := F.coreEdges_actual e (hp.mem_iff.mp he)
    have he' : e=(b,a) := by simpa using (congrArg Prod.swap hr).symm
    rw [he'] at hd ha
    exact ⟨ha.symm,hd.2.1,hd.1⟩

theorem sharedPair_near_false {i j : Fin 9} (hij : i≠j) {z : V}
    (hz : z∈T.O9s) (hi : G.Adj (T.X i) z) (hj : G.Adj (T.X j) z) :
    C9Loss4.near (C9NineThree.directGraph (sortedNumericList T)) (9+i.val) (9+j.val) 3=false := by
  by_contra hh
  have htrue : C9Loss4.near (C9NineThree.directGraph (sortedNumericList T)) (9+i.val) (9+j.val) 3=true := by
    cases h : C9Loss4.near (C9NineThree.directGraph (sortedNumericList T)) (9+i.val) (9+j.val) 3 <;> simp_all
  have hw := C9Loss4.near_sound _ _ _ _ htrue
  have hz' := (mem_sdiff.mp hz).2
  have hi' : G.Adj (coreLab T (9+i.val)) z := by rw [coreLab_spoke]; exact hi
  have hj' : G.Adj (coreLab T (9+j.val)) z := by rw [coreLab_spoke]; exact hj
  have hn : coreLab T (9+i.val)≠coreLab T (9+j.val) := by
    rw [coreLab_spoke,coreLab_spoke]
    exact fun e=>hij (F.X_injective e)
  let q : G.Walk (coreLab T (9+i.val)) (coreLab T (9+j.val)) :=
    .cons hi' (.cons hj'.symm .nil)
  have hq : q.IsPath := by simp [q,Walk.isPath_def,hi'.ne,hj'.symm.ne,hn]
  let e : Sym2 V := s(coreLab T (9+i.val),z)
  have he : e∈q.edges := by simp [e,q]
  apply C9Loss4Native.rowWithin_excluded_path G (coreLab T) _ F.girth q hq he (by change (3:Nat)+2≤5; decide) _ hw
  intro a b h
  obtain ⟨ha,hab,hbb⟩ := F.directGraph_row a b h
  refine ⟨ha,?_⟩
  intro heq
  rcases Sym2.eq_iff.mp heq with ⟨_,h⟩|⟨h,_⟩
  · exact hz' (h ▸ coreLab_mem_CX9 hbb)
  · exact hz' (h ▸ coreLab_mem_CX9 hab)



theorem childLabels_raw9 (z : V) : T.childLabels9 z=T.directLabels9 z := by
  ext r
  simp [childLabels9,F.reps_all,T.mem_directLabels9]

end NineSpokeDirectContext

namespace NineSpokeThreeContext
open NineSpokeFourContext C9NineThreeNativeKey
variable {T : Cycle9Frame G} (F : NineSpokeThreeContext T)
include F

theorem actual_shared_allowed {z : V} (hz : z∈T.multiChildren9) :
    maskList (T.childLabels9 z)∈C9NineThree.sharedAllowed (sortedNumericList T) := by
  have hzO : z∈T.O9s := (mem_filter.mp hz).1
  have hcard : 2≤(T.childLabels9 z).card := (mem_filter.mp hz).2
  have hc := maskList_candidate _ hcard (T.childLabels9_card F.cubic F.girth z)
  apply List.mem_filter.mpr
  refine ⟨hc,?_⟩
  change (maskList (T.childLabels9 z)).all
      (fun u=>decide ((C9Loss4.neighbours (sortedNumericList T) u).length<2)) &&
    (C9Loss4.unorderedPairs (maskList (T.childLabels9 z))).all
      (fun e=>!C9Loss4.near (C9NineThree.directGraph (sortedNumericList T)) (9+e.1) (9+e.2) 3)=true
  rw [Bool.and_eq_true]
  constructor
  · apply List.all_eq_true.mpr
    intro u hu
    have hb := of_decide_eq_true ((List.all_eq_true.mp
      ((List.all_eq_true.mp candidate_labels_guard) _ hc)) u hu)
    let i : Fin 9 := ⟨u,hb⟩
    have hi : i∈T.childLabels9 z := (maskList_mem _ i).mp hu
    exact decide_eq_true (F.directContext.spare_at_shared hzO (mem_filter.mp hi).2)
  · apply List.all_eq_true.mpr
    intro e he
    have hb := of_decide_eq_true ((List.all_eq_true.mp
      ((List.all_eq_true.mp candidate_pair_guard) _ hc)) e he)
    obtain ⟨h1,h2,hlt,hm1,hm2⟩ := hb
    let i : Fin 9 := ⟨e.1,h1⟩
    let j : Fin 9 := ⟨e.2,h2⟩
    have hi : i∈T.childLabels9 z := (maskList_mem _ i).mp hm1
    have hj : j∈T.childLabels9 z := (maskList_mem _ j).mp hm2
    have hn : i≠j := fun h=> (Nat.ne_of_lt hlt) (congrArg Fin.val h)
    have hf := F.directContext.sharedPair_near_false hn hzO (mem_filter.mp hi).2 (mem_filter.mp hj).2
    change (!C9Loss4.near (C9NineThree.directGraph (sortedNumericList T)) (9+i.val) (9+j.val) 3)=true
    rw [hf]
    rfl

omit F in
noncomputable def sortedShared (T : Cycle9Frame G) : List (List Nat) :=
  (C9NineThree.sharedAllowed (sortedNumericList T)).filter
    (fun s=>decide (toMask s∈T.multiMasks9))

omit F in
theorem shared_sublist : (sortedShared T).Sublist (C9NineThree.sharedAllowed (sortedNumericList T)) :=
  List.filter_sublist

omit F in
theorem sortedShared_candidate {s : List Nat} (hs : s∈sortedShared T) :
    s∈C9NineThree.sharedCandidates := by
  exact (List.mem_filter.mp (List.mem_filter.mp hs).1).1

omit F in
theorem sortedShared_nodup : (sortedShared T).Nodup := by
  unfold sortedShared C9NineThree.sharedAllowed
  exact (candidate_nodup.filter _).filter _

theorem shared_masks_image :
    ((sortedShared T).map toMask).toFinset=T.multiMasks9 := by
  ext M
  rw [List.mem_toFinset]
  constructor
  · intro h
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
    exact of_decide_eq_true (List.mem_filter.mp hs).2
  · intro h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    let s := maskList (T.childLabels9 z)
    have hs : s∈sortedShared T := by
      apply List.mem_filter.mpr
      exact ⟨F.actual_shared_allowed hz,decide_eq_true (by
        rw [maskList_toMask]
        exact mem_image.mpr ⟨z,hz,rfl⟩)⟩
    exact List.mem_map.mpr ⟨s,hs,maskList_toMask _⟩

omit F in
theorem shared_masks_nodup : ((sortedShared T).map toMask).Nodup := by
  apply List.Nodup.map_on _ sortedShared_nodup
  intro s hs t ht he
  have hs' := of_decide_eq_true ((List.all_eq_true.mp candidate_reverse) s (sortedShared_candidate hs))
  have ht' := of_decide_eq_true ((List.all_eq_true.mp candidate_reverse) t (sortedShared_candidate ht))
  rw [←hs',←ht',he]

theorem shared_loss_eq :
    C9NineThree.loss (sortedShared T) =
      ∑ z∈T.O9s,(T.qR1 z-1)*T.lR1 z := by
  classical
  let cost : Finset (Fin 9)→Nat := fun M=>(M.card-1)*M.card
  have he : ((sortedShared T).map (fun s=>(s.length-1)*s.length)).sum =
    (((sortedShared T).map toMask).map cost).sum := by
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro s hs
    have hs' := of_decide_eq_true ((List.all_eq_true.mp candidate_reverse) s (sortedShared_candidate hs))
    have hlen := maskList_length (toMask s)
    rw [hs'] at hlen
    simp only [Function.comp_apply,cost,hlen]
  unfold C9NineThree.loss
  rw [he,←List.sum_toFinset cost shared_masks_nodup,F.shared_masks_image]
  unfold multiMasks9
  rw [Finset.sum_image]
  · have hsub : ∀ z∈T.O9s, (T.qR1 z-1)*T.lR1 z = if z∈T.multiChildren9
          then cost (T.childLabels9 z) else 0 := by
      intro z hz
      have hc := T.childLabels9_card_eq_q9 F.cubic F.girth z
      change (T.childLabels9 z).card=T.qR1 z at hc
      by_cases hm : z∈T.multiChildren9
      · simp [hm,cost,hc,F.raw_eq_q hz]
      · have hq : T.qR1 z≤1 := by
          by_contra! h
          apply hm
          exact mem_filter.mpr ⟨hz,by rw [hc]; omega⟩
        have h0 : T.qR1 z-1=0 := by omega
        simp [hm,h0]
    rw [sum_congr rfl hsub]
    rw [←sum_filter]
    have hf : T.O9s.filter (fun z=>z∈T.multiChildren9)=T.multiChildren9 := by
      ext z
      simp [multiChildren9,Outside9,O9s]
    rw [hf]
  · intro z hz w hw h
    exact T.multi_label_injective9 F.cubic F.girth hz hw h

theorem shared_loss_le : C9NineThree.loss (sortedShared T)≤8 := by
  rw [F.shared_loss_eq]
  have h := F.slack
  omega

end NineSpokeThreeContext
end Cycle9Frame
end Erdos934Subcubic
#print axioms C9NineThreeNativeKey.label9_val
#print axioms C9NineThreeNativeKey.maskList_mem
#print axioms C9NineThreeNativeKey.maskList_toMask
#print axioms C9NineThreeNativeKey.maskList_length
#print axioms C9NineThreeNativeKey.maskList_candidate
#print axioms C9NineThreeNativeKey.candidate_nodup
#print axioms C9NineThreeNativeKey.candidate_reverse
#print axioms C9NineThreeNativeKey.candidate_pair_guard
#print axioms C9NineThreeNativeKey.candidate_labels_guard
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeDirectContext.coreLab_spoke
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeDirectContext.coreLab_mem_CX9
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeDirectContext.sorted_neighbours_card
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeDirectContext.spare_at_shared
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeDirectContext.directGraph_row
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeDirectContext.sharedPair_near_false
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeDirectContext.childLabels_raw9
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.actual_shared_allowed
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.shared_sublist
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.sortedShared_candidate
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.sortedShared_nodup
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.shared_masks_image
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.shared_masks_nodup
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.shared_loss_eq
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.shared_loss_le
