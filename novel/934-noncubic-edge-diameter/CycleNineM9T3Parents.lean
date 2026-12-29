/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Actual ordered positive parent rows for three direct spoke edges.
Native histogram, pair/triple masks and repeated singleton counts. -/
import CycleNineM9T3Shared
import C9NativeOrderedCensus
namespace C9NineThreeNativeKey
open Finset
theorem count_nodup_if_mem {A : Type*} [DecidableEq A] (xs : List A) (a : A)
    (hn : xs.Nodup) : xs.count a = if a∈xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := List.nodup_cons.mp hn
    by_cases he : x=a
    · subst x
      simp [h.1,ih h.2]
    · simp [he,Ne.symm he,ih h.2]
end C9NineThreeNativeKey
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 12000000
set_option linter.unusedSectionVars false
namespace Cycle9Frame
namespace NineSpokeThreeContext
open NineSpokeFourContext C9NineThreeNativeKey
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {T : Cycle9Frame G} (F : NineSpokeThreeContext T)
include F

theorem shared_mask_indicator9 (M : Finset (Fin 9)) :
    ((sortedShared T).map toMask).count M=if M∈T.multiMasks9 then 1 else 0 := by
  rw [C9NineThreeNativeKey.count_nodup_if_mem _ _ shared_masks_nodup]
  have he : M∈(sortedShared T).map toMask ↔ M∈T.multiMasks9 := by
    rw [←F.shared_masks_image,List.mem_toFinset]
  by_cases hm : M∈T.multiMasks9
  · simp [hm,he.mpr hm]
  · have hn : M∉(sortedShared T).map toMask := fun h=>hm (he.mp h)
    simp [hm,hn]

omit F in
theorem sortedShared_label_mem (r : Fin 9) {s : List Nat} (hs : s∈sortedShared T) :
    r.val∈s ↔ r∈toMask s := by
  have hr := of_decide_eq_true ((List.all_eq_true.mp candidate_reverse) s (sortedShared_candidate hs))
  have h := maskList_mem (toMask s) r
  rw [hr] at h
  exact h

theorem shared_degree_eq9 (r : Fin 9) :
    C9NineThree.sharedDegree (sortedShared T) r.val=(T.multiMasks9.filter fun M=>r∈M).card := by
  let L := (sortedShared T).filter (fun s=>s.contains r.val)
  have hset : (L.map toMask).toFinset=T.multiMasks9.filter (fun M=>r∈M) := by
    ext M
    rw [List.mem_toFinset,mem_filter]
    constructor
    · intro h
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
      obtain ⟨hs',hr⟩ := List.mem_filter.mp hs
      refine ⟨?_,(sortedShared_label_mem r hs').mp (List.contains_iff_mem.mp hr)⟩
      rw [←F.shared_masks_image,List.mem_toFinset]
      exact List.mem_map.mpr ⟨s,hs',rfl⟩
    · rintro ⟨hM,hr⟩
      rw [←F.shared_masks_image,List.mem_toFinset] at hM
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hM
      refine List.mem_map.mpr ⟨s,List.mem_filter.mpr ⟨hs,?_⟩,rfl⟩
      exact List.contains_iff_mem.mpr ((sortedShared_label_mem r hs).mpr hr)
  have hn : (L.map toMask).Nodup := by
    apply List.Nodup.map_on _ (sortedShared_nodup.filter _)
    intro s hs t ht h
    have hs' := of_decide_eq_true ((List.all_eq_true.mp candidate_reverse) s
      (sortedShared_candidate (List.mem_filter.mp hs).1))
    have ht' := of_decide_eq_true ((List.all_eq_true.mp candidate_reverse) t
      (sortedShared_candidate (List.mem_filter.mp ht).1))
    rw [←hs',←ht',h]
  have h := congrArg Finset.card hset
  rw [List.toFinset_card_of_nodup hn,List.length_map] at h
  exact h

theorem singleton_slot9 (r : Fin 9) :
    (T.singletonChildren9 r).card=C9NineThree.singleSlot (sortedNumericList T) (sortedShared T) r.val := by
  have hr : r∈spokeReps9 T.DoubleSet := by simp [F.directContext.reps_all]
  have hslot := T.singleton_label_slot9 F.cubic F.girth hr
  have hp := T.spoke_degree_partition9 F.cubic F.girth (T.X9s_mem r)
  have hfiber := T.rawFiber9_card F.cubic F.girth (T.X9s_mem r)
  have hraw : T.rawFiber9 (T.X r)={r} := by
    ext i
    simp only [rawFiber9,mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨fun h=>F.directContext.X_injective h,fun h=>congrArg T.X h⟩
  rw [hraw,card_singleton] at hfiber
  unfold C9NineThree.singleSlot
  rw [F.directContext.sorted_neighbours_card,F.directContext.directNbr_card,F.shared_degree_eq9]
  change (T.singletonChildren9 r).card+_ = degIn G T.O9s (T.X r) at hslot
  omega

theorem combined_parent_degree (r : Fin 9) :
    (C9Loss4.neighbours (sortedNumericList T) r.val).length+
    C9NineThree.sharedDegree (sortedShared T) r.val≤2 := by
  have hr : r∈spokeReps9 T.DoubleSet := by simp [F.directContext.reps_all]
  have hslot := T.singleton_label_slot9 F.cubic F.girth hr
  have hp := T.spoke_degree_partition9 F.cubic F.girth (T.X9s_mem r)
  have hcy := T.spoke_cycle_positive9 (T.X9s_mem r)
  rw [F.directContext.sorted_neighbours_card,F.directContext.directNbr_card,F.shared_degree_eq9]
  change (T.singletonChildren9 r).card+_ = degIn G T.O9s (T.X r) at hslot
  omega

theorem native_multi_count9 {M : Finset (Fin 9)} (hM : M∈T.multiMasks9) :
    (T.L9s.filter fun z=>T.childLabels9 z=M).card=1 := by
  obtain ⟨z,hz,he⟩ := mem_image.mp hM
  have hzO : z∈T.O9s := (mem_filter.mp hz).1
  have hMcard : 2≤M.card := by rw [←he]; exact (mem_filter.mp hz).2
  have hq := T.childLabels9_card_eq_q9 F.cubic F.girth z
  change (T.childLabels9 z).card=T.qR1 z at hq
  rw [he] at hq
  have hzL : z∈T.L9s := mem_filter.mpr ⟨hzO,by change 0<T.qR1 z; omega⟩
  have hset : (T.L9s.filter fun y=>T.childLabels9 y=M)={z} := by
    ext y
    constructor
    · intro hy
      obtain ⟨hyL,hyM⟩ := mem_filter.mp hy
      have hyO := T.L_outer_R1 hyL
      have hyC : y∈T.multiChildren9 := mem_filter.mpr ⟨hyO,by rw [hyM]; exact hMcard⟩
      exact mem_singleton.mpr
        (T.multi_label_injective9 F.cubic F.girth hyC hz (hyM.trans he.symm))
    · intro hy
      rw [mem_singleton] at hy
      subst y
      exact mem_filter.mpr ⟨hzL,he⟩
  rw [hset,card_singleton]

theorem native_single_count9 (r : Fin 9) :
    (T.L9s.filter fun z=>T.childLabels9 z={r})=T.singletonChildren9 r := by
  ext z
  constructor
  · intro hz
    obtain ⟨hzL,hzM⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨T.L_outer_R1 hzL,hzM⟩
  · intro hz
    obtain ⟨hzO,hzM⟩ := mem_filter.mp hz
    have hq := T.childLabels9_card_eq_q9 F.cubic F.girth z
    rw [hzM,card_singleton] at hq
    change 1=T.qR1 z at hq
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hzO,by change 0<T.qR1 z; omega⟩,hzM⟩

theorem native_mask_count9 (M : Finset (Fin 9)) :
    (T.L9s.filter fun z=>T.childLabels9 z=M).card =
      (if M∈T.multiMasks9 then 1 else 0)+
      ∑ r : Fin 9, if M={r} then C9NineThree.singleSlot (sortedNumericList T) (sortedShared T) r.val else 0 := by
  classical
  by_cases hM : M∈T.multiMasks9
  · have hMcard : 2≤M.card := by
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hM
      exact (mem_filter.mp hz).2
    have hsum : (∑ r : Fin 9,if M={r} then C9NineThree.singleSlot (sortedNumericList T) (sortedShared T) r.val else 0)=0 := by
      apply sum_eq_zero
      intro r hr
      have hn : M≠{r} := by intro hh; rw [hh,card_singleton] at hMcard; omega
      simp [hn]
    rw [F.native_multi_count9 hM,ite_eq_left hM,hsum,add_zero]
  · by_cases hsingle : ∃ r : Fin 9,M={r}
    · obtain ⟨r,rfl⟩ := hsingle
      rw [F.native_single_count9 r,F.singleton_slot9 r,ite_eq_right hM,zero_add]
      rw [sum_eq_single r]
      · simp
      · intro s hs hne
        have hneq : ({r}:Finset (Fin 9))≠{s} := by intro h; exact hne (singleton_inj.mp h).symm
        simp [hneq]
      · simp
    · have hset : (T.L9s.filter fun z=>T.childLabels9 z=M)=∅ := by
        ext z
        constructor
        · intro hz
          obtain ⟨hzL,hzM⟩ := mem_filter.mp hz
          have hzO := T.L_outer_R1 hzL
          have hq := T.childLabels9_card_eq_q9 F.cubic F.girth z
          change (T.childLabels9 z).card=T.qR1 z at hq
          have hpos := T.L_qpos_R1 hzL
          have hcap := F.qcap hzO
          have hcase : M.card=1 ∨ 2≤M.card := by rw [hzM] at hq; omega
          rcases hcase with h1|h2
          · obtain ⟨r,hr⟩ := card_eq_one.mp h1
            exact (hsingle ⟨r,hr⟩).elim
          · have hzC : z∈T.multiChildren9 := mem_filter.mpr ⟨hzO,by rw [hzM]; exact h2⟩
            exact (hM (mem_image.mpr ⟨z,hzC,hzM⟩)).elim
        · intro hz
          simp at hz
      have hsum : (∑ r : Fin 9,if M={r} then C9NineThree.singleSlot (sortedNumericList T) (sortedShared T) r.val else 0)=0 := by
        apply sum_eq_zero
        intro r hr
        have hn : M≠{r} := fun h=>hsingle ⟨r,h⟩
        simp [hn]
      rw [hset,card_empty,ite_eq_right hM,hsum,add_zero]

theorem numeric_parent_count9 (M : Finset (Fin 9)) :
    ((C9NineThree.parents ⟨sortedNumericList T,sortedShared T⟩).map toMask).count M =
      (if M∈T.multiMasks9 then 1 else 0)+
      ∑ r : Fin 9, if M={r} then C9NineThree.singleSlot (sortedNumericList T) (sortedShared T) r.val else 0 := by
  have hlabels : (C9NineThree.parents ⟨sortedNumericList T,sortedShared T⟩).map toMask =
      (sortedShared T).map toMask ++
      (List.range 9).flatMap (fun u=>List.replicate
        (C9NineThree.singleSlot (sortedNumericList T) (sortedShared T) u)
        ({label9 u}:Finset (Fin 9))) := by
    simp [C9NineThree.parents,toMask,List.map_append,List.map_flatMap,
      List.map_replicate,List.map_map]
  rw [hlabels,List.count_append,F.shared_mask_indicator9]
  congr 1

  let f : Fin 9→Nat := fun r=>if M={r} then C9NineThree.singleSlot (sortedNumericList T) (sortedShared T) r.val else 0
  have hcount : ∀ us : List Nat,(∀ u∈us,u<9) →
      (us.flatMap (fun u=>List.replicate
        (C9NineThree.singleSlot (sortedNumericList T) (sortedShared T) u)
        ({label9 u}:Finset (Fin 9)))).count M =
        ((us.map C9NineThreeNativeKey.label9).map f).sum := by
    intro us
    induction us with
    | nil => simp
    | cons u us ih =>
      intro hu
      have hu' := hu u (by simp)
      have ht : ∀ v∈us,v<9 := fun v hv=>hu v (List.mem_cons_of_mem _ hv)
      simp only [List.flatMap_cons,List.count_append,List.map_cons,List.sum_cons,ih ht]
      congr 1
      rw [List.count_replicate]
      have hv : (C9NineThreeNativeKey.label9 u).val=u := Nat.mod_eq_of_lt hu'
      by_cases he : M={C9NineThreeNativeKey.label9 u}
      · simp [f,he,hv]
      · simp [f,he,Ne.symm he]
  rw [hcount _ (fun u hu=>List.mem_range.mp hu)]
  have hn : ((List.range 9).map C9NineThreeNativeKey.label9).Nodup := by decide +kernel
  have he : ((List.range 9).map C9NineThreeNativeKey.label9).toFinset=(univ : Finset (Fin 9)) := by decide +kernel
  rw [← List.sum_toFinset f hn,he]



theorem actual_numeric_parent_order9 :
    ∃ xs : List V,
      xs.length+T.parentExcess9=12 ∧ xs.Nodup ∧ xs.toFinset=T.L9s ∧
      xs.map T.childLabels9=(C9NineThree.parents ⟨sortedNumericList T,sortedShared T⟩).map toMask := by
  let ls := (C9NineThree.parents ⟨sortedNumericList T,sortedShared T⟩).map toMask
  have h : ∀ M : Finset (Fin 9),ls.count M=(T.L9s.filter fun y=>T.childLabels9 y=M).card := by
    intro M
    rw [F.native_mask_count9 M]
    exact F.numeric_parent_count9 M
  obtain ⟨xs,hn,he,hm⟩ := C9NativeOrderedCensus.ordered_labels_of_census T.L9s T.childLabels9 ls h
  have hlen : xs.length=T.L9s.card := by rw [←List.toFinset_card_of_nodup hn,he]
  exact ⟨xs,by rw [hlen]; exact F.cards.2.1,hn,he,hm⟩

end NineSpokeThreeContext
end Cycle9Frame
end Erdos934Subcubic
#print axioms C9NineThreeNativeKey.count_nodup_if_mem
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.shared_mask_indicator9
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.sortedShared_label_mem
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.shared_degree_eq9
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.singleton_slot9
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.native_multi_count9
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.native_single_count9
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.native_mask_count9
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.numeric_parent_count9
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.actual_numeric_parent_order9
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.combined_parent_degree
