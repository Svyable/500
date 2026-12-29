/-
Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Actual m9/t4 parent list. Uses native histogram and the extracted m7
ordering theorem, not a new enumeration or parent choice hypothesis.
-/
import CycleNineM9T4Shared
import C9NativeOrderedCensus
namespace C9NineFourKey
open Finset C9Loss4

def label9 (u : Nat) : Fin 9 := ⟨u%9,Nat.mod_lt _ (by decide)⟩
def pairMask (e : Edge) : Finset (Fin 9) := {label9 e.1,label9 e.2}
def toMask (ls : List Nat) : Finset (Fin 9) := (ls.map label9).toFinset
def singleSlot (es ss : List Edge) (u : Nat) : Nat :=
  2-(neighbours es u).length-(neighbours ss u).length
def parents (es ss : List Edge) : List (List Nat) :=
  (ss.map fun e=>[e.1,e.2]) ++
  (List.range 9).flatMap (fun u=>List.replicate (singleSlot es ss u) [u])

theorem label9_val : ∀ i : Fin 9,label9 i.val=i := by decide +kernel
theorem range9_eq : List.range 9=[0,1,2,3,4,5,6,7,8] := by decide +kernel
theorem count_nodup_if_mem {A : Type*} [DecidableEq A] (xs : List A) (a : A)
    (hn : xs.Nodup) : xs.count a = if a∈xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := List.nodup_cons.mp hn
    by_cases he : x=a
    · subst x
      simp [List.count_cons,h.1,ih h.2]
    · simp [List.count_cons,he,Ne.symm he,ih h.2]
theorem mask_single_cancel : ∀ r a b : Fin 9,
    ({r,a}:Finset (Fin 9))={r,b}→a=b := by decide +kernel
theorem mask_pair_inj : ∀ p q : Fin 9×Fin 9,
    p.1<p.2→q.1<q.2→({p.1,p.2}:Finset (Fin 9))={q.1,q.2}→p=q := by decide +kernel
end C9NineFourKey

namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace Cycle9Frame
namespace NineSpokeFourContext
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {T : Cycle9Frame G} (F : NineSpokeFourContext T)
include F

theorem childLabels_raw9 (z : V) : T.childLabels9 z=T.directLabels9 z := by
  ext r
  simp [childLabels9,F.reps_all,T.mem_directLabels9]

theorem multi_children_eq9 : T.multiChildren9=T.twoParent8 := by
  ext z
  simp only [multiChildren9,twoParent8,Outside9,O9s,mem_filter,T.childLabels9_card_eq_q9 F.cubic F.girth]
  constructor
  · rintro ⟨hz,hq⟩
    have hcap := F.qcap hz
    change 2≤T.qR1 z at hq
    exact ⟨hz,by omega⟩
  · rintro ⟨hz,hq⟩
    exact ⟨hz,by change 2≤T.qR1 z; omega⟩

omit F in
theorem pairMask_val9 : ∀ p : Fin 9×Fin 9,
    C9NineFourKey.pairMask (pairNat p)={p.1,p.2} := by decide +kernel

theorem shared_pair_mask (z : ↥T.twoParent8) :
    C9NineFourKey.pairMask (pairNat (F.sharedPair z))=T.childLabels9 z.val := by
  rw [pairMask_val9,F.childLabels_raw9,(F.sharedPair_spec z).2]

theorem shared_pair_mem (z : ↥T.twoParent8) :
    pairNat (F.sharedPair z)∈F.sortedShared := by
  apply F.shared_sorted_perm.mem_iff.mpr
  exact List.mem_map.mpr ⟨z,by simp,rfl⟩

theorem shared_masks_image9 :
    (F.sortedShared.map C9NineFourKey.pairMask).toFinset=T.multiMasks9 := by
  ext M
  rw [List.mem_toFinset]
  constructor
  · intro h
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (F.shared_sorted_perm.mem_iff.mp he)
    change C9NineFourKey.pairMask (pairNat (F.sharedPair z)) ∈ T.multiMasks9
    rw [F.shared_pair_mask]
    exact mem_image.mpr ⟨z.val,by rw [F.multi_children_eq9]; exact z.property,rfl⟩
  · intro h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    rw [F.multi_children_eq9] at hz
    exact List.mem_map.mpr ⟨pairNat (F.sharedPair ⟨z,hz⟩),F.shared_pair_mem _,F.shared_pair_mask _⟩

theorem shared_masks_nodup9 : (F.sortedShared.map C9NineFourKey.pairMask).Nodup := by
  apply List.Nodup.map_on _ (F.shared_sorted_perm.nodup_iff.mpr F.rawShared_nodup)
  intro e he f hf h
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (F.shared_sorted_perm.mem_iff.mp he)
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (F.shared_sorted_perm.mem_iff.mp hf)
  change C9NineFourKey.pairMask (pairNat (F.sharedPair z))=
    C9NineFourKey.pairMask (pairNat (F.sharedPair w)) at h
  rw [pairMask_val9,pairMask_val9] at h
  exact congrArg pairNat (C9NineFourKey.mask_pair_inj _ _ (F.sharedPair_spec z).1 (F.sharedPair_spec w).1 h)

theorem shared_mask_indicator9 (M : Finset (Fin 9)) :
    (F.sortedShared.map C9NineFourKey.pairMask).count M=if M∈T.multiMasks9 then 1 else 0 := by
  rw [C9NineFourKey.count_nodup_if_mem _ _ F.shared_masks_nodup9]
  have he : M∈F.sortedShared.map C9NineFourKey.pairMask ↔ M∈T.multiMasks9 := by
    rw [← F.shared_masks_image9,List.mem_toFinset]
  by_cases hm : M∈T.multiMasks9
  · simp [hm,he.mpr hm]
  · have hn : M∉F.sortedShared.map C9NineFourKey.pairMask := fun h=>hm (he.mp h)
    simp [hm,hn]

theorem shared_neighbour_bound9 (u v : Nat)
    (hv : v∈C9Loss4.neighbours F.sortedShared u) : v<9 := by
  rcases (C9NineFourKey.mem_neighbours _ _ _).mp hv with h|h
  · obtain ⟨z,hz,he⟩ := List.mem_map.mp (F.shared_sorted_perm.mem_iff.mp h)
    have he' : (F.sharedPair z).2.val=v := congrArg Prod.snd he
    rw [←he']
    exact (F.sharedPair z).2.isLt
  · obtain ⟨z,hz,he⟩ := List.mem_map.mp (F.shared_sorted_perm.mem_iff.mp h)
    have he' : (F.sharedPair z).1.val=v := congrArg Prod.fst he
    rw [←he']
    exact (F.sharedPair z).1.isLt

theorem shared_degree_eq9 (r : Fin 9) :
    (C9Loss4.neighbours F.sortedShared r.val).length=(T.multiMasks9.filter fun M=>r∈M).card := by
  let L := C9Loss4.neighbours F.sortedShared r.val
  let encode : Nat→Finset (Fin 9) := fun v=>{r,C9NineFourKey.label9 v}
  have hset : L.toFinset.image encode = T.multiMasks9.filter (fun M=>r∈M) := by
    ext M
    constructor
    · intro hm
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
      have hv' := List.mem_toFinset.mp hv
      rcases (C9NineFourKey.mem_neighbours _ _ _).mp hv' with he|he
      · obtain ⟨z,hz,hp⟩ := List.mem_map.mp (F.shared_sorted_perm.mem_iff.mp he)
        have h1 : (F.sharedPair z).1=r := Fin.ext (congrArg Prod.fst hp)
        have h2 : (F.sharedPair z).2.val=v := congrArg Prod.snd hp
        have hM : T.childLabels9 z.val∈T.multiMasks9 :=
          mem_image.mpr ⟨z.val,by rw [F.multi_children_eq9]; exact z.property,rfl⟩
        rw [← F.shared_pair_mask,pairMask_val9,h1] at hM
        have hvL : C9NineFourKey.label9 v=(F.sharedPair z).2 := by rw [← h2,C9NineFourKey.label9_val]
        exact mem_filter.mpr ⟨by simpa [encode,hvL] using hM,by simp [encode]⟩
      · obtain ⟨z,hz,hp⟩ := List.mem_map.mp (F.shared_sorted_perm.mem_iff.mp he)
        have h2 : (F.sharedPair z).2=r := Fin.ext (congrArg Prod.snd hp)
        have h1 : (F.sharedPair z).1.val=v := congrArg Prod.fst hp
        have hM : T.childLabels9 z.val∈T.multiMasks9 :=
          mem_image.mpr ⟨z.val,by rw [F.multi_children_eq9]; exact z.property,rfl⟩
        rw [← F.shared_pair_mask,pairMask_val9,h2] at hM
        have hvL : C9NineFourKey.label9 v=(F.sharedPair z).1 := by rw [←h1,C9NineFourKey.label9_val]
        exact mem_filter.mpr ⟨by simpa [encode,hvL,Finset.pair_comm] using hM,by simp [encode]⟩
    · intro hm
      obtain ⟨hM,hr⟩ := mem_filter.mp hm
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hM
      rw [F.multi_children_eq9] at hz
      let w : ↥T.twoParent8 := ⟨z,hz⟩
      have he := F.shared_pair_mem w
      have hh := F.shared_pair_mask w
      rw [pairMask_val9] at hh
      rw [←hh,mem_insert,mem_singleton] at hr
      rcases hr with hr|hr
      · have hn : (F.sharedPair w).2.val∈L := (C9NineFourKey.mem_neighbours _ _ _).mpr
          (Or.inl (by simpa [pairNat,hr] using he))
        refine mem_image.mpr ⟨(F.sharedPair w).2.val,List.mem_toFinset.mpr hn,?_⟩
        change ({r,C9NineFourKey.label9 (F.sharedPair w).2.val}:Finset (Fin 9))=T.childLabels9 z
        rw [C9NineFourKey.label9_val,hr,hh]
      · have hn : (F.sharedPair w).1.val∈L := (C9NineFourKey.mem_neighbours _ _ _).mpr
          (Or.inr (by simpa [pairNat,hr] using he))
        refine mem_image.mpr ⟨(F.sharedPair w).1.val,List.mem_toFinset.mpr hn,?_⟩
        change ({r,C9NineFourKey.label9 (F.sharedPair w).1.val}:Finset (Fin 9))=T.childLabels9 z
        rw [C9NineFourKey.label9_val,hr,Finset.pair_comm,hh]
  have himage : (L.toFinset.image encode).card=L.toFinset.card := by
    apply card_image_iff.mpr
    intro a ha b hb he
    have ha' := F.shared_neighbour_bound9 r.val a (List.mem_toFinset.mp ha)
    have hb' := F.shared_neighbour_bound9 r.val b (List.mem_toFinset.mp hb)
    have hEq := C9NineFourKey.mask_single_cancel r _ _ he
    have hv := congrArg Fin.val hEq
    simpa [C9NineFourKey.label9,Nat.mod_eq_of_lt ha',Nat.mod_eq_of_lt hb'] using hv
  rw [hset,List.toFinset_card_of_nodup (F.shared_sorted_neighbours_nodup _)] at himage
  exact himage.symm

theorem singleton_slot9 (r : Fin 9) :
    (T.singletonChildren9 r).card=C9NineFourKey.singleSlot (sortedNumericList T) F.sortedShared r.val := by
  have hr : r∈spokeReps9 T.DoubleSet := by simp [F.reps_all]
  have hslot := T.singleton_label_slot9 F.cubic F.girth hr
  have hp := T.spoke_degree_partition9 F.cubic F.girth (T.X9s_mem r)
  have hfiber := T.rawFiber9_card F.cubic F.girth (T.X9s_mem r)
  have hraw : T.rawFiber9 (T.X r)={r} := by
    ext i
    simp only [rawFiber9,mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨fun h=>F.X_injective h,fun h=>congrArg T.X h⟩
  rw [hraw,card_singleton] at hfiber
  unfold C9NineFourKey.singleSlot
  rw [F.sorted_neighbours_card,F.directNbr_card,F.shared_degree_eq9]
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
      ∑ r : Fin 9, if M={r} then C9NineFourKey.singleSlot (sortedNumericList T) F.sortedShared r.val else 0 := by
  classical
  by_cases hM : M∈T.multiMasks9
  · have hMcard : 2≤M.card := by
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hM
      exact (mem_filter.mp hz).2
    have hsum : (∑ r : Fin 9,if M={r} then C9NineFourKey.singleSlot (sortedNumericList T) F.sortedShared r.val else 0)=0 := by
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
          have hcase : M.card=1 ∨ M.card=2 := by rw [hzM] at hq; omega
          rcases hcase with h1|h2
          · obtain ⟨r,hr⟩ := card_eq_one.mp h1
            exact (hsingle ⟨r,hr⟩).elim
          · have hzC : z∈T.multiChildren9 := mem_filter.mpr ⟨hzO,by rw [hzM,h2]⟩
            exact (hM (mem_image.mpr ⟨z,hzC,hzM⟩)).elim
        · intro hz
          simp at hz
      have hsum : (∑ r : Fin 9,if M={r} then C9NineFourKey.singleSlot (sortedNumericList T) F.sortedShared r.val else 0)=0 := by
        apply sum_eq_zero
        intro r hr
        have hn : M≠{r} := fun h=>hsingle ⟨r,h⟩
        simp [hn]
      rw [hset,card_empty,ite_eq_right hM,hsum,add_zero]

theorem numeric_parent_count9 (M : Finset (Fin 9)) :
    ((C9NineFourKey.parents (sortedNumericList T) F.sortedShared).map C9NineFourKey.toMask).count M =
      (if M∈T.multiMasks9 then 1 else 0)+
      ∑ r : Fin 9, if M={r} then C9NineFourKey.singleSlot (sortedNumericList T) F.sortedShared r.val else 0 := by
  have hlabels : (C9NineFourKey.parents (sortedNumericList T) F.sortedShared).map C9NineFourKey.toMask =
      F.sortedShared.map C9NineFourKey.pairMask ++
      (List.range 9).flatMap (fun u=>List.replicate
        (C9NineFourKey.singleSlot (sortedNumericList T) F.sortedShared u)
        ({C9NineFourKey.label9 u}:Finset (Fin 9))) := by
    simp [C9NineFourKey.parents,C9NineFourKey.toMask,C9NineFourKey.pairMask,List.map_flatMap,
      List.map_replicate,List.map_map]
  rw [hlabels,List.count_append,F.shared_mask_indicator9]
  congr 1

  let f : Fin 9→Nat := fun r=>if M={r} then C9NineFourKey.singleSlot (sortedNumericList T) F.sortedShared r.val else 0
  have hcount : ∀ us : List Nat,(∀ u∈us,u<9) →
      (us.flatMap (fun u=>List.replicate
        (C9NineFourKey.singleSlot (sortedNumericList T) F.sortedShared u)
        ({C9NineFourKey.label9 u}:Finset (Fin 9)))).count M =
        ((us.map C9NineFourKey.label9).map f).sum := by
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
      have hv : (C9NineFourKey.label9 u).val=u := Nat.mod_eq_of_lt hu'
      by_cases he : M={C9NineFourKey.label9 u}
      · simp [f,he,hv]
      · simp [f,he,Ne.symm he,hv]
  rw [hcount _ (fun u hu=>List.mem_range.mp hu)]
  have hn : ((List.range 9).map C9NineFourKey.label9).Nodup := by decide +kernel
  have he : ((List.range 9).map C9NineFourKey.label9).toFinset=(univ : Finset (Fin 9)) := by decide +kernel
  rw [← List.sum_toFinset f hn,he]

theorem actual_numeric_parent_order9 :
    ∃ xs : List V,
      xs.length+T.twoParent8.card=10 ∧ xs.Nodup ∧ xs.toFinset=T.L9s ∧
      xs.map T.childLabels9=(C9NineFourKey.parents (sortedNumericList T) F.sortedShared).map C9NineFourKey.toMask := by
  let ls := (C9NineFourKey.parents (sortedNumericList T) F.sortedShared).map C9NineFourKey.toMask
  have h : ∀ M : Finset (Fin 9),ls.count M=(T.L9s.filter fun y=>T.childLabels9 y=M).card := by
    intro M
    rw [F.native_mask_count9 M]
    exact F.numeric_parent_count9 M
  obtain ⟨xs,hn,he,hm⟩ := C9NativeOrderedCensus.ordered_labels_of_census T.L9s T.childLabels9 ls h
  have hlen : xs.length=T.L9s.card := by rw [←List.toFinset_card_of_nodup hn,he]
  exact ⟨xs,by rw [hlen]; exact F.cards.2.1,hn,he,hm⟩

end NineSpokeFourContext
end Cycle9Frame
end Erdos934Subcubic

#print axioms C9NineFourKey.label9_val
#print axioms C9NineFourKey.range9_eq
#print axioms C9NineFourKey.count_nodup_if_mem
#print axioms C9NineFourKey.mask_single_cancel
#print axioms C9NineFourKey.mask_pair_inj
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.childLabels_raw9
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.multi_children_eq9
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.pairMask_val9
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.shared_pair_mask
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.shared_pair_mem
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.shared_masks_image9
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.shared_masks_nodup9
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.shared_mask_indicator9
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.shared_neighbour_bound9
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.shared_degree_eq9
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.singleton_slot9
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.native_multi_count9
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.native_single_count9
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.native_mask_count9
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.numeric_parent_count9
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.actual_numeric_parent_order9
