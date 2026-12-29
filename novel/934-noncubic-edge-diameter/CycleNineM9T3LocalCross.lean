/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Actual blank cross-rows and local degree support for the budget-free m9 checker.
-/
import CycleNineM9T3PPBasic
import C9NineThreeModel
import C9Loss4ArcSemantics
namespace Erdos934Subcubic
open SimpleGraph Finset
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

noncomputable def localFrame (_K : NativeCoreContext F) : C9NineThree.Frame :=
  ⟨sortedNumericList T,sortedShared T⟩

noncomputable abbrev ppGraph := C9Loss4.addEdges K.g K.ppPlaced

noncomputable def localPPData (K : NativeCoreContext F) : C9Loss4.PPData :=
  ⟨(List.range F.nativeParents.length).map (fun u=>3-K.d.q.getD u 0-(C9Loss4.neighbours K.ppList u).length),
    K.ppList,K.ppGraph,(List.range F.nativeParents.length).map (fun u=>C9Loss4.reach K.ppGraph (C9Loss4.bit (18+u)) 3)⟩

noncomputable def blankRow (K : NativeCoreContext F) (b : V) : List Nat :=
  (List.range F.nativeParents.length).filter (fun u=>decide (G.Adj b (K.lab (18+u))))

theorem blankRow_mem (b : V) (u : Nat) :
    u∈K.blankRow b ↔ u<K.xs.length ∧ G.Adj b (K.lab (18+u)) := by
  simp [blankRow,←K.len_parents]

theorem blankRow_nodup (b : V) : (K.blankRow b).Nodup :=
  List.nodup_range.filter _

theorem blankRow_pairwise (b : V) : (K.blankRow b).Pairwise (·<·) :=
  List.pairwise_lt_range.sublist List.filter_sublist

theorem blankRow_image (b : V) :
    (K.blankRow b).toFinset.image (fun u=>K.lab (18+u))=G.neighborFinset b∩T.L9s := by
  ext v
  rw [Finset.mem_image,mem_inter,G.mem_neighborFinset]
  constructor
  · rintro ⟨w,hw,rfl⟩
    have h := (K.blankRow_mem b w).mp (List.mem_toFinset.mp hw)
    exact ⟨h.2,K.positive_vertex_mem h.1⟩
  · rintro ⟨ha,hL⟩
    obtain ⟨w,hw,rfl⟩ := K.positive_index hL
    exact ⟨w,List.mem_toFinset.mpr ((K.blankRow_mem b w).mpr ⟨hw,ha⟩),rfl⟩

theorem blankRow_card (b : V) : (K.blankRow b).length=T.dL1 b := by
  have h := congrArg Finset.card (K.blankRow_image b)
  rw [Finset.card_image_of_injOn (by
    intro a ha c hc he
    have ha' := ((K.blankRow_mem b a).mp (List.mem_toFinset.mp ha)).1
    have hc' := ((K.blankRow_mem b c).mp (List.mem_toFinset.mp hc)).1
    have hh := K.lab_inj (K.positive_lt_n ha') (K.positive_lt_n hc') he
    omega),List.toFinset_card_of_nodup (K.blankRow_nodup b)] at h
  exact h

theorem blankRow_size {b : V} (hb : b∈T.Z9s) : (K.blankRow b).length≤3 := by
  rw [K.blankRow_card]
  have h := F.qd3 (T.Z_outer_R1 hb)
  have hz := T.degLZ_R1 b
  omega

theorem local_rem_at {u : Nat} (hu : u<K.xs.length) :
    K.localPPData.rem.getD u 0=T.dZ1 (K.lab (18+u)) := by
  have hl := K.len_parents
  have h : u<((List.range F.nativeParents.length).map
      (fun j=>3-K.d.q.getD j 0-(C9Loss4.neighbours K.ppList j).length)).length := by simp; omega
  change ((List.range F.nativeParents.length).map
      (fun j=>3-K.d.q.getD j 0-(C9Loss4.neighbours K.ppList j).length)).getD u 0=_
  rw [C9NineFourKey.getD_at _ _ _ h]
  simpa using K.actual_rem_eq hu

theorem blankRow_rem_pos {b : V} (hb : b∈T.Z9s) {u : Nat} (hu : u∈K.blankRow b) :
    0<K.localPPData.rem.getD u 0 := by
  have h := (K.blankRow_mem b u).mp hu
  rw [K.local_rem_at h.1]
  exact Finset.card_pos.mpr ⟨b,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h.2.symm,hb⟩⟩

theorem active_not_blank {a : Nat} (ha : a<K.n) {b : V} (hb : b∈T.Z9s) : K.lab a≠b := by
  intro he
  have hO := T.Z_outer_R1 hb
  by_cases h : a<18
  · exact (mem_sdiff.mp hO).2 (he ▸ K.lab_core_mem h)
  · let u := a-18
    have hval : a=18+u := by omega
    have hu : u<K.xs.length := by change a<18+K.xs.length at ha; omega
    rw [hval] at he
    exact (mem_sdiff.mp hb).2 (he ▸ K.positive_vertex_mem hu)

theorem cross_pair_near_false {b : V} (hb : b∈T.Z9s) {u v : Nat}
    (hu : u∈K.blankRow b) (hv : v∈K.blankRow b) (hne : u≠v) :
    C9Loss4.near K.ppGraph (18+u) (18+v) 3=false := by
  have h1 := (K.blankRow_mem b u).mp hu
  have h2 := (K.blankRow_mem b v).mp hv
  have hne' : K.lab (18+u)≠K.lab (18+v) := by
    intro he
    have hh := K.lab_inj (K.positive_lt_n h1.1) (K.positive_lt_n h2.1) he
    omega
  let p : G.Walk (K.lab (18+u)) (K.lab (18+v)) := .cons h1.2.symm (.cons h2.2 .nil)
  have hp : p.IsPath := by simp [p,Walk.isPath_def,h1.2.symm.ne,h2.2.ne,hne']
  by_contra hn
  have hh : C9Loss4.near K.ppGraph (18+u) (18+v) 3=true := by
    cases h : C9Loss4.near K.ppGraph (18+u) (18+v) 3 <;> simp_all
  have hrow := C9Loss4.near_sound _ _ _ _ hh
  apply C9Loss4Native.rowWithin_excluded_path G K.lab K.ppGraph F.girth p hp
    (e:=s(K.lab (18+u),b)) (by simp [p]) (by change 3+2≤5; decide) _ hrow
  intro a c hc
  have hr := K.placed_partial_row K.ppList (List.Sublist.refl _) a c hc
  refine ⟨hr.2.2,?_⟩
  intro he
  rcases Sym2.eq_iff.mp he with ⟨_,h⟩|⟨h,_⟩
  · exact K.active_not_blank hr.2.1 hb h
  · exact K.active_not_blank hr.1 hb h

theorem cross_rows_intersection {b c : V} (hbc : b≠c)
    {u v : Nat} (hu : u∈K.blankRow b) (hv : v∈K.blankRow b)
    (hu' : u∈K.blankRow c) (hv' : v∈K.blankRow c) :
    u=v := by
  by_contra hne
  have h1 := (K.blankRow_mem b u).mp hu
  have h2 := (K.blankRow_mem b v).mp hv
  have h3 := (K.blankRow_mem c u).mp hu'
  have h4 := (K.blankRow_mem c v).mp hv'
  have hne' : K.lab (18+u)≠K.lab (18+v) := by
    intro he
    have hh := K.lab_inj (K.positive_lt_n h1.1) (K.positive_lt_n h2.1) he
    omega
  let p : G.Walk (K.lab (18+u)) (K.lab (18+v)) := .cons h1.2.symm (.cons h2.2 .nil)
  let q : G.Walk (K.lab (18+u)) (K.lab (18+v)) := .cons h3.2.symm (.cons h4.2 .nil)
  have hp : p.IsPath := by simp [p,Walk.isPath_def,h1.2.symm.ne,h2.2.ne,hne']
  have hq : q.IsPath := by simp [q,Walk.isPath_def,h3.2.symm.ne,h4.2.ne,hne']
  have hh := congrArg (fun w : G.Walk (K.lab (18+u)) (K.lab (18+v))=>w.getVert 1)
    (short_paths_unique_g6 G F.girth hp hq (by change (2:Nat)+2≤5; decide))
  exact hbc hh

omit K in
theorem flags_zero (i : Fin 9) (z : V) (hq : T.qR1 z=0) :
    T.directCover9 i z=false ∧ T.thirdCover9 i z=false := by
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
  constructor
  · cases h : T.directCover9 i z
    · rfl
    · have hf := (T.directCover9_spec i z).mp h
      simp [hraw,hsp] at hf
  · cases h : T.thirdCover9 i z
    · rfl
    · have hf := (T.thirdCover9_spec i z).mp h
      simp [hraw] at hf

omit K in
theorem third_flag_positive (i : Fin 9) {z : V} (hz : z∈T.O9s)
    (h : T.thirdCover9 i z=true) : z∈T.L9s := by
  apply mem_filter.mpr
  refine ⟨hz,?_⟩
  change 0<T.qR1 z
  by_contra hn
  have hq : T.qR1 z=0 := by omega
  rw [(flags_zero (T:=T) i z hq).2] at h
  contradiction

omit K in
theorem raw4_bounded (g : C9Loss4.Graph) (u : Nat) :
    C9Loss4.Bounded9 (C9NineFourKey.raw4 g u) := by
  intro i hi
  let f : Nat→Nat→Nat := fun a k=>if
    (C9Loss4.reach g (C9Loss4.bit (18+u)) 3).testBit k ||
    (C9Loss4.reach g (C9Loss4.bit (18+u)) 3).testBit ((k+1)%9) then a ||| C9Loss4.bit k else a
  have h : ∀ xs : List Nat,(∀ k∈xs,k<9)→∀ a : Nat,a.testBit i=false→
      (xs.foldl f a).testBit i=false := by
    intro xs
    induction xs with
    | nil => intro _ a ha; exact ha
    | cons k ks ih =>
      intro hxs a ha
      rw [List.foldl_cons]
      apply ih (fun w hw=>hxs w (List.mem_cons_of_mem _ hw))
      have hk := hxs k (by simp)
      have hb : (C9Loss4.bit k).testBit i=false := by
        cases ht : (C9Loss4.bit k).testBit i with
        | false => rfl
        | true =>
          have he := (C9Loss4.bit_testBit_iff k i).mp ht
          omega
      dsimp [f]
      split
      · simp only [Nat.testBit_or,ha,hb,Bool.false_or]
      · exact ha
  exact h (List.range 9) (fun k hk=>List.mem_range.mp hk) 0 (by simp)

theorem local_a2_bounded (u : Nat) : C9Loss4.Bounded9 (K.d.a2.getD u 0) := by
  by_cases hu : u<K.xs.length
  · rw [K.data_a2_at hu]
    apply C9Loss4.arc2_bounded
    have hl := K.len_parents
    exact (C9NineThreeNativeKey.parents_row_guard _ _ F.native_shared_guard _
      (by rw [C9NineFourKey.getD_at _ _ _ (by omega)]; exact List.get_mem _ _)).2.1
  · have hl := K.len_parents
    change C9Loss4.Bounded9 ((F.nativeParents.map C9Loss4.arc2).getD u 0)
    have hlen : (F.nativeParents.map C9Loss4.arc2).length≤u := by simp; omega
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none hlen,C9Loss4.Bounded9]

theorem local_a4_bounded (u : Nat) : C9Loss4.Bounded9 (K.d.a4.getD u 0) := by
  by_cases hu : u<K.xs.length
  · rw [K.data_a4_at hu]
    exact raw4_bounded K.g u
  · have hl := K.len_parents
    change C9Loss4.Bounded9 (((List.range F.nativeParents.length).map (C9NineFourKey.raw4 K.g)).getD u 0)
    have hlen : ((List.range F.nativeParents.length).map (C9NineFourKey.raw4 K.g)).length≤u := by simp; omega
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none hlen,C9Loss4.Bounded9]

theorem blankRow_cover {b : V} (hb : b∈T.Z9s) :
    C9Loss4.crossCover K.d K.localPPData (K.blankRow b)=true := by
  apply (C9Loss4.crossCover_iff _ _ _ K.local_a2_bounded K.local_a4_bounded).mpr
  intro u hu i hi
  let j : Fin 9 := ⟨i,hi⟩
  have h := (K.blankRow_mem b u).mp hu
  have hO := T.L_outer_R1 (K.positive_vertex_mem h.1)
  rcases T.outer9_edge_flags F.noFar hO (T.Z_outer_R1 hb) h.2.symm j with hd|hd|⟨y,hy,ht⟩|⟨y,hy,ht⟩
  · exact Or.inl (by rw [K.data_a4_at h.1]; exact K.directCover_raw4 h.1 j hd)
  · rw [(flags_zero (T:=T) j b (T.Z_q0_R1 hb)).1] at hd
    contradiction
  · have hm := mem_inter.mp (mem_erase.mp hy).2
    have hL := third_flag_positive (T:=T) j hm.2 ht
    obtain ⟨v,hv,rfl⟩ := K.positive_index hL
    have hadj := (G.mem_neighborFinset _ _).mp hm.1
    refine Or.inr (Or.inl ⟨v,?_,by rw [K.data_a2_at hv]; exact K.thirdCover_arc2 hv j ht⟩)
    exact (K.ppNbr_mem u v).mpr ⟨h.1,hv,hadj⟩
  · have hm := mem_inter.mp (mem_erase.mp hy).2
    have hL := third_flag_positive (T:=T) j hm.2 ht
    obtain ⟨v,hv,rfl⟩ := K.positive_index hL
    have hadj := (G.mem_neighborFinset _ _).mp hm.1
    have hne : v≠u := by intro he; subst v; exact (mem_erase.mp hy).1 rfl
    refine Or.inr (Or.inr ⟨v,?_,by rw [K.data_a2_at hv]; exact K.thirdCover_arc2 hv j ht⟩)
    simp [C9Loss4.removeLabel,(K.blankRow_mem b v).mpr ⟨hv,hadj⟩,hne]

theorem blankRow_domain {b : V} (hb : b∈T.Z9s) :
    K.blankRow b∈C9NineThree.crossDomain K.localFrame K.d K.localPPData (K.blankRow b).length := by
  unfold C9NineThree.crossDomain
  apply List.mem_filter.mpr
  constructor
  · apply C9Loss4.subsets_complete
    change (K.blankRow b).Sublist ((List.range F.nativeParents.length).filter _)
    apply C9NineFourKey.filter_sublist_of_imp
    intro u hu h
    apply decide_eq_true
    exact K.blankRow_rem_pos hb (List.mem_filter.mpr ⟨hu,h⟩)
  · rw [Bool.and_eq_true]
    refine ⟨?_,K.blankRow_cover hb⟩
    apply List.all_eq_true.mpr
    intro e he
    have hp := C9NineFourKey.unorderedPairs_proj _ _ he
    have hlt := ((C9NineFourKey.unorderedPairs_sorted_mem _ (K.blankRow_pairwise b) e.1 e.2).mp he).2.2
    have hn := K.cross_pair_near_false hb hp.1 hp.2 hlt.ne
    have hlen := (K.blankRow_mem b e.1).mp hp.1
    have hl := K.len_parents
    have hh : e.1<((List.range F.nativeParents.length).map (fun u=>C9Loss4.reach K.ppGraph (C9Loss4.bit (18+u)) 3)).length := by simp; omega
    change !(((List.range F.nativeParents.length).map (fun u=>C9Loss4.reach K.ppGraph (C9Loss4.bit (18+u)) 3)).getD e.1 0).testBit (18+e.2)=true
    rw [C9NineFourKey.getD_at _ _ _ hh]
    have hbit : (C9Loss4.reach K.ppGraph (C9Loss4.bit (18+e.1)) 3).testBit (18+e.2)=false := hn
    simp [hbit]

theorem blankRow_all_domain {b : V} (hb : b∈T.Z9s) :
    K.blankRow b∈(List.range 4).flatMap (C9NineThree.crossDomain K.localFrame K.d K.localPPData) :=
  List.mem_flatMap.mpr ⟨(K.blankRow b).length,List.mem_range.mpr (by have h:=K.blankRow_size hb; omega),K.blankRow_domain hb⟩

theorem localCross_native : C9NineThree.localCrossOK K.localFrame K.d K.localPPData=true := by
  unfold C9NineThree.localCrossOK
  apply List.all_eq_true.mpr
  intro u hu
  have hu' : u<K.xs.length := by
    have h := List.mem_range.mp hu
    change u<F.nativeParents.length at h
    have hp := K.len_parents
    omega
  let a := K.lab (18+u)
  have hrem := K.local_rem_at hu'
  have hcap := K.actual_rem_le2 hu'
  change K.localPPData.rem.getD u 0=T.dZ1 a at hrem
  change T.dZ1 a≤2 at hcap
  let rows := (List.range 4).flatMap (C9NineThree.crossDomain K.localFrame K.d K.localPPData)
  have heligible : ∀ b∈G.neighborFinset a∩T.Z9s,
      K.blankRow b∈rows.filter (fun s=>s.contains u) := by
    intro b hb
    apply List.mem_filter.mpr
    refine ⟨K.blankRow_all_domain (mem_inter.mp hb).2,?_⟩
    exact List.contains_iff_mem.mpr ((K.blankRow_mem b u).mpr
      ⟨hu',((G.mem_neighborFinset _ _).mp (mem_inter.mp hb).1).symm⟩)
  change (if K.localPPData.rem.getD u 0=0 then true else
    if K.localPPData.rem.getD u 0=1 then !(rows.filter fun s=>s.contains u).isEmpty else
    if K.localPPData.rem.getD u 0=2 then (rows.filter fun s=>s.contains u).any (fun a=>
      (rows.filter fun s=>s.contains u).any (fun b=>
        (C9Loss4.removeLabel a u).all (fun v=>!(C9Loss4.removeLabel b u).contains v)))
    else false)=true
  rw [hrem]
  by_cases h0 : T.dZ1 a=0
  · rw [ite_eq_left h0]
  by_cases h1 : T.dZ1 a=1
  · have hc : 0<(G.neighborFinset a∩T.Z9s).card := by change 0<T.dZ1 a; omega
    obtain ⟨b,hb⟩ := card_pos.mp hc
    have hmem := heligible b hb
    rw [ite_eq_right h0,ite_eq_left h1]
    cases h : rows.filter (fun s=>s.contains u) with
    | nil => rw [h] at hmem; simp at hmem
    | cons v vs => rfl
  · have h2 : T.dZ1 a=2 := by omega
    have hc : (G.neighborFinset a∩T.Z9s).card=2 := h2
    obtain ⟨b,c,hne,he⟩ := card_eq_two.mp hc
    have hb : b∈G.neighborFinset a∩T.Z9s := by rw [he]; simp
    have hc' : c∈G.neighborFinset a∩T.Z9s := by rw [he]; simp
    have hu1 := (K.blankRow_mem b u).mpr ⟨hu',((G.mem_neighborFinset _ _).mp (mem_inter.mp hb).1).symm⟩
    have hu2 := (K.blankRow_mem c u).mpr ⟨hu',((G.mem_neighborFinset _ _).mp (mem_inter.mp hc').1).symm⟩
    rw [ite_eq_right h0,ite_eq_right h1,ite_eq_left h2]
    apply List.any_eq_true.mpr
    refine ⟨K.blankRow b,heligible b hb,?_⟩
    apply List.any_eq_true.mpr
    refine ⟨K.blankRow c,heligible c hc',?_⟩
    apply List.all_eq_true.mpr
    intro v hv
    have hv' : v∈K.blankRow b ∧ v≠u := by simpa [C9Loss4.removeLabel] using hv
    have hno : v∉C9Loss4.removeLabel (K.blankRow c) u := by
      intro hh
      have hv'' : v∈K.blankRow c ∧ v≠u := by simpa [C9Loss4.removeLabel] using hh
      exact hv'.2 ((K.cross_rows_intersection hne hu1 hv'.1 hu2 hv''.1).symm)
    simp [hno]

end NativeCoreContext
end NineSpokeThreeContext
end Cycle9Frame
end Erdos934Subcubic

#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.blankRow_mem
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.blankRow_nodup
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.blankRow_pairwise
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.blankRow_image
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.blankRow_card
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.blankRow_size
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.local_rem_at
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.blankRow_rem_pos
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.active_not_blank
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.cross_pair_near_false
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.cross_rows_intersection
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.flags_zero
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.third_flag_positive
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.raw4_bounded
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.local_a2_bounded
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.local_a4_bounded
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.blankRow_cover
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.blankRow_domain
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.blankRow_all_domain
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.localCross_native
