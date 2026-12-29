/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Actual blank coordinates, labeled BB graph and cross-row Hall necessity.
No canonical blank-shape premise and no weighted PP budget. -/
import CycleNineM9T3PPArcs
import C9NineThreeNativeHall
namespace Erdos934Subcubic
open SimpleGraph Finset
set_option maxHeartbeats 12000000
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

omit K in
noncomputable def blanks (T : Cycle9Frame G) : List V := T.Z9s.toList
omit K in
theorem blanks_nodup : (blanks T).Nodup := by
  change T.Z9s.val.toList.Nodup
  rw [←Multiset.coe_nodup,Multiset.coe_toList]
  exact T.Z9s.2
omit K in
theorem blanks_image : (blanks T).toFinset=T.Z9s := by simp [blanks]
omit K in
theorem blanks_length : (blanks T).length=T.Z9s.card := by
  rw [←List.toFinset_card_of_nodup (blanks_nodup (T:=T)),blanks_image]

theorem Z_eq : C9NineThree.Z K.localFrame=T.Z9s.card := by
  change 14-F.nativeParents.length=T.Z9s.card
  have h := F.cards
  have hl := K.lengthEq
  have hp := K.len_parents
  omega

theorem blank_count_le6 : C9NineThree.Z K.localFrame≤6 := by
  rw [K.Z_eq]
  have h := F.cards.2.2
  have he := F.excess_le_four
  omega

omit K in
noncomputable def blankLab (T : Cycle9Frame G) (b : Nat) : V :=
  if h:b<(blanks T).length then (blanks T).get ⟨b,h⟩ else T.C 0

theorem blankLab_get {b : Nat} (hb : b<C9NineThree.Z K.localFrame) :
    blankLab T b=(blanks T).get ⟨b,by rw [blanks_length,←K.Z_eq];exact hb⟩ := by
  simp [blankLab,show b<(blanks T).length from by rw [blanks_length,←K.Z_eq];exact hb]

theorem blankLab_mem {b : Nat} (hb : b<C9NineThree.Z K.localFrame) :
    blankLab T b∈T.Z9s := by
  rw [K.blankLab_get hb,←blanks_image,List.mem_toFinset]
  exact List.get_mem _ _

theorem blankLab_inj {a b : Nat} (ha : a<C9NineThree.Z K.localFrame)
    (hb : b<C9NineThree.Z K.localFrame) (h : blankLab T a=blankLab T b) : a=b := by
  rw [K.blankLab_get ha,K.blankLab_get hb] at h
  exact congrArg Fin.val ((blanks_nodup (T:=T)).injective_get h)

theorem blank_index {z : V} (hz : z∈T.Z9s) :
    ∃ b<C9NineThree.Z K.localFrame,blankLab T b=z := by
  have hz' : z∈blanks T := List.mem_toFinset.mp ((blanks_image (T:=T)).symm ▸ hz)
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hz'
  have hb : i.val<C9NineThree.Z K.localFrame := by rw [K.Z_eq,←blanks_length]; exact i.isLt
  exact ⟨i.val,hb,(K.blankLab_get hb).trans hi⟩

noncomputable def bbList (K : NativeCoreContext F) : List C9Loss4.Edge :=
  (C9Loss4.unorderedPairs (List.range (C9NineThree.Z K.localFrame))).filter
    (fun e=>decide (G.Adj (blankLab T e.1) (blankLab T e.2)))

theorem bbList_mem (e : C9Loss4.Edge) :
    e∈K.bbList ↔ e.1<e.2 ∧ e.2<C9NineThree.Z K.localFrame ∧
      G.Adj (blankLab T e.1) (blankLab T e.2) := by
  have h : e∈C9Loss4.unorderedPairs (List.range (C9NineThree.Z K.localFrame)) ↔
      e.1<e.2∧e.2<C9NineThree.Z K.localFrame := by
    rcases e with ⟨a,b⟩
    rw [C9NineFourKey.unorderedPairs_sorted_mem _ List.pairwise_lt_range]
    simp only [List.mem_range,Prod.fst,Prod.snd]
    omega
  unfold bbList
  rw [List.mem_filter,h]
  simp only [decide_eq_true_eq,and_assoc]

theorem bbList_nodup : K.bbList.Nodup :=
  (C9NineFourKey.unorderedPairs_nodup_of_nodup _ List.nodup_range).filter _

theorem bb_unweighted_sublist :
    K.bbList.Sublist (C9Loss4.unorderedPairs (List.range (C9NineThree.Z K.localFrame))) :=
  List.filter_sublist

theorem bbNbr_mem (a b : Nat) :
    b∈C9Loss4.neighbours K.bbList a ↔ a<C9NineThree.Z K.localFrame ∧
      b<C9NineThree.Z K.localFrame ∧ G.Adj (blankLab T a) (blankLab T b) := by
  rw [C9NineFourKey.mem_neighbours]
  constructor
  · rintro (h|h)
    · obtain ⟨hlt,hb,ha⟩ := (K.bbList_mem (a,b)).mp h
      exact ⟨lt_trans hlt hb,hb,ha⟩
    · obtain ⟨hlt,ha,hh⟩ := (K.bbList_mem (b,a)).mp h
      exact ⟨ha,lt_trans hlt ha,hh.symm⟩
  · rintro ⟨ha,hb,hh⟩
    have hne : a≠b := by intro h; subst b; exact hh.ne rfl
    rcases lt_or_gt_of_ne hne with h|h
    · exact Or.inl ((K.bbList_mem (a,b)).mpr ⟨h,hb,hh⟩)
    · exact Or.inr ((K.bbList_mem (b,a)).mpr ⟨h,ha,hh.symm⟩)

theorem bbNbr_nodup (a : Nat) : (C9Loss4.neighbours K.bbList a).Nodup :=
  C9NineFourKey.neighbours_nodup _ _ K.bbList_nodup
    (fun e he=>((K.bbList_mem e).mp he).1)

theorem bbNbr_image {a : Nat} (ha : a<C9NineThree.Z K.localFrame) :
    ((C9Loss4.neighbours K.bbList a).toFinset.image (blankLab T))=
      G.neighborFinset (blankLab T a)∩T.Z9s := by
  ext v
  rw [Finset.mem_image,mem_inter,G.mem_neighborFinset]
  constructor
  · rintro ⟨b,hb,rfl⟩
    have h := (K.bbNbr_mem a b).mp (List.mem_toFinset.mp hb)
    exact ⟨h.2.2,K.blankLab_mem h.2.1⟩
  · rintro ⟨had,hz⟩
    obtain ⟨b,hb,rfl⟩ := K.blank_index hz
    exact ⟨b,List.mem_toFinset.mpr ((K.bbNbr_mem a b).mpr ⟨ha,hb,had⟩),rfl⟩

theorem bbNbr_card {a : Nat} (ha : a<C9NineThree.Z K.localFrame) :
    (C9Loss4.neighbours K.bbList a).length=T.dZ1 (blankLab T a) := by
  have h := congrArg Finset.card (K.bbNbr_image ha)
  rw [Finset.card_image_of_injOn (by
    intro u hu v hv he
    exact K.blankLab_inj ((K.bbNbr_mem a u).mp (List.mem_toFinset.mp hu)).2.1
      ((K.bbNbr_mem a v).mp (List.mem_toFinset.mp hv)).2.1 he),
      List.toFinset_card_of_nodup (K.bbNbr_nodup a)] at h
  exact h

theorem bb_degree_le3 {a : Nat} (ha : a<C9NineThree.Z K.localFrame) :
    (C9Loss4.neighbours K.bbList a).length≤3 := by
  rw [K.bbNbr_card ha]
  have hz := K.blankLab_mem ha
  have hd := F.qd3 (T.Z_outer_R1 hz)
  have h0 := T.Z_q0_R1 hz
  have hsplit := T.degLZ_R1 (blankLab T a)
  omega

theorem bb_need_eq {a : Nat} (ha : a<C9NineThree.Z K.localFrame) :
    3-(C9Loss4.neighbours K.bbList a).length=(K.blankRow (blankLab T a)).length := by
  rw [K.bbNbr_card ha,K.blankRow_card]
  have hz := K.blankLab_mem ha
  have hd := F.qd3 (T.Z_outer_R1 hz)
  have h0 := T.Z_q0_R1 hz
  have hsplit := T.degLZ_R1 (blankLab T a)
  omega

theorem bb_safe :
    C9Loss4.safeEdges (List.replicate 32 0) K.bbList=
      some (C9Loss4.addEdges (List.replicate 32 0) K.bbList) := by
  apply C9Loss4Native.safeEdges_native G (blankLab T) _ F.girth
  · intro e he
    obtain ⟨h1,h2,had⟩ := (K.bbList_mem e).mp he
    have hZ := K.blank_count_le6
    exact ⟨by simp; omega,by simp; omega,h1.ne,had⟩
  · apply List.Nodup.map_on _ K.bbList_nodup
    intro e he f hf h
    obtain ⟨h1,h2,_⟩ := (K.bbList_mem e).mp he
    obtain ⟨h3,h4,_⟩ := (K.bbList_mem f).mp hf
    change s(blankLab T e.1,blankLab T e.2)=s(blankLab T f.1,blankLab T f.2) at h
    rcases Sym2.eq_iff.mp h with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact Prod.ext (K.blankLab_inj (lt_trans h1 h2) (lt_trans h3 h4) ha)
        (K.blankLab_inj h2 h4 hb)
    · have x := K.blankLab_inj (lt_trans h1 h2) h4 ha
      have y := K.blankLab_inj h2 (lt_trans h3 h4) hb
      omega
  · intro a b h
    have hz : ∀ n k : Nat,(List.replicate n (0:Nat)).getD k 0=0 := by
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

noncomputable def crossSelection (K : NativeCoreContext F) (b : Nat) : Finset Nat :=
  (K.blankRow (blankLab T b)).toFinset

theorem crossSelection_bounds {b : Nat} (_hb : b<C9NineThree.Z K.localFrame) :
    K.crossSelection b⊆Finset.range (C9NineThree.P K.localFrame) := by
  intro u hu
  have h := (K.blankRow_mem (blankLab T b) u).mp (List.mem_toFinset.mp hu)
  apply mem_range.mpr
  change u<F.nativeParents.length
  have hp := K.len_parents
  omega

theorem crossSelection_card {b : Nat} (hb : b<C9NineThree.Z K.localFrame) :
    (K.crossSelection b).card=3-(C9Loss4.neighbours K.bbList b).length := by
  rw [crossSelection,List.toFinset_card_of_nodup (K.blankRow_nodup _),K.bb_need_eq hb]

theorem crossSelection_domain {b : Nat} (hb : b<C9NineThree.Z K.localFrame) :
    K.blankRow (blankLab T b)∈
      (C9NineThree.domains K.localFrame K.d K.localPPData K.bbList).getD b [] := by
  have hd := K.blankRow_domain (K.blankLab_mem hb)
  rw [←K.bb_need_eq hb] at hd
  change _∈((List.range (C9NineThree.Z K.localFrame)).map
    (fun a=>C9NineThree.crossDomain K.localFrame K.d K.localPPData
      (3-(C9Loss4.neighbours K.bbList a).length))).getD b []
  rw [C9NineFourKey.getD_at _ _ _ (by simpa using hb)]
  simpa using hd

theorem crossSelection_support {b u : Nat} (hb : b<C9NineThree.Z K.localFrame)
    (hu : u∈K.crossSelection b) :
    C9NineThree.support (C9NineThree.domains K.localFrame K.d K.localPPData K.bbList) b u=true := by
  exact List.any_eq_true.mpr ⟨K.blankRow (blankLab T b),K.crossSelection_domain hb,
    List.contains_iff_mem.mpr (List.mem_toFinset.mp hu)⟩

theorem crossSelection_cap {u : Nat} (hu : u<C9NineThree.P K.localFrame) :
    ((Finset.range (C9NineThree.Z K.localFrame)).filter
      (fun b=>u∈K.crossSelection b)).card≤K.localPPData.rem.getD u 0 := by
  have hp : u<K.xs.length := by
    change u<F.nativeParents.length at hu
    rw [K.len_parents]
    exact hu
  let A := (Finset.range (C9NineThree.Z K.localFrame)).filter
      (fun b=>u∈K.crossSelection b)
  have he : A.image (blankLab T)=G.neighborFinset (K.lab (18+u))∩T.Z9s := by
    ext z
    rw [Finset.mem_image,mem_inter,G.mem_neighborFinset]
    constructor
    · rintro ⟨b,hb,rfl⟩
      have h := mem_filter.mp hb
      have had := (K.blankRow_mem (blankLab T b) u).mp (List.mem_toFinset.mp h.2)
      exact ⟨had.2.symm,K.blankLab_mem (mem_range.mp h.1)⟩
    · rintro ⟨had,hz⟩
      obtain ⟨b,hb,rfl⟩ := K.blank_index hz
      refine ⟨b,mem_filter.mpr ⟨mem_range.mpr hb,?_⟩,rfl⟩
      exact List.mem_toFinset.mpr ((K.blankRow_mem (blankLab T b) u).mpr ⟨hp,had.symm⟩)
  have hc := congrArg Finset.card he
  rw [Finset.card_image_of_injOn (by
    intro a ha b hb h
    exact K.blankLab_inj (mem_range.mp (mem_filter.mp ha).1)
        (mem_range.mp (mem_filter.mp hb).1) h)] at hc
  rw [K.local_rem_at hp]
  exact le_of_eq hc

theorem no_actual_hall_cut (U : List Nat) (hn : U.Nodup)
    (hU : ∀ b∈U,b<C9NineThree.Z K.localFrame)
    (hbad : C9NineThree.hallCapacity K.localFrame K.localPPData
       (C9NineThree.domains K.localFrame K.d K.localPPData K.bbList) U <
      C9NineThree.hallNeed K.bbList U) : False :=
  no_t3_hall_selection_of_cut K.localFrame K.localPPData K.bbList _
    K.crossSelection U hn hU hbad (fun _ hb=>K.crossSelection_bounds hb)
    (fun _ hb=>K.crossSelection_card hb)
    (fun _ hb _ hu=>K.crossSelection_support hb hu)
    (fun _ hu=>K.crossSelection_cap hu)

end NativeCoreContext
end NineSpokeThreeContext
end Cycle9Frame
end Erdos934Subcubic

#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.blanks_nodup
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.blanks_image
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.blanks_length
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.Z_eq
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.blank_count_le6
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.blankLab_get
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.blankLab_mem
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.blankLab_inj
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.blank_index
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.bbList_mem
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.bbList_nodup
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.bb_unweighted_sublist
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.bbNbr_mem
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.bbNbr_nodup
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.bbNbr_image
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.bbNbr_card
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.bb_degree_le3
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.bb_need_eq
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.bb_safe
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.crossSelection_bounds
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.crossSelection_card
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.crossSelection_domain
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.crossSelection_support
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.crossSelection_cap
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.no_actual_hall_cut
