/-
Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Actual shared-child masks for nine spoke vertices and four direct edges.
-/
import CycleNineM9T4Ordered
namespace C9NineFourKey
open C9Loss4

def allPairs : List Edge := unorderedPairs (List.range 9)
def directGraph (es : List Edge) : Graph :=
  addEdges (List.replicate 32 0)
    (Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.baseEdges ++
      (es.map fun e=>(9+e.1,9+e.2)))
def sharedAllowed (es : List Edge) : List Edge :=
  let g := directGraph es
  allPairs.filter (fun e=>
    decide ((neighbours es e.1).length<2 ∧ (neighbours es e.2).length<2) &&
    !near g (9+e.1) (9+e.2) 3)

theorem allPairs_nodup : allPairs.Nodup := by decide +kernel

theorem addEdges_row_origin (g : Graph) (es : List Edge)
    (hv : ∀ e∈es,e.1<g.length ∧ e.2<g.length ∧ e.1≠e.2)
    (a b : Nat) (h : ((addEdges g es).getD a 0).testBit b=true) :
    (g.getD a 0).testBit b=true ∨ ∃ e∈es,(a,b)=e ∨ (a,b)=e.swap := by
  induction es generalizing g with
  | nil => exact Or.inl h
  | cons e es ih =>
    rcases e with ⟨u,v⟩
    have hc := hv (u,v) (by simp)
    have ht : ∀ e∈es,e.1<(addEdge g u v).length ∧ e.2<(addEdge g u v).length ∧ e.1≠e.2 := by
      intro e he
      simpa [addEdge] using hv e (List.mem_cons_of_mem _ he)
    change ((addEdges (addEdge g u v) es).getD a 0).testBit b=true at h
    rcases ih (addEdge g u v) ht h with h|⟨f,hf,hq⟩
    · rcases (row_addEdge_iff g u v a b hc.1 hc.2.1 hc.2.2).mp h with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨(a,b),by simp,Or.inl rfl⟩
      · exact Or.inr ⟨(b,a),by simp,Or.inr rfl⟩
    · exact Or.inr ⟨f,List.mem_cons_of_mem _ hf,hq⟩

end C9NineFourKey
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace Cycle9Frame
namespace NineSpokeFourContext
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {T : Cycle9Frame G} (F : NineSpokeFourContext T)
include F

theorem shared_labels_exists (z : ↥T.twoParent8) :
    ∃ p : Fin 9×Fin 9,p.1<p.2 ∧ T.directLabels9 z.val={p.1,p.2} := by
  have hc : (T.directLabels9 z.val).card=2 := F.shared_raw_two z.property
  obtain ⟨a,b,hne,he⟩ := card_eq_two.mp hc
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨(a,b),h,he⟩
  · exact ⟨(b,a),h,by simpa [Finset.pair_comm] using he⟩

noncomputable def sharedPair (z : ↥T.twoParent8) : Fin 9×Fin 9 :=
  Classical.choose (F.shared_labels_exists z)

theorem sharedPair_spec (z : ↥T.twoParent8) :
    (F.sharedPair z).1<(F.sharedPair z).2 ∧
      T.directLabels9 z.val={(F.sharedPair z).1,(F.sharedPair z).2} :=
  Classical.choose_spec (F.shared_labels_exists z)

theorem sharedPair_adj (z : ↥T.twoParent8) :
    G.Adj (T.X (F.sharedPair z).1) z.val ∧ G.Adj (T.X (F.sharedPair z).2) z.val := by
  have he := (F.sharedPair_spec z).2
  exact ⟨T.mem_directLabels9.mp (by rw [he]; simp),T.mem_directLabels9.mp (by rw [he]; simp)⟩

theorem sharedPair_injective : Function.Injective F.sharedPair := by
  intro z w he
  have hzw := F.sharedPair_adj z
  have hww := F.sharedPair_adj w
  rw [←he] at hww
  let i := (F.sharedPair z).1
  let j := (F.sharedPair z).2
  change G.Adj (T.X i) z.val ∧ G.Adj (T.X j) z.val at hzw
  change G.Adj (T.X i) w.val ∧ G.Adj (T.X j) w.val at hww
  have hn : T.X i≠T.X j := fun h=>(F.sharedPair_spec z).1.ne (F.X_injective h)
  let p : G.Walk (T.X i) (T.X j) := .cons hzw.1 (.cons hzw.2.symm .nil)
  let q : G.Walk (T.X i) (T.X j) := .cons hww.1 (.cons hww.2.symm .nil)
  have hp : p.IsPath := by simp [p,Walk.isPath_def,hzw.1.ne,hzw.2.symm.ne,hn]
  have hq : q.IsPath := by simp [q,Walk.isPath_def,hww.1.ne,hww.2.symm.ne,hn]
  have hh := congrArg (fun w : G.Walk (T.X i) (T.X j)=>w.getVert 1)
    (short_paths_unique_g6 G F.girth hp hq (by change (2:Nat)+2≤5; decide))
  exact Subtype.ext hh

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
    (h : ((C9NineFourKey.directGraph (sortedNumericList T)).getD a 0).testBit b=true) :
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
    C9Loss4.near (C9NineFourKey.directGraph (sortedNumericList T)) (9+i.val) (9+j.val) 3=false := by
  by_contra hh
  have htrue : C9Loss4.near (C9NineFourKey.directGraph (sortedNumericList T)) (9+i.val) (9+j.val) 3=true := by
    cases h : C9Loss4.near (C9NineFourKey.directGraph (sortedNumericList T)) (9+i.val) (9+j.val) 3 <;> simp_all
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

omit F in
theorem allPairs_mem : ∀ p : Fin 9×Fin 9,
    pairNat p∈C9NineFourKey.allPairs ↔ p.1<p.2 := by decide +kernel

theorem sharedPair_allowed (z : ↥T.twoParent8) :
    pairNat (F.sharedPair z)∈C9NineFourKey.sharedAllowed (sortedNumericList T) := by
  have h := F.sharedPair_spec z
  have hz := (mem_filter.mp z.property).1
  have ha := F.sharedPair_adj z
  apply List.mem_filter.mpr
  refine ⟨(allPairs_mem _).mpr h.1,?_⟩
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨F.spare_at_shared hz ha.1,F.spare_at_shared hz ha.2⟩,
    congrArg Bool.not (F.sharedPair_near_false h.1.ne hz ha.1 ha.2)⟩

noncomputable def rawShared (F : NineSpokeFourContext T) : List C9Loss4.Edge :=
  T.twoParent8.attach.toList.map (pairNat ∘ F.sharedPair)

noncomputable def sortedShared (F : NineSpokeFourContext T) : List C9Loss4.Edge :=
  (C9NineFourKey.sharedAllowed (sortedNumericList T)).filter (fun e=>decide (e∈F.rawShared))

theorem rawShared_nodup : F.rawShared.Nodup := by
  apply List.Nodup.map (pairNat_injective.comp F.sharedPair_injective)
  change T.twoParent8.attach.val.toList.Nodup
  rw [←Multiset.coe_nodup,Multiset.coe_toList]
  exact T.twoParent8.attach.2

theorem shared_sorted_perm : F.sortedShared.Perm F.rawShared := by
  have hn : F.sortedShared.Nodup := by
    unfold sortedShared C9NineFourKey.sharedAllowed
    exact (C9NineFourKey.allPairs_nodup.filter _).filter _
  apply (List.perm_ext_iff_of_nodup hn F.rawShared_nodup).mpr
  intro e
  unfold sortedShared
  simp only [List.mem_filter,decide_eq_true_eq]
  constructor
  · exact And.right
  · intro h
    obtain ⟨z,hz,he⟩ := List.mem_map.mp h
    exact ⟨he ▸ F.sharedPair_allowed z,h⟩

theorem shared_sorted_sublist :
    F.sortedShared.Sublist (C9NineFourKey.sharedAllowed (sortedNumericList T)) := List.filter_sublist

theorem shared_sorted_length : F.sortedShared.length=T.twoParent8.card := by
  rw [F.shared_sorted_perm.length_eq]
  simp [rawShared]

theorem shared_sorted_count : F.sortedShared.length≤2 := by
  rw [F.shared_sorted_length]
  exact F.cost_and_count.1


theorem shared_sorted_order (e : C9Loss4.Edge) (he : e∈F.sortedShared) : e.1<e.2 := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (F.shared_sorted_perm.mem_iff.mp he)
  exact (F.sharedPair_spec z).1

theorem shared_sorted_neighbours_nodup (u : Nat) :
    (C9Loss4.neighbours F.sortedShared u).Nodup :=
  C9NineFourKey.neighbours_nodup _ _ (F.shared_sorted_perm.nodup_iff.mpr F.rawShared_nodup)
    F.shared_sorted_order

theorem shared_sorted_degree_bound (u : Fin 9) :
    (C9Loss4.neighbours F.sortedShared u.val).length≤degIn G T.O9s (T.X u) := by
  classical
  let U := T.twoParent8.attach.filter (fun z=>G.Adj (T.X u) z.val)
  let other : ↥T.twoParent8 → Nat := fun z=>
    if (F.sharedPair z).1=u then (F.sharedPair z).2.val else (F.sharedPair z).1.val
  have hsub : (C9Loss4.neighbours F.sortedShared u.val).toFinset ⊆ U.image other := by
    intro v hv
    have hm := (C9NineFourKey.mem_neighbours _ _ _).mp (List.mem_toFinset.mp hv)
    rcases hm with h|h
    · obtain ⟨z,hz,he⟩ := List.mem_map.mp (F.shared_sorted_perm.mem_iff.mp h)
      have h1 : (F.sharedPair z).1=u := Fin.ext (congrArg Prod.fst he)
      have h2 : (F.sharedPair z).2.val=v := congrArg Prod.snd he
      have ha := (F.sharedPair_adj z).1
      rw [h1] at ha
      exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_attach _ _,ha⟩,by simp [other,h1,h2]⟩
    · obtain ⟨z,hz,he⟩ := List.mem_map.mp (F.shared_sorted_perm.mem_iff.mp h)
      have h2 : (F.sharedPair z).2=u := Fin.ext (congrArg Prod.snd he)
      have h1 : (F.sharedPair z).1.val=v := congrArg Prod.fst he
      have hn : (F.sharedPair z).1≠u := by rw [←h2]; exact (F.sharedPair_spec z).1.ne
      have ha := (F.sharedPair_adj z).2
      rw [h2] at ha
      exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_attach _ _,ha⟩,by simp [other,hn,h1]⟩
  have hle := card_le_card hsub
  rw [List.toFinset_card_of_nodup (F.shared_sorted_neighbours_nodup _)] at hle
  have hcap : (U.image Subtype.val).card≤degIn G T.O9s (T.X u) := by
    apply card_le_card
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_filter.mp hw).2,
      (mem_filter.mp w.property).1⟩
  rw [card_image_of_injective _ Subtype.val_injective] at hcap
  exact le_trans hle (le_trans card_image_le hcap)

theorem shared_combined_degree (u : Fin 9) :
    (C9Loss4.neighbours (sortedNumericList T) u.val).length+
      (C9Loss4.neighbours F.sortedShared u.val).length≤2 := by
  rw [F.sorted_neighbours_card,F.directNbr_card]
  have hp := T.spoke_cycle_positive9 (T.X9s_mem u)
  have hd := T.spoke_degree_partition9 F.cubic F.girth (T.X9s_mem u)
  have hs := F.shared_sorted_degree_bound u
  omega

theorem shared_mask_contract :
    F.sortedShared.Sublist (C9NineFourKey.sharedAllowed (sortedNumericList T)) ∧
    F.sortedShared.length=T.twoParent8.card ∧ F.sortedShared.length≤2 ∧
    (List.range 9).all (fun u=>decide ((C9Loss4.neighbours (sortedNumericList T) u).length+
      (C9Loss4.neighbours F.sortedShared u).length≤2))=true := by
  refine ⟨F.shared_sorted_sublist,F.shared_sorted_length,F.shared_sorted_count,?_⟩
  apply List.all_eq_true.mpr
  intro u hu
  exact decide_eq_true (F.shared_combined_degree ⟨u,List.mem_range.mp hu⟩)

end NineSpokeFourContext
end Cycle9Frame
end Erdos934Subcubic

#print axioms C9NineFourKey.allPairs_nodup
#print axioms C9NineFourKey.addEdges_row_origin
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.shared_labels_exists
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.sharedPair_spec
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.sharedPair_adj
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.sharedPair_injective
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.coreLab_spoke
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.coreLab_mem_CX9
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.sorted_neighbours_card
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.spare_at_shared
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.directGraph_row
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.sharedPair_near_false
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.allPairs_mem
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.sharedPair_allowed
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.rawShared_nodup
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.shared_sorted_perm
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.shared_sorted_sublist
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.shared_sorted_length
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.shared_sorted_count
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.shared_sorted_order
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.shared_sorted_neighbours_nodup
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.shared_sorted_degree_bound
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.shared_combined_degree
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.shared_mask_contract
