/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Actual graph-to-witnessed-tree bridge for t3. Static cross capacity
necessity suffices; no weighted PP cap, full graph, or Hall sufficiency. -/
import CycleNineM9T3Final
import C9ThreeRejectTree
import C9CollisionNative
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

theorem base_bounds_zero (e : C9Loss4.Edge) (he : e∈C9NineThree.baseEdges K.localFrame) :
    e.1<18 ∧ e.2<18 ∧ e.1≠e.2 := by
  have hp : (baseEdges++sortedCoords T).Perm (coreEdges (T:=T)) :=
    F.directContext.sortedCoords_perm.append_left baseEdges
  exact F.directContext.coreEdges_bounds e (hp.mem_iff.mp he)

theorem base_actual_zero (e : C9Loss4.Edge) (he : e∈C9NineThree.baseEdges K.localFrame) :
    G.Adj (K.lab e.1) (K.lab e.2) :=
  F.native_core_actual K.xs K.masks e (List.mem_append.mpr (Or.inl he))

omit K in
theorem bool_not_true_false_aux (b : Bool) (h : (!b)=true) : b=false := by cases b <;> simp_all

theorem row_to_parent {a u : Nat} (ha : a<18) (_hu : u<K.xs.length)
    (h : (K.g.getD a 0).testBit (18+u)=true) :
    ∃ v∈F.nativeParents.getD u [],9+v=a := by
  obtain ⟨e,he,hh|hh⟩ := (K.row_iff _ _).mp h
  · rw [←hh] at he
    rcases List.mem_append.mp he with he|he
    · have hb := K.base_bounds_zero _ he
      omega
    · have hb := C9NineThreeNativeKey.positiveEdges_shape _ _ F.native_shared_guard _ he
      omega
  · have heq : e=(18+u,a) := by simpa using (congrArg Prod.swap hh).symm
    rw [heq] at he
    rcases List.mem_append.mp he with he|he
    · have hb := K.base_bounds_zero _ he
      omega
    · obtain ⟨u',hu',he⟩ := List.mem_flatMap.mp he
      obtain ⟨v,hv,heq⟩ := List.mem_map.mp he
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      change 18+u'=18+u at h1
      change 9+v=a at h2
      have h3 : u'=u := by omega
      exact ⟨v,h3 ▸ hv,h2⟩

theorem parentTouches_of_row (a : C9Loss4.Edge) {x u : Nat} (hx : x=a.1∨x=a.2)
    (hxb : x<18) (hu : u<K.xs.length) (h : (K.g.getD x 0).testBit (18+u)=true) :
    C9Collision.threeParentTouches K.localFrame u a=true := by
  obtain ⟨v,hv,he⟩ := K.row_to_parent hxb hu h
  unfold C9Collision.threeParentTouches
  apply List.any_eq_true.mpr
  refine ⟨v,hv,?_⟩
  rcases hx with h|h
  · simp [he,h]
  · simp [he,h]

theorem demand_walk_crosses (a b : C9Loss4.Edge) {x y : Nat}
    (hx : x=a.1∨x=a.2) (hy : y=b.1∨y=b.2)
    (hxb : x<18) (hyb : y<18)
    (p : G.Walk (K.lab x) (K.lab y)) (hp : p.length≤3)
    (hn : C9Loss4.near K.g x y 3=false) :
    ∃ e∈K.ppList,C9Collision.threeCrossesDemand K.localFrame a b e=true := by
  rcases K.rowWithin_three_core_cases p hp x y hxb hyb rfl rfl with hw|⟨u,hu,v,hv,ha,h1,h2⟩
  · have hnear := C9Loss4.near_complete _ _ _ _ hw
    rw [hn] at hnear
    simp at hnear
  · have htu := K.parentTouches_of_row a hx hxb hu h1
    have htv := K.parentTouches_of_row b hy hyb hv (K.row_symm h2)
    have hne : u≠v := by intro h; subst v; exact ha.ne rfl
    have hlen := K.len_parents
    rcases lt_or_gt_of_ne hne with h|h
    · refine ⟨(u,v),(K.ppList_mem _).mpr ⟨h,by omega,ha⟩,?_⟩
      simp [C9Collision.threeCrossesDemand,htu,htv]
    · refine ⟨(v,u),(K.ppList_mem _).mpr ⟨h,by omega,ha.symm⟩,?_⟩
      simp [C9Collision.threeCrossesDemand,htu,htv]


theorem valid_demand_clause_met (r : C9Collision.ThreeReq)
    (hr : C9Collision.threeReqValid K.localFrame r=true) :
    C9Collision.threeReqMet K.localFrame K.ppList r=true := by
  have h : ((C9NineThree.baseEdges K.localFrame).contains r.1=true) ∧
      ((C9NineThree.baseEdges K.localFrame).contains r.2=true) ∧ C9Collision.threeCoreFar K.g r.1 r.2=true := by
    have hg : C9NineThree.core K.localFrame=K.g := rfl
    simpa [C9Collision.threeReqValid,and_assoc,hg] using hr
  let a := r.1
  let b := r.2
  have ha : a∈C9NineThree.baseEdges K.localFrame := List.contains_iff_mem.mp h.1
  have hb : b∈C9NineThree.baseEdges K.localFrame := List.contains_iff_mem.mp h.2.1
  have hfar : C9Collision.threeCoreFar K.g a b=true := h.2.2
  have hab := K.base_bounds_zero a ha
  have hbb := K.base_bounds_zero b hb
  obtain ⟨x,hx,y,hy,p,hp⟩ := near_edges G F.noFar
    (K.base_actual_zero a ha) (K.base_actual_zero b hb)
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
  have hex : ∃ e∈K.ppList,C9Collision.threeCrossesDemand K.localFrame a b e=true := by
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · apply K.demand_walk_crosses a b (Or.inl rfl) (Or.inl rfl) hab.1 hbb.1 p (by omega)
      apply bool_not_true_false_aux
      simp only [C9Collision.threeCoreFar,Bool.and_eq_true] at hfar
      tauto
    · apply K.demand_walk_crosses a b (Or.inl rfl) (Or.inr rfl) hab.1 hbb.2.1 p (by omega)
      apply bool_not_true_false_aux
      simp only [C9Collision.threeCoreFar,Bool.and_eq_true] at hfar
      tauto
    · apply K.demand_walk_crosses a b (Or.inr rfl) (Or.inl rfl) hab.2.1 hbb.1 p (by omega)
      apply bool_not_true_false_aux
      simp only [C9Collision.threeCoreFar,Bool.and_eq_true] at hfar
      tauto
    · apply K.demand_walk_crosses a b (Or.inr rfl) (Or.inr rfl) hab.2.1 hbb.2.1 p (by omega)
      apply bool_not_true_false_aux
      simp only [C9Collision.threeCoreFar,Bool.and_eq_true] at hfar
      tauto
  exact List.any_eq_true.mpr hex


end NativeCoreContext
end NineSpokeThreeContext
end Cycle9Frame
end Erdos934Subcubic

namespace Erdos934Subcubic
open SimpleGraph Finset
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace Cycle9Frame
namespace NineSpokeThreeContext
variable {G : SimpleGraph (Fin 32)} [DecidableRel G.Adj]
variable {T : Cycle9Frame G} {F : NineSpokeThreeContext T}
namespace NativeCoreContext
variable (K : NativeCoreContext F)
include K

theorem native_mandatory_row_partial (pp : List C9Loss4.Edge) (hs : pp.Sublist K.ppList)
    (e : C9Loss4.Edge) (he : e∈C9Collision.mandatory K.localFrame) :
    C9Collision.adjacency (C9Collision.placed 18 K.d pp).g e.1 e.2=true := by
  let es := F.nativeFullCoreEdges++pp.map (fun e=>(18+e.1,18+e.2))
  have hb : ∀ e∈es,e.1<32 ∧ e.2<32 ∧ e.1≠e.2 := by
    intro e he
    have hh := K.ppFull_bounds e (List.mem_append.mpr (by
      rcases List.mem_append.mp he with h|h
      · exact Or.inl h
      · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
        exact Or.inr (List.mem_map.mpr ⟨f,hs.subset hf,rfl⟩)))
    have hl := K.lengthEq
    change e.1<18+K.xs.length ∧ e.2<18+K.xs.length ∧ _ at hh
    omega
  have hm : e∈es :=
    List.mem_append.mpr (Or.inl he)
  have ht := (C9NineFourKey.addEdges_zero_row_iff es hb e.1 e.2).mpr
    ⟨_,hm,Or.inl rfl⟩
  change ((C9Loss4.addEdges K.g (pp.map (fun e=>(18+e.1,18+e.2)))).getD e.1 0).testBit e.2=true
  simpa [es,C9Loss4.addEdges,List.foldl_append] using ht

theorem native_partial_collision_cap (hd : ∀ v,(G.neighborFinset v).card=3)
    (pp : List C9Loss4.Edge) (hs : pp.Sublist K.ppList)
    (e : C9Loss4.Edge) (he : e∈C9Collision.mandatory K.localFrame) :
    C9Collision.edgeCollision (C9Collision.placed 18 K.d pp).g e=false := by
  have hcap : K.n≤32 := by change 18+K.xs.length≤32; have h := K.lengthEq; omega
  exact native_collision_of_partial G hd F.noFar _ K.n hcap K.lab
    (fun a ha b hb h=>K.lab_inj ha hb h)
    (fun a b h=>K.placed_partial_row pp hs a b h) (K.native_mandatory_row_partial pp hs e he)

theorem native_clean_partial (hd : ∀ v,(G.neighborFinset v).card=3)
    (pp : List C9Loss4.Edge) (hs : pp.Sublist K.ppList) :
    C9Collision.flagged (C9Collision.placed 18 K.d pp)=false := by
  apply C9Collision.bad_false_of_caps
  intro e he
  exact K.native_partial_collision_cap hd pp hs e
    (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl he))))))

theorem native_collision_trace (hd : ∀ v,(G.neighborFinset v).card=3) :
    C9Collision.CleanTrace (C9Collision.grow 18 K.d) C9Collision.flagged
      (C9Collision.start K.d) K.ppList (C9Collision.placed 18 K.d K.ppList) := by
  have h := C9Collision.cleanTrace_of_safe 18 K.d [] K.ppList K.ppGraph
    (by simpa using K.actual_pp_degree)
    (fun e he=>(K.ppList_bounds e he).2.2.ne)
    (fun pp hp=>K.native_clean_partial hd pp (by simpa using hp))
    (by
      change C9Loss4.safeEdges K.g K.ppPlaced=some K.ppGraph
      exact K.ppPlaced_safe)
  have hs : C9Collision.start K.d=C9Collision.placed 18 K.d [] := by rfl
  have hf : C9Collision.placed 18 K.d K.ppList=⟨[]++K.ppList,K.ppGraph⟩ := by rfl
  rw [hs,hf]
  exact h

theorem native_tree_false (hd : ∀ v,(G.neighborFinset v).card=3)
    (reqs : List C9Collision.ThreeReq) (c : C9Collision.ThreeRejectTree)
    (hv : reqs.all (C9Collision.threeReqValid K.localFrame)=true)
    (hc : C9Collision.checkThreeTree K.localFrame (C9NineThree.data K.localFrame) reqs c
      (C9Loss4.unorderedPairs (List.range (C9NineThree.P K.localFrame)))
       (C9Collision.start (C9NineThree.data K.localFrame))=true) : False := by
  have hdata : C9NineThree.data K.localFrame=K.d := rfl
  rw [hdata] at hc
  have hs : K.ppList.Sublist (C9Loss4.unorderedPairs (List.range (C9NineThree.P K.localFrame))) :=
    K.pp_unweighted_sublist
  have hloc : C9Collision.asPPData (C9NineThree.P K.localFrame) 18 K.d
      (C9Collision.placed 18 K.d K.ppList)=K.localPPData := rfl
  have hf : C9NineThree.finalOK K.localFrame K.d
      (C9Collision.asPPData (C9NineThree.P K.localFrame) 18 K.d
        (C9Collision.placed 18 K.d K.ppList))=true := by rw [hloc]; exact K.actual_finalOK
  have hm : ∀ r∈reqs,C9Collision.threeReqMet K.localFrame K.ppList r=true :=
    fun r hr=>K.valid_demand_clause_met r (List.all_eq_true.mp hv r hr)
  have ht := K.native_collision_trace hd
  exact C9Collision.rejectThreeTree_sound K.localFrame K.d reqs K.ppList
    (fun pp hp e he=>K.native_partial_collision_cap hd pp hp e he) hm hf c
    (pre:=[]) hs (by simp) ht hc


end NativeCoreContext
end NineSpokeThreeContext
end Cycle9Frame
end Erdos934Subcubic
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.base_bounds_zero
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.base_actual_zero
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.row_to_parent
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.parentTouches_of_row
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.demand_walk_crosses
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.valid_demand_clause_met
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.bool_not_true_false_aux
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.native_mandatory_row_partial
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.native_partial_collision_cap
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.native_clean_partial
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.native_collision_trace
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.native_tree_false
