/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Every valid mandatory base-edge demand needs an actual PP link.
No weighted budget or PP tariff appears in this transport.
-/
import CycleNineM9T4LocalCross
import CycleNineM9T4Zero46
import C9CollisionDemandTree
namespace Erdos934Subcubic
open SimpleGraph Finset
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace Cycle9Frame
namespace NineSpokeFourContext
namespace NativeCoreContext
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {T : Cycle9Frame G} {F : NineSpokeFourContext T}
variable (K : NativeCoreContext F)
include K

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
    · have hb := C9NineFourKey.positiveEdges_shape _ _ F.native_shared_guard _ he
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
    C9NineFour.parentTouches K.localFrame u a=true := by
  obtain ⟨v,hv,he⟩ := K.row_to_parent hxb hu h
  unfold C9NineFour.parentTouches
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
    ∃ e∈K.ppList,C9NineFour.crossesDemand K.localFrame a b e=true := by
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
      simp [C9NineFour.crossesDemand,htu,htv]
    · refine ⟨(v,u),(K.ppList_mem _).mpr ⟨h,by omega,ha.symm⟩,?_⟩
      simp [C9NineFour.crossesDemand,htu,htv]


theorem valid_demand_clause_met (r : C9Collision.Req)
    (hr : C9Collision.reqValid K.localFrame r=true) :
    C9Collision.reqMet K.localFrame K.ppList r=true := by
  have h : ((C9NineFour.baseEdges K.localFrame).contains r.1=true) ∧
      ((C9NineFour.baseEdges K.localFrame).contains r.2=true) ∧ C9NineFour.coreFar K.g r.1 r.2=true := by
    have hg : (C9NineFour.data K.localFrame).g=K.g := rfl
    simpa [C9Collision.reqValid,C9NineFour.demandValid,and_assoc,hg] using hr
  let a := r.1
  let b := r.2
  have ha : a∈C9NineFour.baseEdges K.localFrame := List.contains_iff_mem.mp h.1
  have hb : b∈C9NineFour.baseEdges K.localFrame := List.contains_iff_mem.mp h.2.1
  have hfar : C9NineFour.coreFar K.g a b=true := h.2.2
  have hab := K.base_bounds_zero a ha
  have hbb := K.base_bounds_zero b hb
  obtain ⟨x,hx,y,hy,p,hp⟩ := near_edges G F.noFar
    (K.base_actual_zero a ha) (K.base_actual_zero b hb)
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
  have hex : ∃ e∈K.ppList,C9NineFour.crossesDemand K.localFrame a b e=true := by
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · apply K.demand_walk_crosses a b (Or.inl rfl) (Or.inl rfl) hab.1 hbb.1 p (by omega)
      apply bool_not_true_false_aux
      simp only [C9NineFour.coreFar,Bool.and_eq_true] at hfar
      tauto
    · apply K.demand_walk_crosses a b (Or.inl rfl) (Or.inr rfl) hab.1 hbb.2.1 p (by omega)
      apply bool_not_true_false_aux
      simp only [C9NineFour.coreFar,Bool.and_eq_true] at hfar
      tauto
    · apply K.demand_walk_crosses a b (Or.inr rfl) (Or.inl rfl) hab.2.1 hbb.1 p (by omega)
      apply bool_not_true_false_aux
      simp only [C9NineFour.coreFar,Bool.and_eq_true] at hfar
      tauto
    · apply K.demand_walk_crosses a b (Or.inr rfl) (Or.inr rfl) hab.2.1 hbb.2.1 p (by omega)
      apply bool_not_true_false_aux
      simp only [C9NineFour.coreFar,Bool.and_eq_true] at hfar
      tauto
  exact List.any_eq_true.mpr hex

end NativeCoreContext
end NineSpokeFourContext
end Cycle9Frame
end Erdos934Subcubic

#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.row_to_parent
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.parentTouches_of_row
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.demand_walk_crosses
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.valid_demand_clause_met

#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.bool_not_true_false_aux
