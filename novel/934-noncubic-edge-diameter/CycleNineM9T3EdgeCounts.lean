/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Exact PP/BB edge cardinal equality from native degree incidence census.
No claim that a particular BB shape is realizable. -/
import CycleNineM9T3Blank
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option linter.unusedSectionVars false
set_option maxHeartbeats 8000000

theorem indexed_sum_eq934 {A : Type*} (xs : List A) (f : A→Nat) (g : Nat→Nat)
    (h : ∀ (u : Nat) (hu : u<xs.length),f (xs.get ⟨u,hu⟩)=g u) :
    (xs.map f).sum=((List.range xs.length).map g).sum := by
  induction xs generalizing g with
  | nil => simp
  | cons x xs ih =>
    have h0 : f x=g 0 := h 0 (by simp)
    have ht : ∀ (u : Nat) (hu : u<xs.length),f (xs.get ⟨u,hu⟩)=g (u+1) := by
      intro u hu
      exact h (u+1) (by simpa using Nat.succ_lt_succ hu)
    have hs := ih (fun u=>g (u+1)) ht
    simp only [List.length_cons,List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map]
    exact congrArg₂ Nat.add h0 hs

theorem sum_neighbours_length934 (n : Nat) (es : List C9Loss4.Edge)
    (h : ∀ e∈es,e.1<e.2∧e.2<n) :
    (∑ u∈Finset.range n,(C9Loss4.neighbours es u).length)=2*es.length := by
  induction es with
  | nil => simp [C9Loss4.neighbours]
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    have hh := h (a,b) (by simp)
    have ha : a<n := lt_trans hh.1 hh.2
    have hb := hh.2
    have htail := ih (fun e he=>h e (List.mem_cons_of_mem _ he))
    have he : ∀ u∈Finset.range n,
        (C9Loss4.neighbours ((a,b)::es) u).length =
          (if u=a then 1 else 0)+(if u=b then 1 else 0)+(C9Loss4.neighbours es u).length := by
      intro u _
      change ((if a==u then [b] else if b==u then [a] else [])++C9Loss4.neighbours es u).length=_
      by_cases h1 : u=a <;> by_cases h2 : u=b
      · omega
      · subst u
        simp [h2,Nat.add_comm]
      · subst u
        simp [h1,Ne.symm h1,Nat.add_comm]
      · simp [h1,h2,Ne.symm h1,Ne.symm h2]
    rw [sum_congr rfl he,sum_add_distrib,sum_add_distrib,htail]
    have hA : (∑ u∈Finset.range n,if u=a then (1:Nat) else 0)=1 := by simp [ha]
    have hB : (∑ u∈Finset.range n,if u=b then (1:Nat) else 0)=1 := by simp [hb]
    rw [hA,hB]
    simp <;> omega

namespace Cycle9Frame
namespace NineSpokeThreeContext
namespace NativeCoreContext
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {T : Cycle9Frame G} {F : NineSpokeThreeContext T}
variable (K : NativeCoreContext F)
include K

theorem actual_PP_sum : (∑ z∈T.L9s,T.dL1 z)=2*K.ppList.length := by
  have hEq := indexed_sum_eq934 K.xs T.dL1
    (fun u=>(C9Loss4.neighbours K.ppList u).length)
    (fun u hu=>by rw [K.ppNbr_card hu,K.lab_positive hu])
  rw [←List.sum_toFinset _ K.nodup,K.image] at hEq
  have hx := sum_neighbours_length934 K.xs.length K.ppList (fun e he=>by
    have h := K.ppList_bounds e he
    exact ⟨h.2.2,h.2.1⟩)
  have hr : (List.range K.xs.length).toFinset=Finset.range K.xs.length := by ext u; simp
  rw [←List.sum_toFinset _ List.nodup_range,hr] at hEq
  exact hEq.trans hx

theorem actual_BB_sum : (∑ z∈T.Z9s,T.dZ1 z)=2*K.bbList.length := by
  have hEq := indexed_sum_eq934 (blanks T) T.dZ1
    (fun u=>(C9Loss4.neighbours K.bbList u).length)
    (fun u hu=>by
      have hb : u<C9NineThree.Z K.localFrame := by rw [K.Z_eq,←blanks_length];exact hu
      rw [K.bbNbr_card hb,K.blankLab_get hb])
  rw [←List.sum_toFinset _ blanks_nodup,blanks_image] at hEq
  have hlen : (blanks T).length=C9NineThree.Z K.localFrame := by rw [blanks_length,K.Z_eq]
  have hx := sum_neighbours_length934 (blanks T).length K.bbList (fun e he=>by
    have h := (K.bbList_mem e).mp he
    rw [hlen]
    exact ⟨h.1,h.2.1⟩)
  have hr : (List.range (blanks T).length).toFinset=Finset.range (blanks T).length := by ext u; simp
  rw [←List.sum_toFinset _ List.nodup_range,hr] at hEq
  exact hEq.trans hx

theorem actual_PP_BB_card_relation :
    K.ppList.length+3*T.parentExcess9=K.bbList.length+9 := by
  have h := F.degree_relation
  rw [K.actual_PP_sum,K.actual_BB_sum] at h
  omega

theorem actual_BB_length :
    K.bbList.length=K.ppList.length+3*(C9NineThree.Z K.localFrame-2)-9 := by
  have h := K.actual_PP_BB_card_relation
  rw [K.Z_eq,F.cards.2.2]
  omega

theorem actual_BB_nonnegative :
    9≤K.ppList.length+3*(C9NineThree.Z K.localFrame-2) := by
  have h := K.actual_PP_BB_card_relation
  rw [K.Z_eq,F.cards.2.2]
  omega

end NativeCoreContext
end NineSpokeThreeContext
end Cycle9Frame
end Erdos934Subcubic
#print axioms Erdos934Subcubic.indexed_sum_eq934
#print axioms Erdos934Subcubic.sum_neighbours_length934
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.actual_PP_sum
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.actual_BB_sum
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.actual_PP_BB_card_relation
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.actual_BB_length
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.actual_BB_nonnegative
