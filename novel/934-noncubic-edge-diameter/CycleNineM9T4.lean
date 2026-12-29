/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Nine spokes and four direct edges: exact finite census and tariff bounds.
The existing twoParent8 finset definition is graph-generic despite its name.
-/
import CycleNineM8T2

namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace Cycle9Frame
variable (T : Cycle9Frame G)

structure NineSpokeFourContext where
  cubic : CubicOnSupport G
  girth : GirthSix G
  edges : G.edgeFinset.card=48
  noFar : ¬HasFarEdges G 4
  spokes : T.X9s.card=9
  direct : (∑ x∈T.X9s,degIn G T.X9s x)=8

namespace NineSpokeFourContext
variable {T} (F : NineSpokeFourContext T)
include F

theorem slack :
    2*(∑ z∈T.O9s,T.qR1 z*T.massR1 z)+
      8*(∑ z∈T.O9s,(T.qR1 z-1)*T.lR1 z)≤32 := by
  have h := T.outer9_full_slack F.cubic F.girth F.edges F.noFar
  rw [F.spokes,F.direct] at h
  change 390+17*8+2*(∑ z∈T.O9s,T.qR1 z*T.massR1 z)+
      8*(∑ z∈T.O9s,(T.qR1 z-1)*T.lR1 z)≤62*9 at h
  omega

theorem qcap {z : V} (hz : z∈T.O9s) : T.qR1 z≤2 := by
  have hs := F.slack
  by_contra! h
  have he := T.triple_parent_loss9 z (by change 3≤T.qR1 z; omega)
  have hle := single_le_sum (f:=fun y=> (T.qR1 y-1)*T.lR1 y)
    (fun _ _=>Nat.zero_le _) hz
  change 6≤(T.qR1 z-1)*T.lR1 z at he
  omega

theorem loss_ge_two_per_shared :
    2*T.twoParent8.card ≤ ∑ z∈T.O9s,(T.qR1 z-1)*T.lR1 z := by
  classical
  have hloc : ∀ z∈T.O9s,(if T.qR1 z=2 then 2 else 0)≤(T.qR1 z-1)*T.lR1 z := by
    intro z hz
    by_cases h : T.qR1 z=2
    · rw [ite_eq_left h]
      exact T.multi_parent_loss9 z (by change 2≤T.qR1 z; omega)
    · rw [ite_eq_right h]
      exact Nat.zero_le _
  have hsum := sum_le_sum hloc
  rw [←sum_filter,sum_const,nsmul_eq_mul] at hsum
  change T.twoParent8.card*2≤_ at hsum
  omega

theorem cost_and_count :
    T.twoParent8.card≤2 ∧
    (∑ z∈T.O9s,T.qR1 z*T.massR1 z)+8*T.twoParent8.card≤16 := by
  have h := F.slack
  have h' := F.loss_ge_two_per_shared
  omega

theorem totals :
    (∑ z∈T.O9s,T.lR1 z)=10 ∧ (∑ z∈T.O9s,T.qR1 z)=10 := by
  have hl := T.raw_budget_exact9 F.cubic F.girth
  have hq := T.outside_spoke_degree_total9 F.cubic F.girth
  rw [F.spokes,F.direct] at hl hq
  change (∑ z∈T.O9s,T.lR1 z)+8=2*9 at hl
  change (∑ z∈T.O9s,T.qR1 z)+8+9=3*9 at hq
  exact ⟨by omega,by omega⟩

theorem cards :
    T.O9s.card=14 ∧ T.L9s.card+T.twoParent8.card=10 ∧
      T.Z9s.card=4+T.twoParent8.card := by
  classical
  let A := T.O9s.filter fun z=>T.qR1 z=1
  let B := T.twoParent8
  have hO := T.O9_card F.cubic F.girth F.edges
  rw [F.spokes] at hO
  have hpart : A∪B=T.L9s := by
    ext z
    simp only [A,B,twoParent8,L9s,mem_union,mem_filter]
    constructor
    · rintro (⟨ho,hq⟩|⟨ho,hq⟩)
      · exact ⟨ho,by change 0<T.qR1 z; omega⟩
      · exact ⟨ho,by change 0<T.qR1 z; omega⟩
    · rintro ⟨ho,hq⟩
      change 0<T.qR1 z at hq
      have hcap := F.qcap ho
      have he : T.qR1 z=1 ∨ T.qR1 z=2 := by omega
      rcases he with h|h
      · exact Or.inl ⟨ho,h⟩
      · exact Or.inr ⟨ho,h⟩
  have hdis : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    have h1 : T.qR1 z=1 := (mem_filter.mp hz).2
    have h2 : T.qR1 z=2 := (mem_filter.mp hz').2
    omega
  have hcard : A.card+B.card=T.L9s.card := by rw [←card_union_of_disjoint hdis,hpart]
  have hsumE := sum_filter_le_of_zero T.O9s T.qR1 (fun z=>0<T.qR1 z)
    (fun _ _ h=>by omega)
  change (∑ z∈T.O9s,T.qR1 z)=∑ z∈T.L9s,T.qR1 z at hsumE
  rw [←hpart,sum_union hdis] at hsumE
  have hA : (∑ z∈A,T.qR1 z)=A.card := by
    have he : ∀ z∈A,T.qR1 z=(1:ℕ) := fun z hz => (mem_filter.mp hz).2
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul,mul_one]; rfl
  have hB : (∑ z∈B,T.qR1 z)=2*B.card := by
    have he : ∀ z∈B,T.qR1 z=(2:ℕ) := fun z hz => (mem_filter.mp hz).2
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul,Nat.mul_comm]; rfl
  rw [hA,hB,F.totals.2] at hsumE
  have hZ := T.Z9L9_card
  change T.O9s.card=14 ∧ T.L9s.card+B.card=10 ∧ T.Z9s.card=4+B.card
  omega

theorem qd3 {z : V} (hz : z∈T.O9s) : T.qR1 z+T.dR1 z=3 := by
  have h := T.active_degree_partition9 F.cubic F.girth (mem_sdiff.mp hz).1
  rw [T.outside_no_cycle9 hz,zero_add] at h
  exact h

theorem degree_relation :
    (∑ z∈T.L9s,T.dL1 z)+6*T.twoParent8.card =
      (∑ z∈T.Z9s,T.dZ1 z)+8 := by
  classical
  have hq := sum_filter_le_of_zero T.O9s T.qR1 (fun z=>0<T.qR1 z)
    (fun _ _ h=>by omega)
  change (∑ z∈T.O9s,T.qR1 z)=∑ z∈T.L9s,T.qR1 z at hq
  rw [F.totals.2] at hq
  have hL : (∑ z∈T.L9s,(T.qR1 z+T.dR1 z))=∑ z∈T.L9s,(3:ℕ) :=
    sum_congr rfl (fun z hz=> F.qd3 (T.L_outer_R1 hz))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hL
  change (∑ z∈T.L9s,T.qR1 z)+(∑ z∈T.L9s,T.dR1 z)=T.L9s.card*3 at hL
  have hZ : (∑ z∈T.Z9s,T.dR1 z)=3*T.Z9s.card := by
    have hloc : ∀ z∈T.Z9s,T.dR1 z=3 := by
      intro z hz
      have hd := F.qd3 (T.Z_outer_R1 hz)
      rw [T.Z_q0_R1 hz,zero_add] at hd
      exact hd
    rw [sum_congr rfl hloc,sum_const,nsmul_eq_mul,Nat.mul_comm]; rfl
  have hLsplit : (∑ z∈T.L9s,T.dL1 z)+(∑ z∈T.L9s,T.dZ1 z)=∑ z∈T.L9s,T.dR1 z := by
    rw [←sum_add_distrib,sum_congr rfl (fun z _=>T.degLZ_R1 z)]
  have hZsplit : (∑ z∈T.Z9s,T.dL1 z)+(∑ z∈T.Z9s,T.dZ1 z)=∑ z∈T.Z9s,T.dR1 z := by
    rw [←sum_add_distrib,sum_congr rfl (fun z _=>T.degLZ_R1 z)]
  have hcross := degIn_symm G T.L9s T.Z9s
  change (∑ z∈T.L9s,T.dZ1 z)=∑ z∈T.Z9s,T.dL1 z at hcross
  obtain ⟨_,hLC,hZC⟩ := F.cards
  omega

/-- The raw label budget has no excess: each outside vertex has one label per parent. -/
theorem raw_eq_q {z : V} (hz : z∈T.O9s) : T.lR1 z=T.qR1 z := by
  have hsum : (∑ y∈T.O9s,(T.lR1 y-T.qR1 y))=0 := by
    have h : (∑ y∈T.O9s,(T.qR1 y+(T.lR1 y-T.qR1 y)))=∑ y∈T.O9s,T.lR1 y :=
      sum_congr rfl (fun y (_ : y∈T.O9s)=>
        Nat.add_sub_of_le (show T.qR1 y≤T.lR1 y from T.raw_label_ge_spokes9 y))
    rw [sum_add_distrib,F.totals.2,F.totals.1] at h
    omega
  have hle := single_le_sum (f:=fun y=>(T.lR1 y-T.qR1 y)) (fun _ _=>Nat.zero_le _) hz
  change T.lR1 z-T.qR1 z≤_ at hle
  have hlow : T.qR1 z≤T.lR1 z := T.raw_label_ge_spokes9 z
  omega

theorem shared_raw_two {z : V} (hz : z∈T.twoParent8) : T.lR1 z=2 := by
  have hq : T.qR1 z=2 := (mem_filter.mp hz).2
  have ho : z∈T.O9s := (mem_filter.mp hz).1
  exact (F.raw_eq_q ho).trans hq

end NineSpokeFourContext
#print axioms NineSpokeFourContext.slack
#print axioms NineSpokeFourContext.qcap
#print axioms NineSpokeFourContext.loss_ge_two_per_shared
#print axioms NineSpokeFourContext.cost_and_count
#print axioms NineSpokeFourContext.totals
#print axioms NineSpokeFourContext.cards
#print axioms NineSpokeFourContext.qd3
#print axioms NineSpokeFourContext.degree_relation
#print axioms NineSpokeFourContext.raw_eq_q
#print axioms NineSpokeFourContext.shared_raw_two
end Cycle9Frame
end Erdos934Subcubic
