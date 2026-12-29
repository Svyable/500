/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Nine distinct spokes and exactly three direct spoke edges. Actual native
degree census, including possible three-parent outer vertices. -/
import CycleNineM8T2
import CycleNineM9Direct
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace Cycle9Frame
variable (T : Cycle9Frame G)
structure NineSpokeThreeContext where
  cubic : CubicOnSupport G
  girth : GirthSix G
  edges : G.edgeFinset.card=48
  noFar : ¬HasFarEdges G 4
  spokes : T.X9s.card=9
  direct : (∑ x∈T.X9s,degIn G T.X9s x)=6

/-- Excess incidences from shared parents. A triple contributes two. -/
def parentExcess9 (T : Cycle9Frame G) : Nat :=
  ∑ z∈T.O9s,(T.qR1 z-1)

namespace NineSpokeThreeContext
variable {T} (F : NineSpokeThreeContext T)
include F

theorem directContext : NineSpokeDirectContext T 3 :=
  ⟨F.cubic,F.girth,F.edges,F.noFar,F.spokes,F.direct⟩

theorem slack :
    2*(∑ z∈T.O9s,T.qR1 z*T.massR1 z)+
      8*(∑ z∈T.O9s,(T.qR1 z-1)*T.lR1 z)≤66 := by
  have h := T.outer9_full_slack F.cubic F.girth F.edges F.noFar
  rw [F.spokes,F.direct] at h
  change 390+17*6+2*(∑ z∈T.O9s,T.qR1 z*T.massR1 z)+
      8*(∑ z∈T.O9s,(T.qR1 z-1)*T.lR1 z)≤62*9 at h
  omega

theorem totals :
    (∑ z∈T.O9s,T.lR1 z)=12 ∧ (∑ z∈T.O9s,T.qR1 z)=12 := by
  have hl := T.raw_budget_exact9 F.cubic F.girth
  have hq := T.outside_spoke_degree_total9 F.cubic F.girth
  rw [F.spokes,F.direct] at hl hq
  change (∑ z∈T.O9s,T.lR1 z)+6=2*9 at hl
  change (∑ z∈T.O9s,T.qR1 z)+6+9=3*9 at hq
  exact ⟨by omega,by omega⟩


theorem qd3 {z : V} (hz : z∈T.O9s) : T.qR1 z+T.dR1 z=3 := by
  have h := T.active_degree_partition9 F.cubic F.girth (mem_sdiff.mp hz).1
  rw [T.outside_no_cycle9 hz,zero_add] at h
  exact h


theorem qcap {z : V} (hz : z∈T.O9s) : T.qR1 z≤3 := by
  have h := F.qd3 hz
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


theorem cost_bound :
    (∑ z∈T.O9s,T.qR1 z*T.massR1 z)+4*(∑ z∈T.O9s,(T.qR1 z-1)*T.lR1 z)≤33 := by
  have h := F.slack
  omega

theorem excess_le_four : T.parentExcess9≤4 := by
  have hb : ∀ z∈T.O9s, 2*(T.qR1 z-1)≤(T.qR1 z-1)*T.lR1 z := by
    intro z hz
    by_cases h : T.qR1 z≤1
    · have h0 : T.qR1 z-1=0 := by omega
      simp [h0]
    · rw [F.raw_eq_q hz, Nat.mul_comm 2]
      exact Nat.mul_le_mul_left _ (by omega)
  have hs := sum_le_sum hb
  rw [←Finset.mul_sum] at hs
  change 2*T.parentExcess9≤_ at hs
  have hsl := F.slack
  omega

theorem cards :
    T.O9s.card=14 ∧ T.L9s.card+T.parentExcess9=12 ∧
      T.Z9s.card=2+T.parentExcess9 := by
  classical
  have hO := T.O9_card F.cubic F.girth F.edges
  rw [F.spokes] at hO
  have hq := sum_filter_le_of_zero T.O9s T.qR1 (fun z=>0<T.qR1 z)
    (fun _ _ h=>by omega)
  change (∑ z∈T.O9s,T.qR1 z)=∑ z∈T.L9s,T.qR1 z at hq
  have he := sum_filter_le_of_zero T.O9s (fun z=>T.qR1 z-1)
    (fun z=>0<T.qR1 z) (fun _ _ h=>by omega)
  change T.parentExcess9=∑ z∈T.L9s,(T.qR1 z-1) at he
  have hsum : (∑ z∈T.L9s,(1+(T.qR1 z-1)))=∑ z∈T.L9s,T.qR1 z := by
    apply sum_congr rfl
    intro z hz
    have hz' : 0<T.qR1 z := (mem_filter.mp hz).2
    omega
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,←he,←hq,F.totals.2] at hsum
  change T.L9s.card+T.parentExcess9=12 at hsum
  have hZ := T.Z9L9_card
  omega

theorem degree_relation :
    (∑ z∈T.L9s,T.dL1 z)+6*T.parentExcess9 =
      (∑ z∈T.Z9s,T.dZ1 z)+18 := by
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


end NineSpokeThreeContext
#print axioms NineSpokeThreeContext.directContext
#print axioms NineSpokeThreeContext.slack
#print axioms NineSpokeThreeContext.totals
#print axioms NineSpokeThreeContext.qd3
#print axioms NineSpokeThreeContext.qcap
#print axioms NineSpokeThreeContext.raw_eq_q
#print axioms NineSpokeThreeContext.cost_bound
#print axioms NineSpokeThreeContext.excess_le_four
#print axioms NineSpokeThreeContext.cards
#print axioms NineSpokeThreeContext.degree_relation
end Cycle9Frame
end Erdos934Subcubic
