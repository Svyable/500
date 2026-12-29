/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Direct native Q=0 exclusion of 46 actual r=2 demand frames.
No PP list enumeration, cost sorting, or blank coordinates.
-/
import CycleNineM9T4Tariff
import C9NineFourEmptyDemand
namespace Erdos934Subcubic
open Finset SimpleGraph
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

noncomputable def zeroBudgetFrame (_K : NativeCoreContext F) : C9NineFour.Frame :=
  ⟨sortedNumericList T,F.sortedShared⟩

theorem no_PP_two_shared (hr : T.twoParent8.card=2) {u v : Nat}
    (hu : u<K.xs.length) (hv : v<K.xs.length)
    (h : G.Adj (K.lab (18+u)) (K.lab (18+v))) : False := by
  let a := K.lab (18+u)
  let b := K.lab (18+v)
  have haL : a∈T.L9s := K.positive_vertex_mem hu
  have hbL : b∈T.L9s := K.positive_vertex_mem hv
  have haO := T.L_outer_R1 haL
  have hbO := T.L_outer_R1 hbL
  have hqa : 0<T.qR1 a := T.L_qpos_R1 haL
  have hlb : 0<T.lR1 b := by rw [F.raw_eq_q hbO]; exact T.L_qpos_R1 hbL
  have hm : b∈G.neighborFinset a∩T.O9s := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h,hbO⟩
  have hmass := single_le_sum (f:=fun z=>T.lR1 z) (fun _ _=>Nat.zero_le _) hm
  change T.lR1 b≤T.massR1 a at hmass
  have hpos : 0<T.qR1 a*T.massR1 a := Nat.mul_pos hqa (lt_of_lt_of_le hlb hmass)
  have hsum := single_le_sum (f:=fun z=>T.qR1 z*T.massR1 z) (fun _ _=>Nat.zero_le _) haO
  have hcap := F.cost_and_count.2
  omega

theorem near_core_of_two_shared (hr : T.twoParent8.card=2) {a b : Nat}
    (ha : a<18) (hb : b<18) (p : G.Walk (K.lab a) (K.lab b)) (hp : p.length≤3) :
    C9Loss4.near K.g a b 3=true := by
  rcases K.rowWithin_three_core_cases p hp a b ha hb rfl rfl with h|⟨u,hu,v,hv,h,_,_⟩
  · exact C9Loss4.near_complete _ _ _ _ h
  · exact False.elim (K.no_PP_two_shared hr hu hv h)

theorem base_bounds_zero (e : C9Loss4.Edge) (he : e∈C9NineFour.baseEdges K.zeroBudgetFrame) :
    e.1<18 ∧ e.2<18 ∧ e.1≠e.2 := by
  have hp : (baseEdges++sortedCoords T).Perm (coreEdges (T:=T)) :=
    F.sortedCoords_perm.append_left baseEdges
  exact F.coreEdges_bounds e (hp.mem_iff.mp he)

theorem base_actual_zero (e : C9Loss4.Edge) (he : e∈C9NineFour.baseEdges K.zeroBudgetFrame) :
    G.Adj (K.lab e.1) (K.lab e.2) :=
  F.native_core_actual K.xs K.masks e (List.mem_append.mpr (Or.inl he))

theorem no_valid_demand_two_shared (hr : T.twoParent8.card=2) (r : C9NineFour.Demand)
    (hv : C9NineFour.demandValid K.zeroBudgetFrame r=true) : False := by
  let a := r.1.1
  let b := r.1.2
  have h : (C9NineFour.baseEdges K.zeroBudgetFrame).contains a=true ∧
      (C9NineFour.baseEdges K.zeroBudgetFrame).contains b=true ∧ C9NineFour.coreFar K.g a b=true := by
    have hg : (C9NineFour.data K.zeroBudgetFrame).g=K.g := by rfl
    simpa [C9NineFour.demandValid,and_assoc,hg] using hv
  have ha := List.contains_iff_mem.mp h.1
  have hb := List.contains_iff_mem.mp h.2.1
  have hab := K.base_bounds_zero a ha
  have hbb := K.base_bounds_zero b hb
  have hfar := h.2.2
  simp only [C9NineFour.coreFar,Bool.and_eq_true] at hfar
  obtain ⟨x,hx,y,hy,p,hp⟩ := near_edges G F.noFar
    (K.base_actual_zero a ha) (K.base_actual_zero b hb)
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · have hnear := K.near_core_of_two_shared hr hab.1 hbb.1 p (by omega)
    simp [hnear] at hfar
  · have hnear := K.near_core_of_two_shared hr hab.1 hbb.2.1 p (by omega)
    simp [hnear] at hfar
  · have hnear := K.near_core_of_two_shared hr hab.2.1 hbb.1 p (by omega)
    simp [hnear] at hfar
  · have hnear := K.near_core_of_two_shared hr hab.2.1 hbb.2.1 p (by omega)
    simp [hnear] at hfar

theorem no_nonempty_valid_demands_zeroBudget (rs : List C9NineFour.Demand)
    (hne : rs≠[]) (hv : rs.all (C9NineFour.demandValid K.zeroBudgetFrame)=true)
    (hbudget : C9NineFour.budget K.zeroBudgetFrame=0) : False := by
  have hlen : K.zeroBudgetFrame.shared.length=T.twoParent8.card := F.shared_sorted_length
  have hcap := F.cost_and_count.1
  change 16-8*K.zeroBudgetFrame.shared.length=0 at hbudget
  have hr : T.twoParent8.card=2 := by omega
  cases rs with
  | nil => exact hne rfl
  | cons r rs =>
    exact K.no_valid_demand_two_shared hr r (List.all_eq_true.mp hv r (by simp))

theorem native_zero_case_excluded (f : C9NineFour.Frame) (rs : List C9NineFour.Demand)
    (hne : rs≠[]) (hv : rs.all (C9NineFour.demandValid f)=true)
    (hb : C9NineFour.budget f=0) (hf : K.zeroBudgetFrame=f) : False :=
  K.no_nonempty_valid_demands_zeroBudget rs hne (by rw [hf]; exact hv) (by rw [hf]; exact hb)

def zeroDemandExcludedFrames : List C9NineFour.Frame := [C9NineFour.f0,C9NineFour.f3,C9NineFour.f7,C9NineFour.f9,C9NineFour.f10,C9NineFour.f12,C9NineFour.f16,C9NineFour.f18,C9NineFour.f19,C9NineFour.f20,C9NineFour.f22,C9NineFour.f24,C9NineFour.f25,C9NineFour.f26,C9NineFour.f27,C9NineFour.f28,C9NineFour.f29,C9NineFour.f31,C9NineFour.f32,C9NineFour.f34,C9NineFour.f35,C9NineFour.f37,C9NineFour.f39,C9NineFour.f40,C9NineFour.f44,C9NineFour.f45,C9NineFour.f47,C9NineFour.f48,C9NineFour.f49,C9NineFour.f50,C9NineFour.f51,C9NineFour.f52,C9NineFour.f54,C9NineFour.f55,C9NineFour.f57,C9NineFour.f58,C9NineFour.f60,C9NineFour.f61,C9NineFour.f63,C9NineFour.f64,C9NineFour.f65,C9NineFour.f66,C9NineFour.f67,C9NineFour.f68,C9NineFour.f70,C9NineFour.f72]

theorem actual_zero_demand_excluded46 (h : K.zeroBudgetFrame∈zeroDemandExcludedFrames) : False := by
  simp only [zeroDemandExcludedFrames,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact K.native_zero_case_excluded C9NineFour.f0 C9NineFour.requests0 (by decide +kernel) C9NineFour.requests0_valid (by decide +kernel) h
  · exact K.native_zero_case_excluded C9NineFour.f3 C9NineFour.requests3 (by decide +kernel) C9NineFour.requests3_valid (by decide +kernel) h
  · exact K.native_zero_case_excluded C9NineFour.f7 C9NineFour.requests7 (by decide +kernel) C9NineFour.requests7_valid (by decide +kernel) h
  · exact K.native_zero_case_excluded C9NineFour.f9 C9NineFour.requests9 (by decide +kernel) C9NineFour.requests9_valid (by decide +kernel) h
  · exact K.native_zero_case_excluded C9NineFour.f10 C9NineFour.requests10 (by decide +kernel) C9NineFour.requests10_valid (by decide +kernel) h
  · exact K.native_zero_case_excluded C9NineFour.f12 C9NineFour.requests12 (by decide +kernel) C9NineFour.requests12_valid (by decide +kernel) h
  · exact K.native_zero_case_excluded C9NineFour.f16 C9NineFour.requests16 (by decide +kernel) C9NineFour.requests16_valid (by decide +kernel) h
  · exact K.native_zero_case_excluded C9NineFour.f18 C9NineFour.requests18 (by decide +kernel) C9NineFour.requests18_valid (by decide +kernel) h
  · exact K.native_zero_case_excluded C9NineFour.f19 C9NineFour.requests19 (by decide +kernel) C9NineFour.requests19_valid (by decide +kernel) h
  · exact K.native_zero_case_excluded C9NineFour.f20 C9NineFour.requests20 (by decide +kernel) C9NineFour.requests20_valid (by decide +kernel) h
  · exact K.native_zero_case_excluded C9NineFour.f22 C9NineFour.requests22 (by decide +kernel) C9NineFour.requests22_valid (by decide +kernel) h
  · exact K.native_zero_case_excluded C9NineFour.f24 C9NineFour.requests24 (by decide +kernel) C9NineFour.requests24_valid (by decide +kernel) h
  · exact K.native_zero_case_excluded C9NineFour.f25 C9NineFour.requests25 (by decide +kernel) C9NineFour.requests25_valid (by decide +kernel) h
  · exact K.native_zero_case_excluded C9NineFour.f26 C9NineFour.requests26 (by decide +kernel) C9NineFour.requests26_valid (by decide +kernel) h
  · exact K.native_zero_case_excluded C9NineFour.f27 C9NineFour.requests27 (by decide +kernel) C9NineFour.requests27_valid (by decide +kernel) h
  · exact K.native_zero_case_excluded C9NineFour.f28 C9NineFour.requests28 (by decide +kernel) C9NineFour.requests28_valid (by decide +kernel) h
  · exact K.native_zero_case_excluded C9NineFour.f29 C9NineFour.requests29 (by decide +kernel) C9NineFour.requests29_valid (by decide +kernel) h
  · exact K.native_zero_case_excluded C9NineFour.f31 C9NineFour.requests31 (by decide +kernel) C9NineFour.requests31_valid (by decide +kernel) h
  · exact K.native_zero_case_excluded C9NineFour.f32 C9NineFour.requests32 (by decide +kernel) C9NineFour.requests32_valid (by decide +kernel) h
  · exact K.native_zero_case_excluded C9NineFour.f34 C9NineFour.requests34 (by decide +kernel) C9NineFour.requests34_valid (by decide +kernel) h
  · exact K.native_zero_case_excluded C9NineFour.f35 C9NineFour.requests35 (by decide +kernel) C9NineFour.requests35_valid (by decide +kernel) h
  · exact K.native_zero_case_excluded C9NineFour.f37 C9NineFour.requests37 (by decide +kernel) C9NineFour.requests37_valid (by decide +kernel) h
  · exact K.native_zero_case_excluded C9NineFour.f39 C9NineFour.requests39 (by decide +kernel) C9NineFour.requests39_valid (by decide +kernel) h
  · exact K.native_zero_case_excluded C9NineFour.f40 C9NineFour.requests40 (by decide +kernel) C9NineFour.requests40_valid (by decide +kernel) h
  · exact K.native_zero_case_excluded C9NineFour.f44 C9NineFour.requests44 (by decide +kernel) C9NineFour.requests44_valid (by decide +kernel) h
  · exact K.native_zero_case_excluded C9NineFour.f45 C9NineFour.requests45 (by decide +kernel) C9NineFour.requests45_valid (by decide +kernel) h
  · exact K.native_zero_case_excluded C9NineFour.f47 C9NineFour.requests47 (by decide +kernel) C9NineFour.requests47_valid (by decide +kernel) h
  · exact K.native_zero_case_excluded C9NineFour.f48 C9NineFour.requests48 (by decide +kernel) C9NineFour.requests48_valid (by decide +kernel) h
  · exact K.native_zero_case_excluded C9NineFour.f49 C9NineFour.requests49 (by decide +kernel) C9NineFour.requests49_valid (by decide +kernel) h
  · exact K.native_zero_case_excluded C9NineFour.f50 C9NineFour.requests50 (by decide +kernel) C9NineFour.requests50_valid (by decide +kernel) h
  · exact K.native_zero_case_excluded C9NineFour.f51 C9NineFour.requests51 (by decide +kernel) C9NineFour.requests51_valid (by decide +kernel) h
  · exact K.native_zero_case_excluded C9NineFour.f52 C9NineFour.requests52 (by decide +kernel) C9NineFour.requests52_valid (by decide +kernel) h
  · exact K.native_zero_case_excluded C9NineFour.f54 C9NineFour.requests54 (by decide +kernel) C9NineFour.requests54_valid (by decide +kernel) h
  · exact K.native_zero_case_excluded C9NineFour.f55 C9NineFour.requests55 (by decide +kernel) C9NineFour.requests55_valid (by decide +kernel) h
  · exact K.native_zero_case_excluded C9NineFour.f57 C9NineFour.requests57 (by decide +kernel) C9NineFour.requests57_valid (by decide +kernel) h
  · exact K.native_zero_case_excluded C9NineFour.f58 C9NineFour.requests58 (by decide +kernel) C9NineFour.requests58_valid (by decide +kernel) h
  · exact K.native_zero_case_excluded C9NineFour.f60 C9NineFour.requests60 (by decide +kernel) C9NineFour.requests60_valid (by decide +kernel) h
  · exact K.native_zero_case_excluded C9NineFour.f61 C9NineFour.requests61 (by decide +kernel) C9NineFour.requests61_valid (by decide +kernel) h
  · exact K.native_zero_case_excluded C9NineFour.f63 C9NineFour.requests63 (by decide +kernel) C9NineFour.requests63_valid (by decide +kernel) h
  · exact K.native_zero_case_excluded C9NineFour.f64 C9NineFour.requests64 (by decide +kernel) C9NineFour.requests64_valid (by decide +kernel) h
  · exact K.native_zero_case_excluded C9NineFour.f65 C9NineFour.requests65 (by decide +kernel) C9NineFour.requests65_valid (by decide +kernel) h
  · exact K.native_zero_case_excluded C9NineFour.f66 C9NineFour.requests66 (by decide +kernel) C9NineFour.requests66_valid (by decide +kernel) h
  · exact K.native_zero_case_excluded C9NineFour.f67 C9NineFour.requests67 (by decide +kernel) C9NineFour.requests67_valid (by decide +kernel) h
  · exact K.native_zero_case_excluded C9NineFour.f68 C9NineFour.requests68 (by decide +kernel) C9NineFour.requests68_valid (by decide +kernel) h
  · exact K.native_zero_case_excluded C9NineFour.f70 C9NineFour.requests70 (by decide +kernel) C9NineFour.requests70_valid (by decide +kernel) h
  · exact K.native_zero_case_excluded C9NineFour.f72 C9NineFour.requests72 (by decide +kernel) C9NineFour.requests72_valid (by decide +kernel) h

end NativeCoreContext
end NineSpokeFourContext
end Cycle9Frame
end Erdos934Subcubic

#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.no_PP_two_shared
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.near_core_of_two_shared
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.base_bounds_zero
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.base_actual_zero
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.no_valid_demand_two_shared
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.no_nonempty_valid_demands_zeroBudget
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.native_zero_case_excluded
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.actual_zero_demand_excluded46
