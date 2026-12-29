/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

An actual seven-spoke incidence contradiction when two shared
children consume five raw labels. All counts refer to the native graph.
-/
import CycleNineR2Contract
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A purely finite incidence ledger. With six cubic blank vertices,
at most four high-neighbor incidences leave at least two blanks
without high neighbors. At most two internal blank incidences force
at least four contacts with marked low children, contradicting their
two available incidences. -/
theorem blank_price_ledger9 (L Z H M : Finset V)
    (hZ : Z.card=6)
    (hH : (∑ z∈Z,degIn G H z)≤4)
    (hZint : (∑ z∈Z,degIn G Z z)≤2)
    (hM : (∑ z∈M,degIn G Z z)≤2)
    (hdegree : ∀ z∈Z, degIn G L z+degIn G Z z=3)
    (hneighbors : ∀ z∈Z,degIn G H z=0 →
      G.neighborFinset z∩L⊆M) : False := by
  classical
  let N := Z.filter fun z=>degIn G H z=0
  let B := Z\N
  have hNsub : N⊆Z := filter_subset _ _
  have hBsub : B⊆Z := sdiff_subset
  have hBcard : B.card+N.card=6 := by
    change (Z\N).card+N.card=6
    rw [card_sdiff_of_subset hNsub,hZ]
    have hh := card_le_card hNsub
    omega
  have hlo : ∀ z∈B,1≤degIn G H z := by
    intro z hz
    obtain ⟨hzZ,hzN⟩ := mem_sdiff.mp hz
    by_contra! hh
    exact hzN (mem_filter.mpr ⟨hzZ,by omega⟩)
  have hBsum : B.card≤∑ z∈B,degIn G H z := by
    simpa using sum_le_sum hlo
  have hBsum' : (∑ z∈B,degIn G H z)≤∑ z∈Z,degIn G H z :=
    sum_le_sum_of_subset_of_nonneg hBsub (fun _ _ _=>Nat.zero_le _)
  have hNcard : 2≤N.card := by omega
  have hloc : ∀ z∈N,3≤degIn G Z z+degIn G M z := by
    intro z hz
    have hsub : G.neighborFinset z∩L⊆G.neighborFinset z∩M := by
      intro x hx
      exact mem_inter.mpr ⟨(mem_inter.mp hx).1,
        hneighbors z (mem_filter.mp hz).1 (mem_filter.mp hz).2 hx⟩
    have hle := card_le_card hsub
    have hd := hdegree z (mem_filter.mp hz).1
    change degIn G L z≤degIn G M z at hle
    omega
  have hsum := sum_le_sum hloc
  simp only [sum_const,nsmul_eq_mul,sum_add_distrib] at hsum
  have hsum' : 3*N.card≤(∑ z∈N,degIn G Z z)+(∑ z∈N,degIn G M z) := by
    simpa [Nat.mul_comm] using hsum
  have hNz : (∑ z∈N,degIn G Z z)≤∑ z∈Z,degIn G Z z :=
    sum_le_sum_of_subset_of_nonneg hNsub (fun _ _ _=>Nat.zero_le _)
  have hNm : (∑ z∈N,degIn G M z)≤∑ z∈Z,degIn G M z :=
    sum_le_sum_of_subset_of_nonneg hNsub (fun _ _ _=>Nat.zero_le _)
  rw [degIn_symm G Z M] at hNm
  omega

/-- Arithmetic boundary controls, not a claim that these relaxed
incidence vectors are realized by a graph. -/
theorem blank_ledger_controls9 :
    (∀ n h k m : ℕ, n+h≥6→h≤4→k≤2→m≤2→3*n≤k+m→False) ∧
    ((2:ℕ)+4=6 ∧ 3*2≤2+4) ∧
    ((1:ℕ)+5=6 ∧ 3*1≤2+2) ∧
    ((2:ℕ)+4=6 ∧ 3*2≤4+2) := by
  constructor
  · intro n h k m h1 h2 h3 h4 h5
    omega
  · decide

namespace Cycle9Frame
variable (T : Cycle9Frame G)

def highR2 : Finset V := T.L9s.filter fun z=>2≤T.lR1 z

structure R2LossFiveContext where
  cubic : CubicOnSupport G
  girth : GirthSix G
  edges : G.edgeFinset.card=48
  noFar : ¬HasFarEdges G 4
  spokes : T.X9s.card=7
  lossFive : (∑ z∈T.O9s,(T.qR1 z-1)*T.lR1 z)=5

namespace R2LossFiveContext
variable {T} (F : T.R2LossFiveContext)
include F

theorem case_data : (∑ x∈T.X9s,degIn G T.X9s x)=0 ∧
    (T.O9s.filter fun z=>T.qR1 z=2).card=2 :=
  T.seven_spoke_only_r2_48 F.cubic F.girth F.edges F.noFar F.spokes

theorem qcap {z : V} (hz : z∈T.O9s) : T.qR1 z≤2 :=
  (T.seven_spoke_multiplicity9 F.cubic F.girth F.edges F.noFar F.spokes).2.1 z hz

theorem qd3 {z : V} (hz : z∈T.O9s) : T.qR1 z+T.dR1 z=3 := by
  have h := T.active_degree_partition9 F.cubic F.girth (mem_sdiff.mp hz).1
  rw [T.outside_no_cycle9 hz,zero_add] at h
  exact h

theorem raw_total : (∑ z∈T.O9s,T.lR1 z)=14 := by
  have h := T.raw_budget_exact9 F.cubic F.girth
  rw [F.case_data.1,F.spokes] at h
  omega

theorem q_total : (∑ z∈T.O9s,T.qR1 z)=12 := by
  have h := T.outside_spoke_degree_total9 F.cubic F.girth
  change (∑ z∈T.O9s,T.qR1 z)+(∑ x∈T.X9s,degIn G T.X9s x)+9=3*T.X9s.card at h
  rw [F.case_data.1,F.spokes] at h
  omega

theorem q_loss_total : (∑ z∈T.O9s,(T.qR1 z-1))=2 := by
  classical
  have hloc : ∀ z∈T.O9s,T.qR1 z-1=(if T.qR1 z=2 then 1 else 0) := by
    intro z hz
    have hq := F.qcap hz
    split <;> omega
  rw [sum_congr rfl hloc,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact F.case_data.2

theorem cards : T.Z9s.card=6 ∧ T.L9s.card=10 := by
  have h := T.seven_spoke_counts9 F.cubic F.girth F.edges F.noFar F.spokes
  have hZ := h.2.2
  rw [F.case_data.1,F.case_data.2] at hZ
  have hL := T.Z9L9_card
  have hO := h.1
  exact ⟨by omega,by omega⟩

/-- Weighted high-neighbor degree inequality, avoiding an
unnecessary combinatorial classification of raw singleton labels. -/
theorem high_degree_local {z : V} (hz : z∈T.O9s) :
    (if z∈T.highR2 then T.dR1 z else 0)+
      2*((T.qR1 z-1)*T.lR1 z)+2*T.qR1 z
      ≤2*T.lR1 z+5*(T.qR1 z-1) := by
  have hq := F.qcap hz
  have hd := F.qd3 hz
  have hl := T.raw_label_ge_spokes9 z
  change T.qR1 z≤T.lR1 z at hl
  by_cases h0 : T.qR1 z=0
  · have hl0 : T.lR1 z=0 := T.raw_label_zero_of_no_spoke9 h0
    have hn : z∉T.highR2 := by
      intro hh
      have hh' := (mem_filter.mp hh).2
      omega
    simp [hn,h0,hl0]
  · by_cases h1 : T.qR1 z=1
    · by_cases hH : 2≤T.lR1 z
      · have hzL : z∈T.L9s := mem_filter.mpr ⟨hz,by change 0<T.qR1 z; omega⟩
        have hzH : z∈T.highR2 := mem_filter.mpr ⟨hzL,hH⟩
        rw [ite_eq_left hzH,h1]
        omega
      · have hn : z∉T.highR2 := fun hh=>hH (mem_filter.mp hh).2
        rw [ite_eq_right hn,h1]
        omega
    · have h2 : T.qR1 z=2 := by omega
      have hzL : z∈T.L9s := mem_filter.mpr ⟨hz,by change 0<T.qR1 z; omega⟩
      have hzH : z∈T.highR2 := mem_filter.mpr ⟨hzL,by omega⟩
      rw [ite_eq_left hzH,h2]
      omega

theorem high_degree_budget :
    (∑ z∈T.highR2,T.dR1 z)≤4 := by
  classical
  have hsub : T.highR2⊆T.O9s :=
    fun z hz=>T.L_outer_R1 (mem_filter.mp hz).1
  have hsum := sum_le_sum (fun z hz=>F.high_degree_local hz)
  simp only [sum_add_distrib,←mul_sum] at hsum
  have hH : (∑ z∈T.O9s,if z∈T.highR2 then T.dR1 z else 0)=∑ z∈T.highR2,T.dR1 z := by
    rw [←sum_filter]
    have he : T.O9s.filter (fun z=>z∈T.highR2)=T.highR2 := by
      ext z
      exact ⟨fun h=>(mem_filter.mp h).2,fun h=>mem_filter.mpr ⟨hsub h,h⟩⟩
    rw [he]
  rw [hH,F.lossFive,F.q_total,F.raw_total,F.q_loss_total] at hsum
  omega

theorem positive_cost_budget :
    (∑ z∈T.O9s,T.qR1 z*T.massR1 z)≤2 := by
  have h := T.outer9_full_slack F.cubic F.girth F.edges F.noFar
  change 390+17*(∑ x∈T.X9s,degIn G T.X9s x)+
    2*(∑ z∈T.O9s,T.qR1 z*T.massR1 z)+
    8*(∑ z∈T.O9s,(T.qR1 z-1)*T.lR1 z)≤62*T.X9s.card at h
  rw [F.case_data.1,F.lossFive,F.spokes] at h
  omega

theorem positive_internal_budget :
    (∑ z∈T.L9s,T.dL1 z)≤2 := by
  have hh : ∀ z∈T.L9s,T.dL1 z≤T.qR1 z*T.massR1 z := by
    intro z hz
    have h := T.mass_ge_dL_R1 z
    have hq := T.L_qpos_R1 hz
    have h' := Nat.mul_le_mul_right (T.massR1 z) (show 1≤T.qR1 z by omega)
    exact h.trans (by simpa using h')
  have hsum := sum_le_sum hh
  have hsub : T.L9s⊆T.O9s := filter_subset _ _
  have hle : (∑ z∈T.L9s,T.qR1 z*T.massR1 z)≤
      ∑ z∈T.O9s,T.qR1 z*T.massR1 z :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>Nat.zero_le _)
  exact hsum.trans (hle.trans F.positive_cost_budget)

theorem positive_total_degree :
    (∑ z∈T.L9s,T.dR1 z)=18 := by
  classical
  have hq := sum_filter_le_of_zero T.O9s T.qR1 (fun z=>0<T.qR1 z)
    (fun _ _ h=>by omega)
  change (∑ z∈T.O9s,T.qR1 z)=∑ z∈T.L9s,T.qR1 z at hq
  have hloc : ∀ z∈T.L9s,T.qR1 z+T.dR1 z=3 := fun z hz=>F.qd3 (T.L_outer_R1 hz)
  have hsum := sum_congr rfl hloc
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,F.cards.2] at hsum
  rw [F.q_total] at hq
  omega

theorem blank_total_degree :
    (∑ z∈T.Z9s,T.dR1 z)=18 := by
  have hloc : ∀ z∈T.Z9s,T.dR1 z=3 := by
    intro z hz
    have h := F.qd3 (T.Z_outer_R1 hz)
    rw [T.Z_q0_R1 hz,zero_add] at h
    exact h
  rw [sum_congr rfl hloc,sum_const,nsmul_eq_mul,F.cards.1]
  decide

theorem blank_internal_budget :
    (∑ z∈T.Z9s,T.dZ1 z)≤2 := by
  have hL : (∑ z∈T.L9s,T.dL1 z)+(∑ z∈T.L9s,T.dZ1 z)=18 := by
    rw [←sum_add_distrib,sum_congr rfl (fun z _=>T.degLZ_R1 z)]
    exact F.positive_total_degree
  have hZ : (∑ z∈T.Z9s,T.dL1 z)+(∑ z∈T.Z9s,T.dZ1 z)=18 := by
    rw [←sum_add_distrib,sum_congr rfl (fun z _=>T.degLZ_R1 z)]
    exact F.blank_total_degree
  have hc := degIn_symm G T.L9s T.Z9s
  change (∑ z∈T.L9s,T.dZ1 z)=∑ z∈T.Z9s,T.dL1 z at hc
  have h := F.positive_internal_budget
  omega

theorem price {u v : V} (hu : u∈T.O9s) (hv : v∈T.O9s) (he : G.Adj u v) :
    5≤T.lR1 u+T.massR1 u+T.lR1 v+T.massR1 v := by
  have h := T.outer9_edge_price F.noFar hu hv he
  have hu0 := T.no_direct_path_zero9 F.case_data.1 u
  have hv0 := T.no_direct_path_zero9 F.case_data.1 v
  change (T.spokePathLabels9 u).card=0 at hu0
  change (T.spokePathLabels9 v).card=0 at hv0
  change 5≤(T.lR1 u+T.massR1 u+(T.spokePathLabels9 u).card)+
    (T.lR1 v+T.massR1 v+(T.spokePathLabels9 v).card) at h
  rw [hu0,hv0] at h
  omega

theorem noHigh_neighbor_marked {z : V} (hz : z∈T.Z9s)
    (hzero : degIn G T.highR2 z=0) :
    G.neighborFinset z∩T.L9s⊆T.markedR1 := by
  intro x hx
  obtain ⟨hxe,hxL⟩ := mem_inter.mp hx
  have he := (G.mem_neighborFinset _ _).mp hxe
  have hnHigh : ∀ y∈G.neighborFinset z∩T.L9s,T.lR1 y≤1 := by
    intro y hy
    by_contra! hh
    have hyH : y∈T.highR2 := mem_filter.mpr ⟨(mem_inter.mp hy).2,by omega⟩
    have hp : 0<degIn G T.highR2 z := card_pos.mpr ⟨y,mem_inter.mpr ⟨(mem_inter.mp hy).1,hyH⟩⟩
    omega
  have hx1 : T.lR1 x=1 := by
    have h := hnHigh x hx
    have hp := T.L_lpos_R1 hxL
    omega
  have hzM : T.massR1 z≤T.dL1 z := by
    rw [T.massL_R1]
    have h := sum_le_sum hnHigh
    simpa [degIn] using h
  have hzDegree := F.qd3 (T.Z_outer_R1 hz)
  rw [T.Z_q0_R1 hz,zero_add] at hzDegree
  have hzSplit := T.degLZ_R1 z
  have hxDpos : 0<T.dZ1 x := card_pos.mpr ⟨z,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he.symm,hz⟩⟩
  have hxLpos : 0<T.dL1 x := by
    by_contra! hh
    have hxzero : T.dL1 x=0 := by omega
    have hs : G.neighborFinset x∩T.L9s=∅ := card_eq_zero.mp hxzero
    have hxM : T.massR1 x=0 := by rw [T.massL_R1,hs]; simp
    have hprice := F.price (T.Z_outer_R1 hz) (T.L_outer_R1 hxL) he
    rw [T.Z_l0_R1 hz,hx1,hxM] at hprice
    omega
  have hxqPos := T.L_qpos_R1 hxL
  have hxqLe := T.raw_label_ge_spokes9 x
  change T.qR1 x≤T.lR1 x at hxqLe
  have hxq : T.qR1 x=1 := by omega
  have hxd := F.qd3 (T.L_outer_R1 hxL)
  have hxSplit := T.degLZ_R1 x
  exact mem_filter.mpr ⟨hxL,hx1,by omega,by omega⟩

theorem marked_budget :
    (∑ z∈T.markedR1,T.dZ1 z)≤2 := by
  have hh : ∀ z∈T.markedR1,T.dZ1 z=T.dL1 z := by
    intro z hz
    exact (mem_filter.mp hz).2.2.2.trans (mem_filter.mp hz).2.2.1.symm
  rw [sum_congr rfl hh]
  have hle : (∑ z∈T.markedR1,T.dL1 z)≤∑ z∈T.L9s,T.dL1 z :=
    sum_le_sum_of_subset_of_nonneg T.marked_subset_R1 (fun _ _ _=>Nat.zero_le _)
  exact hle.trans F.positive_internal_budget

theorem high_blank_budget :
    (∑ z∈T.Z9s,degIn G T.highR2 z)≤4 := by
  rw [degIn_symm G T.Z9s T.highR2]
  have hlo : ∀ z∈T.highR2, T.dZ1 z≤T.dR1 z := by
    intro z hz
    have h := T.degLZ_R1 z
    omega
  exact (sum_le_sum hlo).trans F.high_degree_budget

theorem contradiction : False := by
  apply blank_price_ledger9 T.L9s T.Z9s T.highR2 T.markedR1 F.cards.1
    F.high_blank_budget F.blank_internal_budget F.marked_budget
  · intro z hz
    have hh := F.qd3 (T.Z_outer_R1 hz)
    rw [T.Z_q0_R1 hz,zero_add] at hh
    exact (T.degLZ_R1 z).trans hh
  · intro z hz h
    exact F.noHigh_neighbor_marked hz h

end R2LossFiveContext

/-- The raw loss is at most four, as five is impossible. -/
theorem seven_spoke_r2_loss_four (hc : CubicOnSupport G) (hg : GirthSix G)
    (hm : G.edgeFinset.card=48) (hf : ¬HasFarEdges G 4) (hs : T.X9s.card=7) :
    (∑ z∈T.O9s,(T.qR1 z-1)*T.lR1 z)≤4 := by
  have h := (T.seven_spoke_r2_weighted_slack hc hg hm hf hs).2
  change (∑ z∈T.O9s,(T.qR1 z-1)*T.lR1 z)≤5 at h
  by_contra! hh
  have hloss : (∑ z∈T.O9s,(T.qR1 z-1)*T.lR1 z)=5 := by omega
  exact (R2LossFiveContext.contradiction ⟨hc,hg,hm,hf,hs,hloss⟩)

/-- Both shared children consume precisely two raw labels in total
weight four; combining the cap with the existing per-child lower bound. -/
theorem seven_spoke_r2_loss_exact_four (hc : CubicOnSupport G) (hg : GirthSix G)
    (hm : G.edgeFinset.card=48) (hf : ¬HasFarEdges G 4) (hs : T.X9s.card=7) :
    (∑ z∈T.O9s,(T.qR1 z-1)*T.lR1 z)=4 := by
  classical
  have hup := T.seven_spoke_r2_loss_four hc hg hm hf hs
  have hr := (T.seven_spoke_only_r2_48 hc hg hm hf hs).2
  let A := T.O9s.filter fun z=>T.qR1 z=2
  have h1 : ∀ z∈A,2≤(T.qR1 z-1)*T.lR1 z := by
    intro z hz
    exact T.multi_parent_loss9 z (by change 2≤T.qR1 z; rw [(mem_filter.mp hz).2])
  have hS := sum_le_sum h1
  have hS' : 2*A.card≤∑ z∈A,(T.qR1 z-1)*T.lR1 z := by
    simpa [Nat.mul_comm] using hS
  have hle : (∑ z∈A,(T.qR1 z-1)*T.lR1 z)≤
      ∑ z∈T.O9s,(T.qR1 z-1)*T.lR1 z :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>Nat.zero_le _)
  have hA : A.card=2 := hr
  omega

/-- Equality in the shared-child loss budget forces each
of the two actual shared children to carry exactly two raw labels. -/
theorem seven_spoke_r2_each_shared_weight_two (hc : CubicOnSupport G) (hg : GirthSix G)
    (hm : G.edgeFinset.card=48) (hf : ¬HasFarEdges G 4) (hs : T.X9s.card=7)
    {z : V} (hz : z∈T.O9s) (hq : T.qR1 z=2) : T.lR1 z=2 := by
  classical
  have htotal := T.seven_spoke_r2_loss_exact_four hc hg hm hf hs
  have hr := (T.seven_spoke_only_r2_48 hc hg hm hf hs).2
  let A := T.O9s.filter fun y=>T.qR1 y=2
  have hA : A.card=2 := hr
  have hmem : z∈A := mem_filter.mpr ⟨hz,hq⟩
  have hlo := T.raw_label_ge_spokes9 z
  change T.qR1 z≤T.lR1 z at hlo
  by_contra hh
  have hloc : ∀ y∈A,2≤(T.qR1 y-1)*T.lR1 y := by
    intro y hy
    exact T.multi_parent_loss9 y (by change 2≤T.qR1 y; rw [(mem_filter.mp hy).2])
  have hlt : 2<(T.qR1 z-1)*T.lR1 z := by rw [hq]; omega
  have hsum := sum_lt_sum hloc ⟨z,hmem,hlt⟩
  rw [sum_const,nsmul_eq_mul,hA] at hsum
  have hle : (∑ y∈A,(T.qR1 y-1)*T.lR1 y)≤
      ∑ y∈T.O9s,(T.qR1 y-1)*T.lR1 y :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>Nat.zero_le _)
  omega

/-- A shared child in the remaining case has two singleton
spoke parents. A double-spoke parent would spend a third raw label. -/
theorem seven_spoke_r2_shared_parent_singleton (hc : CubicOnSupport G) (hg : GirthSix G)
    (hm : G.edgeFinset.card=48) (hf : ¬HasFarEdges G 4) (hs : T.X9s.card=7)
    {z : V} (hz : z∈T.O9s) (hq : T.qR1 z=2)
    {r : Fin 9} (hr : r∈T.childLabels9 z) :
    degIn G T.C9s (T.X r)=1 := by
  classical
  have hweight := T.seven_spoke_r2_each_shared_weight_two hc hg hm hf hs hz hq
  let B := G.neighborFinset z∩T.X9s
  have hB : B.card=2 := hq
  have hmem : T.X r∈B := mem_inter.mpr
    ⟨(G.mem_neighborFinset _ _).mpr (mem_filter.mp hr).2.symm,T.X9s_mem r⟩
  have hlo : ∀ x∈B,1≤degIn G T.C9s x := by
    intro x hx
    exact T.spoke_cycle_positive9 (mem_inter.mp hx).2
  have hsum := T.raw_spoke_label_total9 hc hg z
  change T.lR1 z=∑ x∈B,degIn G T.C9s x at hsum
  rw [hweight] at hsum
  by_contra hh
  have hp := hlo _ hmem
  have ht : 1<degIn G T.C9s (T.X r) := by omega
  have hbad := sum_lt_sum hlo ⟨T.X r,hmem,ht⟩
  rw [sum_const,nsmul_eq_mul,mul_one,hB] at hbad
  omega

#print axioms R2LossFiveContext.high_degree_budget
#print axioms R2LossFiveContext.positive_cost_budget
#print axioms R2LossFiveContext.blank_internal_budget
#print axioms R2LossFiveContext.noHigh_neighbor_marked
#print axioms R2LossFiveContext.marked_budget
#print axioms R2LossFiveContext.high_blank_budget
#print axioms R2LossFiveContext.contradiction
#print axioms seven_spoke_r2_loss_four
#print axioms seven_spoke_r2_loss_exact_four
#print axioms seven_spoke_r2_each_shared_weight_two
#print axioms seven_spoke_r2_shared_parent_singleton
end Cycle9Frame
#print axioms blank_price_ledger9
#print axioms blank_ledger_controls9
end Erdos934Subcubic
