/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Actual r1 seven-spoke incidence ledger. Canonical coordinates
are chosen separately; all counts refer to the original graph.
-/
import CycleNineR1ArcTransport
import CycleNineM7Counts
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace Cycle9Frame
variable (T : Cycle9Frame G)

abbrev qR1 (z : V) := degIn G T.X9s z
abbrev lR1 (z : V) := (T.directLabels9 z).card
abbrev dR1 (z : V) := degIn G T.O9s z
abbrev dL1 (z : V) := degIn G T.L9s z
abbrev dZ1 (z : V) := degIn G T.Z9s z
def massR1 (z : V) : ℕ := ∑ y∈G.neighborFinset z∩T.O9s,T.lR1 y
def highR1 : Finset V := T.L9s.filter fun y=>T.lR1 y=2
def markedR1 : Finset V :=
  T.L9s.filter fun y=>T.lR1 y=1 ∧ T.dL1 y=1 ∧ T.dZ1 y=1
def strongR1 : Finset V := T.markedR1.filter fun y=>0<degIn G T.highR1 y
def H_R1 : ℕ := ∑ y∈T.highR1,T.dL1 y
def E_R1 : ℕ := ∑ y∈T.L9s,T.dL1 y
def ZZ_R1 : ℕ := ∑ y∈T.Z9s,T.dZ1 y

structure R1Context9 where
  cubic : CubicOnSupport G
  girth : GirthSix G
  edges : G.edgeFinset.card=48
  noFar : ¬HasFarEdges G 4
  spokes : T.X9s.card=7
  noDirectSum : (∑ x∈T.X9s,degIn G T.X9s x)=0
  oneQ2 : (T.O9s.filter fun z=>T.qR1 z=2).card=1
  canonical : mask9 T.DoubleSet∈reps9

theorem outer_partition_R1 : T.L9s∪T.Z9s=T.O9s := by
  ext z
  simp only [mem_union,Z9s,mem_sdiff]
  constructor
  · rintro (hl|⟨ho,_⟩)
    · exact (mem_filter.mp hl).1
    · exact ho
  · intro ho
    by_cases hl : z∈T.L9s
    · exact Or.inl hl
    · exact Or.inr ⟨ho,hl⟩

theorem outer_disjoint_R1 : Disjoint T.L9s T.Z9s := by
  rw [Finset.disjoint_left]
  intro z hl hz
  exact (mem_sdiff.mp hz).2 hl

theorem L_outer_R1 {z : V} (h : z∈T.L9s) : z∈T.O9s := (mem_filter.mp h).1
theorem Z_outer_R1 {z : V} (h : z∈T.Z9s) : z∈T.O9s := (mem_sdiff.mp h).1
theorem high_subset_R1 : T.highR1⊆T.L9s := filter_subset _ _
theorem marked_subset_R1 : T.markedR1⊆T.L9s := filter_subset _ _
theorem strong_subset_R1 : T.strongR1⊆T.markedR1 := filter_subset _ _

theorem degLZ_R1 (z : V) : T.dL1 z+T.dZ1 z=T.dR1 z := by
  have h : G.neighborFinset z∩T.O9s=(G.neighborFinset z∩T.L9s)∪(G.neighborFinset z∩T.Z9s) := by
    rw [←T.outer_partition_R1]
    ext x
    simp only [mem_inter,mem_union]
    tauto
  have hdis : Disjoint (G.neighborFinset z∩T.L9s) (G.neighborFinset z∩T.Z9s) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (Finset.disjoint_left.mp T.outer_disjoint_R1) (mem_inter.mp hx).2 (mem_inter.mp hy).2
  change (G.neighborFinset z∩T.L9s).card+(G.neighborFinset z∩T.Z9s).card=(G.neighborFinset z∩T.O9s).card
  rw [h,card_union_of_disjoint hdis]

theorem Z_q0_R1 {z : V} (hz : z∈T.Z9s) : T.qR1 z=0 := by
  obtain ⟨ho,hn⟩ := mem_sdiff.mp hz
  by_contra! h
  exact hn (mem_filter.mpr ⟨ho,by change 0<T.qR1 z; omega⟩)
theorem Z_l0_R1 {z : V} (hz : z∈T.Z9s) : T.lR1 z=0 :=
  T.raw_label_zero_of_no_spoke9 (T.Z_q0_R1 hz)
theorem L_qpos_R1 {z : V} (hz : z∈T.L9s) : 0<T.qR1 z := (mem_filter.mp hz).2
theorem L_lpos_R1 {z : V} (hz : z∈T.L9s) : 0<T.lR1 z :=
  (T.L_qpos_R1 hz).trans_le (T.raw_label_ge_spokes9 z)

theorem massL_R1 (z : V) : T.massR1 z=∑ y∈G.neighborFinset z∩T.L9s,T.lR1 y := by
  have h : G.neighborFinset z∩T.O9s=(G.neighborFinset z∩T.L9s)∪(G.neighborFinset z∩T.Z9s) := by
    rw [←T.outer_partition_R1]
    ext x
    simp only [mem_inter,mem_union]
    tauto
  have hdis : Disjoint (G.neighborFinset z∩T.L9s) (G.neighborFinset z∩T.Z9s) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (Finset.disjoint_left.mp T.outer_disjoint_R1) (mem_inter.mp hx).2 (mem_inter.mp hy).2
  rw [massR1,h,sum_union hdis]
  have h0 : ∀ y∈G.neighborFinset z∩T.Z9s,T.lR1 y=0 := fun y hy=>T.Z_l0_R1 (mem_inter.mp hy).2
  rw [sum_congr rfl h0,sum_const_zero,add_zero]

theorem mass_ge_dL_R1 (z : V) : T.dL1 z≤T.massR1 z := by
  rw [T.massL_R1]
  have h := sum_le_sum (fun y (hy : y∈G.neighborFinset z∩T.L9s)=>
    show 1≤T.lR1 y from T.L_lpos_R1 (mem_inter.mp hy).2)
  rw [sum_const,nsmul_eq_mul,mul_one] at h
  exact h

namespace R1Context9
variable {T} (F : T.R1Context9)
include F

theorem noDirect : ∀ i j : Fin 9,¬G.Adj (T.X i) (T.X j) := by
  classical
  intro i j he
  have hpos : 0<degIn G T.X9s (T.X i) := card_pos.mpr
    ⟨T.X j,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he,T.X9s_mem j⟩⟩
  have hle := single_le_sum (f:=fun x=>degIn G T.X9s x) (fun _ _=>Nat.zero_le _) (T.X9s_mem i)
  rw [F.noDirectSum] at hle
  omega

theorem qcap {y : V} (hy : y∈T.O9s) : T.qR1 y≤2 :=
  (T.seven_spoke_multiplicity9 F.cubic F.girth F.edges F.noFar F.spokes).2.1 y hy

theorem D2 : T.DoubleSet.card=2 := by
  have h := T.actual_spoke_count F.cubic F.girth
  change T.X9s.card+T.DoubleSet.card=9 at h
  rw [F.spokes] at h
  omega

theorem pairData :
    ∃ y∈T.O9s,∃ r s : Fin 9,r≠s ∧ T.childLabels9 y={r,s} ∧ T.OnlyPair9 r s ∧
      ThreeR1Profiles9 T.DoubleSet r s := by
  obtain ⟨y,hy,r,s,hne,hpair,hone⟩ := T.unique_q2_onlyPair9 F.cubic F.girth
    (fun _ hz=>F.qcap hz) F.oneQ2
  exact ⟨y,hy,r,s,hne,hpair,hone,T.actual_three_r1_profiles9 F.cubic F.girth F.noFar F.noDirect
    hone F.D2 F.canonical⟩

theorem Dcases : T.DoubleSet={0,2} ∨ T.DoubleSet={0,3} := by
  obtain ⟨_,_,_,_,_,_,_,h⟩ := F.pairData
  rcases h with h|h
  · exact Or.inl h.1
  · exact Or.inr h.1

theorem q2_raw {z : V} (hz : z∈T.O9s) (hq : T.qR1 z=2) :
    ∃ a b : Fin 9,a≠b ∧ T.directLabels9 z={a,b} ∧ min (a-b).val (b-a).val=4 := by
  obtain ⟨y,hy,r,s,hne,hpair,hone,hprofile⟩ := F.pairData
  have hcard : (T.childLabels9 y).card=2 := by rw [hpair]; simp [hne]
  rw [T.childLabels9_card_eq_q9 F.cubic F.girth y] at hcard
  have hy' : y∈T.O9s.filter fun y=>T.qR1 y=2 := mem_filter.mpr ⟨hy,hcard⟩
  have hz' : z∈T.O9s.filter fun y=>T.qR1 y=2 := mem_filter.mpr ⟨hz,hq⟩
  obtain ⟨w,hw⟩ := card_eq_one.mp F.oneQ2
  rw [hw,mem_singleton] at hy' hz'
  have hzy := hz'.trans hy'.symm
  rw [hzy]
  have hr : r∈T.childLabels9 y := by rw [hpair]; simp
  have hs : s∈T.childLabels9 y := by rw [hpair]; simp
  have hraw := T.raw_onlyPair9 F.cubic F.girth hone (mem_sdiff.mp hy).2 hr hs
  obtain ⟨a,b,he,hsep⟩ := r1_raw_pair_four9 T.DoubleSet r s hprofile
  have hab : a≠b := by intro h; subst b; simp at hsep
  exact ⟨a,b,hab,hraw.trans he,hsep⟩

theorem q2_l2 {z : V} (hz : z∈T.O9s) (hq : T.qR1 z=2) : T.lR1 z=2 := by
  obtain ⟨a,b,hne,hraw,_⟩ := F.q2_raw hz hq
  change (T.directLabels9 z).card=2
  rw [hraw]
  simp [hne]

theorem q1_raw_fiber {z : V} (hq : T.qR1 z=1) :
    ∃ x∈T.X9s,T.directLabels9 z=T.rawFiber9 x := by
  change (G.neighborFinset z∩T.X9s).card=1 at hq
  obtain ⟨x,hx⟩ := card_eq_one.mp hq
  have hxm : x∈G.neighborFinset z∩T.X9s := by rw [hx]; simp
  refine ⟨x,(mem_inter.mp hxm).2,?_⟩
  ext i
  simp only [T.mem_directLabels9,rawFiber9,mem_filter,mem_univ,true_and]
  constructor
  · intro he
    have hm : T.X i∈G.neighborFinset z∩T.X9s :=
      mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he.symm,T.X9s_mem i⟩
    rwa [hx,mem_singleton] at hm
  · intro he
    exact he.symm ▸ ((G.mem_neighborFinset _ _).mp (mem_inter.mp hxm).1).symm

theorem lcap {z : V} (hz : z∈T.O9s) : T.lR1 z≤2 := by
  have hq := F.qcap hz
  by_cases h0 : T.qR1 z=0
  · have he := T.raw_label_zero_of_no_spoke9 h0
    change T.lR1 z=0 at he
    omega
  · by_cases h2 : T.qR1 z=2
    · rw [F.q2_l2 hz h2]
    · have h1 : T.qR1 z=1 := by omega
      obtain ⟨x,hx,he⟩ := F.q1_raw_fiber h1
      change (T.directLabels9 z).card≤2
      rw [he,T.rawFiber9_card F.cubic F.girth hx]
      exact T.spoke_cycle_card_le_two9 F.cubic F.girth hx

theorem qd3 {z : V} (hz : z∈T.O9s) : T.qR1 z+T.dR1 z=3 := by
  have h := T.active_degree_partition9 F.cubic F.girth (mem_sdiff.mp hz).1
  rw [T.outside_no_cycle9 hz,zero_add] at h
  exact h

theorem p0 (z : V) : (T.spokePathLabels9 z).card=0 := by
  have he : T.spokePathLabels9 z=∅ := by
    ext i
    rw [T.mem_spokePathLabels9]
    constructor
    · rintro ⟨r,h,_⟩
      exact (F.noDirect i r h).elim
    · intro h
      simp at h
  rw [he]
  rfl

theorem price {u v : V} (hu : u∈T.O9s) (hv : v∈T.O9s) (he : G.Adj u v) :
    5≤T.lR1 u+T.massR1 u+T.lR1 v+T.massR1 v := by
  have h := T.outer9_edge_price F.noFar hu hv he
  change 5≤(T.lR1 u+T.massR1 u+(T.spokePathLabels9 u).card)+
    (T.lR1 v+T.massR1 v+(T.spokePathLabels9 v).card) at h
  rw [F.p0 u,F.p0 v] at h
  omega

theorem L_single_q1 {z : V} (hz : z∈T.L9s) (hl : T.lR1 z=1) : T.qR1 z=1 := by
  have hq := T.L_qpos_R1 hz
  have hle := T.raw_label_ge_spokes9 z
  change T.qR1 z≤T.lR1 z at hle
  omega

theorem single_d2 {z : V} (hz : z∈T.L9s) (hl : T.lR1 z=1) : T.dR1 z=2 := by
  have h := F.qd3 (T.L_outer_R1 hz)
  rw [F.L_single_q1 hz hl] at h
  omega

theorem marked_of_neighbors {z : V} (hz : z∈T.L9s) (hl : T.lR1 z=1)
    (hL : 0<T.dL1 z) (hZ : 0<T.dZ1 z) : z∈T.markedR1 := by
  have h := T.degLZ_R1 z
  rw [F.single_d2 hz hl] at h
  exact mem_filter.mpr ⟨hz,hl,by omega,by omega⟩

theorem marked_dL {z : V} (hz : z∈T.markedR1) : T.dL1 z=1 := (mem_filter.mp hz).2.2.1
theorem marked_dZ {z : V} (hz : z∈T.markedR1) : T.dZ1 z=1 := (mem_filter.mp hz).2.2.2
theorem marked_l {z : V} (hz : z∈T.markedR1) : T.lR1 z=1 := (mem_filter.mp hz).2.1

theorem no_marked_edge {u v : V} (hu : u∈T.markedR1) (hv : v∈T.markedR1) : ¬G.Adj u v := by
  intro he
  have huL := T.marked_subset_R1 hu
  have hvL := T.marked_subset_R1 hv
  have hdu := F.marked_dL hu
  have hdv := F.marked_dL hv
  change (G.neighborFinset u∩T.L9s).card=1 at hdu
  change (G.neighborFinset v∩T.L9s).card=1 at hdv
  obtain ⟨a,ha⟩ := card_eq_one.mp hdu
  obtain ⟨b,hb⟩ := card_eq_one.mp hdv
  have hvm : v∈G.neighborFinset u∩T.L9s := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he,hvL⟩
  have hum : u∈G.neighborFinset v∩T.L9s := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he.symm,huL⟩
  rw [ha,mem_singleton] at hvm
  rw [hb,mem_singleton] at hum
  have hMu : T.massR1 u=1 := by rw [T.massL_R1,ha,←hvm,sum_singleton,F.marked_l hv]
  have hMv : T.massR1 v=1 := by rw [T.massL_R1,hb,←hum,sum_singleton,F.marked_l hu]
  have hp := F.price (T.L_outer_R1 huL) (T.L_outer_R1 hvL) he
  rw [hMu,hMv,F.marked_l hu,F.marked_l hv] at hp
  omega

theorem marked_budget :
    2*(∑ z∈T.Z9s,degIn G T.markedR1 z)≤T.E_R1 := by
  classical
  have h1 := degIn_symm G T.Z9s T.markedR1
  rw [sum_congr rfl (fun x hx=>F.marked_dZ hx),sum_const,nsmul_eq_mul,mul_one] at h1
  have h2 := degIn_symm G T.L9s T.markedR1
  rw [sum_congr rfl (fun x hx=>F.marked_dL hx),sum_const,nsmul_eq_mul,mul_one] at h2
  have hloc : ∀ u∈T.L9s,
      (if u∈T.markedR1 then T.dL1 u else 0)+degIn G T.markedR1 u≤T.dL1 u := by
    intro u hu
    split
    · rename_i hm
      have he : G.neighborFinset u∩T.markedR1=∅ := by
        ext v
        simp only [mem_inter,G.mem_neighborFinset]
        constructor
        · rintro ⟨he',hm'⟩
          exact (F.no_marked_edge hm hm' he').elim
        · intro h
          simp at h
      have hz : degIn G T.markedR1 u=0 := by unfold degIn; rw [he]; rfl
      rw [hz,add_zero]
    · simpa only [zero_add] using degIn_le G _ _ _ T.marked_subset_R1
  have hsum := sum_le_sum hloc
  rw [sum_add_distrib,←sum_filter] at hsum
  have hset : T.L9s.filter (fun u=>u∈T.markedR1)=T.markedR1 := by
    ext u
    exact ⟨fun h=>(mem_filter.mp h).2,fun h=>mem_filter.mpr ⟨T.marked_subset_R1 h,h⟩⟩
  rw [hset,sum_congr rfl (fun x hx=>F.marked_dL hx),sum_const,nsmul_eq_mul,mul_one,h2] at hsum
  change 2*(∑ z∈T.Z9s,degIn G T.markedR1 z)≤∑ z∈T.L9s,T.dL1 z
  omega

theorem strong_budget :
    (∑ z∈T.Z9s,degIn G T.strongR1 z)≤T.H_R1 := by
  classical
  have h1 := degIn_symm G T.Z9s T.strongR1
  rw [sum_congr rfl (fun x hx=>F.marked_dZ (T.strong_subset_R1 hx)),sum_const,nsmul_eq_mul,mul_one] at h1
  have hdeg : ∀ x∈T.strongR1,degIn G T.highR1 x=1 := by
    intro x hx
    have hpos := (mem_filter.mp hx).2
    have hle := degIn_le G _ _ x T.high_subset_R1
    have hm := F.marked_dL (T.strong_subset_R1 hx)
    change degIn G T.highR1 x≤T.dL1 x at hle
    omega
  have h2 := degIn_symm G T.highR1 T.strongR1
  rw [sum_congr rfl hdeg,sum_const,nsmul_eq_mul,mul_one] at h2
  have hsub : T.strongR1⊆T.L9s := T.strong_subset_R1.trans T.marked_subset_R1
  have hle := sum_le_sum (fun x (_ : x∈T.highR1)=>degIn_le G _ _ x hsub)
  change (∑ x∈T.highR1,degIn G T.strongR1 x)≤∑ x∈T.highR1,T.dL1 x at hle
  change (∑ z∈T.Z9s,degIn G T.strongR1 z)≤∑ x∈T.highR1,T.dL1 x
  rw [h1,←h2]
  exact hle

theorem card_counts : T.O9s.card=16 ∧ T.L9s.card=11 ∧ T.Z9s.card=5 := by
  have h := T.seven_spoke_counts9 F.cubic F.girth F.edges F.noFar F.spokes
  rw [F.noDirectSum,F.oneQ2] at h
  have hc := T.Z9L9_card
  omega

theorem sum_l_L : (∑ z∈T.L9s,T.lR1 z)=14 := by
  have h := T.raw_budget_exact9 F.cubic F.girth
  rw [F.noDirectSum,F.spokes] at h
  change (∑ z∈T.O9s,T.lR1 z)+0=2*7 at h
  rw [←T.outer_partition_R1,sum_union T.outer_disjoint_R1] at h
  rw [sum_congr rfl (fun z hz=>T.Z_l0_R1 hz),sum_const_zero] at h
  omega

theorem sum_q_L : (∑ z∈T.L9s,T.qR1 z)=12 := by
  have h := T.outside_spoke_degree_total9 F.cubic F.girth
  rw [F.noDirectSum,F.spokes] at h
  change (∑ z∈T.O9s,T.qR1 z)+0+9=3*7 at h
  rw [←T.outer_partition_R1,sum_union T.outer_disjoint_R1] at h
  rw [sum_congr rfl (fun z hz=>T.Z_q0_R1 hz),sum_const_zero] at h
  omega

theorem sum_d_L : (∑ z∈T.L9s,T.dR1 z)=21 := by
  have h : (∑ z∈T.L9s,T.qR1 z)+(∑ z∈T.L9s,T.dR1 z)=3*T.L9s.card := by
    rw [←sum_add_distrib,sum_congr rfl (fun z hz=>F.qd3 (T.L_outer_R1 hz))]
    simp [Nat.mul_comm]
  rw [F.sum_q_L,F.card_counts.2.1] at h
  omega

theorem sum_d_Z : (∑ z∈T.Z9s,T.dR1 z)=15 := by
  have h : ∀ z∈T.Z9s,T.dR1 z=3 := by
    intro z hz
    have hq := F.qd3 (T.Z_outer_R1 hz)
    rw [T.Z_q0_R1 hz,zero_add] at hq
    exact hq
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul,F.card_counts.2.2]
  norm_num

theorem E_ZZ_relation : T.E_R1=T.ZZ_R1+6 := by
  have h1 : (∑ z∈T.L9s,T.dL1 z)+(∑ z∈T.L9s,T.dZ1 z)=21 := by
    rw [←sum_add_distrib,sum_congr rfl (fun z _=>T.degLZ_R1 z)]
    exact F.sum_d_L
  have h2 : (∑ z∈T.Z9s,T.dL1 z)+(∑ z∈T.Z9s,T.dZ1 z)=15 := by
    rw [←sum_add_distrib,sum_congr rfl (fun z _=>T.degLZ_R1 z)]
    exact F.sum_d_Z
  have h3 := degIn_symm G T.L9s T.Z9s
  change (∑ z∈T.L9s,T.dZ1 z)=(∑ z∈T.Z9s,T.dL1 z) at h3
  unfold E_R1 ZZ_R1
  omega

theorem sum_multi_weight_L : (∑ z∈T.L9s,(T.qR1 z-1)*T.lR1 z)=2 := by
  classical
  obtain ⟨w,hw⟩ := card_eq_one.mp F.oneQ2
  have hwm : w∈T.O9s.filter fun z=>T.qR1 z=2 := by rw [hw]; simp
  obtain ⟨hwO,hw2⟩ := mem_filter.mp hwm
  have hwL : w∈T.L9s := mem_filter.mpr ⟨hwO,by change 0<T.qR1 w; omega⟩
  have hloc : ∀ z∈T.L9s,(T.qR1 z-1)*T.lR1 z=if z=w then 2 else 0 := by
    intro z hz
    by_cases he : z=w
    · subst z
      rw [ite_eq_left rfl,hw2,F.q2_l2 hwO hw2]
    · rw [ite_eq_right he]
      have hpos := T.L_qpos_R1 hz
      have hcap := F.qcap (T.L_outer_R1 hz)
      have hn : T.qR1 z≠2 := by
        intro h
        have hm : z∈T.O9s.filter fun z=>T.qR1 z=2 := mem_filter.mpr ⟨T.L_outer_R1 hz,h⟩
        rw [hw,mem_singleton] at hm
        exact he hm
      have hq : T.qR1 z=1 := by omega
      rw [hq]
      simp
  rw [sum_congr rfl hloc,←sum_filter]
  have he : T.L9s.filter (fun z=>z=w)={w} := by
    ext z
    simp only [mem_filter,mem_singleton]
    exact ⟨fun h=>h.2,fun h=>⟨h.symm ▸ hwL,h⟩⟩
  rw [he,sum_singleton]

theorem sum_d_weight_L : (∑ z∈T.L9s,T.dR1 z*T.lR1 z)=26 := by
  have hsum : (∑ z∈T.L9s,T.dR1 z*T.lR1 z)+
      (∑ z∈T.L9s,(T.qR1 z-1)*T.lR1 z)=2*(∑ z∈T.L9s,T.lR1 z) := by
    rw [←sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro z hz
    have h := F.qd3 (T.L_outer_R1 hz)
    have hpos := T.L_qpos_R1 hz
    rw [←add_mul]
    have he : T.dR1 z+(T.qR1 z-1)=2 := by omega
    rw [he]
  rw [F.sum_multi_weight_L,F.sum_l_L] at hsum
  omega

theorem sum_L_weight_inside : (∑ z∈T.L9s,T.dL1 z*T.lR1 z)=T.E_R1+T.H_R1 := by
  classical
  have he : ∀ z∈T.L9s,T.dL1 z*T.lR1 z=T.dL1 z+(if z∈T.highR1 then T.dL1 z else 0) := by
    intro z hz
    by_cases hl : T.lR1 z=2
    · have hm : z∈T.highR1 := mem_filter.mpr ⟨hz,hl⟩
      rw [ite_eq_left hm,hl]
      omega
    · have hm : z∉T.highR1 := fun hm=>hl (mem_filter.mp hm).2
      have hpos := T.L_lpos_R1 hz
      have hcap := F.lcap (T.L_outer_R1 hz)
      have h1 : T.lR1 z=1 := by omega
      rw [ite_eq_right hm,h1,mul_one,add_zero]
  rw [sum_congr rfl he,sum_add_distrib,←sum_filter]
  have hset : T.L9s.filter (fun z=>z∈T.highR1)=T.highR1 := by
    ext z
    exact ⟨fun h=>(mem_filter.mp h).2,fun h=>mem_filter.mpr ⟨T.high_subset_R1 h,h⟩⟩
  rw [hset]
  rfl

theorem blank_mass_balance :
    (∑ z∈T.Z9s,T.massR1 z)+T.E_R1+T.H_R1=26 := by
  have hM : (∑ z∈T.Z9s,T.massR1 z)=∑ y∈T.L9s,T.dZ1 y*T.lR1 y := by
    simp_rw [T.massL_R1]
    exact weighted_incidence9 (G:=G) T.Z9s T.L9s T.lR1
  have hsplit : (∑ z∈T.L9s,T.dL1 z*T.lR1 z)+(∑ z∈T.L9s,T.dZ1 z*T.lR1 z)=26 := by
    rw [←sum_add_distrib]
    have he : ∀ z∈T.L9s,T.dL1 z*T.lR1 z+T.dZ1 z*T.lR1 z=T.dR1 z*T.lR1 z := by
      intro z _; rw [←add_mul,T.degLZ_R1]
    rw [sum_congr rfl he]
    exact F.sum_d_weight_L
  rw [F.sum_L_weight_inside,←hM] at hsplit
  omega

end R1Context9

#print axioms R1Context9.noDirect
#print axioms R1Context9.q2_raw
#print axioms R1Context9.lcap
#print axioms R1Context9.price
#print axioms R1Context9.no_marked_edge
#print axioms R1Context9.marked_budget
#print axioms R1Context9.strong_budget
#print axioms R1Context9.card_counts
#print axioms R1Context9.E_ZZ_relation
#print axioms R1Context9.blank_mass_balance

end Cycle9Frame
end Erdos934Subcubic
