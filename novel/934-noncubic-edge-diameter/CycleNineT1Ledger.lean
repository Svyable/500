/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Actual single-direct-spoke (m=7,t=1) marked-incidence ledger.
-/
import CycleNineM7LabelTypes
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- An induced finite graph has even ordered neighbor incidence. -/
theorem degIn_even9 (B : Finset V) : ∃ n : ℕ,(∑ x∈B,degIn G B x)=2*n := by
  classical
  let H : SimpleGraph ↥B := G.induce (B : Set V)
  letI : DecidableRel H.Adj := fun u v=>Classical.propDecidable (H.Adj u v)
  have hdegree : ∀ x : ↥B,(H.neighborFinset x).card=degIn G B x.val := by
    intro x
    have he : (H.neighborFinset x).image Subtype.val=G.neighborFinset x.val∩B := by
      ext y
      constructor
      · intro hy
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
        have hadj := (H.mem_neighborFinset _ _).mp ha
        exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj,a.property⟩
      · intro hy
        obtain ⟨hn,hB⟩ := mem_inter.mp hy
        exact mem_image.mpr ⟨⟨y,hB⟩,(H.mem_neighborFinset _ _).mpr
          ((G.mem_neighborFinset _ _).mp hn),rfl⟩
    unfold degIn
    rw [←he,card_image_of_injective _ Subtype.val_injective]
  refine ⟨H.edgeFinset.card,?_⟩
  calc
    (∑ x∈B,degIn G B x) = ∑ x : ↥B,degIn G B x.val := by
      rw [univ_eq_attach,sum_attach]
    _ = ∑ x : ↥B,(H.neighborFinset x).card := sum_congr rfl (fun x _=>(hdegree x).symm)
    _ = ∑ x : ↥B,H.degree x := by simp [card_neighborFinset_eq_degree]
    _ = _ := H.sum_degrees_eq_twice_card_edges

namespace Cycle9Frame
variable (T : Cycle9Frame G)

structure T1Context where
  hc : CubicOnSupport G
  hg : GirthSix G
  hm : G.edgeFinset.card=48
  hf : ¬HasFarEdges G 4
  hs : T.X9s.card=7
  hT : (∑ x∈T.X9s,degIn G T.X9s x)=2

variable (K : T.T1Context)
include K

theorem t1_Z_card : T.Z9s.card=6 := (T.m7_t1_census K.hc K.hg K.hm K.hf K.hs K.hT).1
theorem t1_L_card : T.L9s.card=10 := (T.m7_t1_census K.hc K.hg K.hm K.hf K.hs K.hT).2.1
theorem t1_single_card : T.outerSingle9.card=8 := (T.m7_t1_census K.hc K.hg K.hm K.hf K.hs K.hT).2.2.1
theorem t1_high_card : T.outerHigh9.card=2 := (T.m7_t1_census K.hc K.hg K.hm K.hf K.hs K.hT).2.2.2.1
theorem t1_special_card : T.outerSpecial9.card=2 := (T.m7_t1_census K.hc K.hg K.hm K.hf K.hs K.hT).2.2.2.2.1
theorem t1_q_cap {z : V} (hz : z∈T.O9s) : T.outerQ9 z≤1 :=
  (T.m7_t1_census K.hc K.hg K.hm K.hf K.hs K.hT).2.2.2.2.2.1 z hz
theorem t1_special_single {z : V} (hz : z∈T.outerSpecial9) : T.outerW9 z=1 :=
  (T.m7_t1_census K.hc K.hg K.hm K.hf K.hs K.hT).2.2.2.2.2.2 z hz

theorem t1_p_cap {z : V} (hz : z∈T.O9s) : T.outerP9 z≤1 := by
  obtain ⟨u,hu,v,hv,huv,hp,hw1,hw2⟩ := T.one_direct_outer_prices9 K.hc K.hg K.hT
    (fun z hz=>T.t1_q_cap K hz)
  rw [hp z hz]
  split <;> omega

theorem t1_L_q {z : V} (hz : z∈T.L9s) : T.outerQ9 z=1 := by
  have hp := (mem_filter.mp hz).2
  have hc := T.t1_q_cap K (mem_filter.mp hz).1
  change degIn G T.X9s z=1
  change degIn G T.X9s z≤1 at hc
  omega

theorem t1_Z_q {z : V} (hz : z∈T.Z9s) : T.outerQ9 z=0 := by
  obtain ⟨ho,hn⟩ := mem_sdiff.mp hz
  by_contra! h
  exact hn (mem_filter.mpr ⟨ho,by change 0<T.outerQ9 z; omega⟩)

theorem t1_Z_weight {z : V} (hz : z∈T.Z9s) : T.outerW9 z=0 :=
  T.raw_label_zero_of_no_spoke9 (T.t1_Z_q K hz)

theorem t1_Z_path {z : V} (hz : z∈T.Z9s) : T.outerP9 z=0 :=
  T.q0_path_zero9 (T.t1_Z_q K hz)

theorem t1_L_weight {z : V} (hz : z∈T.L9s) : T.outerW9 z=1 ∨ T.outerW9 z=2 :=
  T.q1_raw_weight_cases9 K.hc K.hg (T.t1_L_q K hz)

theorem t1_L_partition : T.outerSingle9∪T.outerHigh9=T.L9s := by
  ext z
  constructor
  · intro hz
    rcases mem_union.mp hz with h|h
    all_goals
      obtain ⟨ho,hw⟩ := mem_filter.mp h
      refine mem_filter.mpr ⟨ho,?_⟩
      by_contra! hn
      have h0 : degIn G T.X9s z=0 := by omega
      have hw0 := T.raw_label_zero_of_no_spoke9 h0
      change T.outerW9 z=0 at hw0
      omega
  · intro hz
    rcases T.t1_L_weight K hz with h|h
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨(mem_filter.mp hz).1,h⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨(mem_filter.mp hz).1,h⟩))

theorem t1_H_subset_L : T.outerHigh9⊆T.L9s := by
  intro z hz
  rw [←T.t1_L_partition K]
  exact mem_union.mpr (Or.inr hz)

theorem t1_S_subset_L : T.outerSingle9⊆T.L9s := by
  intro z hz
  rw [←T.t1_L_partition K]
  exact mem_union.mpr (Or.inl hz)

theorem t1_P_subset_S : T.outerSpecial9⊆T.outerSingle9 := by
  intro z hz
  exact mem_filter.mpr ⟨(mem_filter.mp hz).1,T.t1_special_single K hz⟩

theorem t1_H_path {z : V} (hz : z∈T.outerHigh9) : T.outerP9 z=0 := by
  have hp := T.t1_p_cap K (mem_filter.mp hz).1
  by_contra! h
  have h1 : T.outerP9 z=1 := by omega
  have hm : z∈T.outerSpecial9 := mem_filter.mpr ⟨(mem_filter.mp hz).1,h1⟩
  have hw := T.t1_special_single K hm
  have hw2 := (mem_filter.mp hz).2
  omega

theorem t1_outer_partition : T.L9s∪T.Z9s=T.O9s := by
  ext z
  constructor
  · intro hz
    rcases mem_union.mp hz with h|h
    · exact (mem_filter.mp h).1
    · exact (mem_sdiff.mp h).1
  · intro hz
    by_cases h : z∈T.L9s
    · exact mem_union.mpr (Or.inl h)
    · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hz,h⟩))

theorem t1_outer_disjoint : Disjoint T.L9s T.Z9s := by
  rw [Finset.disjoint_left]
  intro z h1 h2
  exact (mem_sdiff.mp h2).2 h1

theorem t1_outer_degree_L {z : V} (hz : z∈T.L9s) :
    degIn G T.L9s z+degIn G T.Z9s z=2 := by
  have h := T.active_degree_partition9 K.hc K.hg (mem_sdiff.mp (mem_filter.mp hz).1).1
  have hz0 := T.outside_no_cycle9 (mem_filter.mp hz).1
  have hq := T.t1_L_q K hz
  change degIn G T.X9s z=1 at hq
  rw [hz0,hq,zero_add,←T.t1_outer_partition K,degIn_partition G _ _ _ (T.t1_outer_disjoint K)] at h
  omega

theorem t1_outer_degree_Z {z : V} (hz : z∈T.Z9s) :
    degIn G T.L9s z+degIn G T.Z9s z=3 := by
  have h := T.active_degree_partition9 K.hc K.hg (T.blank9_active hz)
  have hz0 := T.outside_no_cycle9 (mem_sdiff.mp hz).1
  have hq := T.t1_Z_q K hz
  change degIn G T.X9s z=0 at hq
  rw [hz0,hq,zero_add,zero_add,←T.t1_outer_partition K,degIn_partition G _ _ _ (T.t1_outer_disjoint K)] at h
  exact h

theorem t1_weight_indicator {y : V} (hy : y∈T.O9s) :
    T.outerW9 y=(if y∈T.L9s then 1 else 0)+(if y∈T.outerHigh9 then 1 else 0) := by
  by_cases h : y∈T.L9s
  · rcases T.t1_L_weight K h with h1|h2
    · have hh : y∉T.outerHigh9 := fun hh=>by have := (mem_filter.mp hh).2; omega
      simp [h,hh,h1]
    · have hh : y∈T.outerHigh9 := mem_filter.mpr ⟨hy,h2⟩
      simp [h,hh,h2]
  · have hz : y∈T.Z9s := mem_sdiff.mpr ⟨hy,h⟩
    have hh : y∉T.outerHigh9 := fun he=>h (T.t1_H_subset_L K he)
    simp [h,hh,T.t1_Z_weight K hz]

theorem t1_neighbor_weight (z : V) :
    (∑ y∈G.neighborFinset z∩T.O9s,T.outerW9 y)=degIn G T.L9s z+degIn G T.outerHigh9 z := by
  classical
  rw [sum_congr rfl (fun y hy=>T.t1_weight_indicator K (mem_inter.mp hy).2),sum_add_distrib]
  have hL : ((G.neighborFinset z∩T.O9s).filter fun y=>y∈T.L9s)=G.neighborFinset z∩T.L9s := by
    ext y
    simp only [mem_filter,mem_inter]
    exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,(mem_filter.mp h.2).1⟩,h.2⟩⟩
  have hH : ((G.neighborFinset z∩T.O9s).filter fun y=>y∈T.outerHigh9)=G.neighborFinset z∩T.outerHigh9 := by
    ext y
    simp only [mem_filter,mem_inter]
    exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,(mem_filter.mp h.2).1⟩,h.2⟩⟩
  rw [←sum_filter,←sum_filter,hL,hH]
  simp [degIn]

theorem t1_price_formula (z : V) :
    T.vertexPrice9 z=T.outerW9 z+degIn G T.L9s z+degIn G T.outerHigh9 z+T.outerP9 z := by
  unfold vertexPrice9 outerW9 outerP9
  rw [T.t1_neighbor_weight K]
  omega

def t1LL : ℕ := ∑ z∈T.L9s,degIn G T.L9s z
def t1ZZ : ℕ := ∑ z∈T.Z9s,degIn G T.Z9s z
def t1HighInc : ℕ := ∑ z∈T.outerHigh9,degIn G T.L9s z

theorem t1_LL_ZZ : T.t1LL=T.t1ZZ+2 := by
  have hL : (∑ z∈T.L9s,(degIn G T.L9s z+degIn G T.Z9s z))=20 := by
    rw [sum_congr rfl (fun z hz=>T.t1_outer_degree_L K hz)]
    simp [T.t1_L_card K]
  have hZ : (∑ z∈T.Z9s,(degIn G T.L9s z+degIn G T.Z9s z))=18 := by
    rw [sum_congr rfl (fun z hz=>T.t1_outer_degree_Z K hz)]
    simp [T.t1_Z_card K]
  rw [sum_add_distrib,degIn_symm G T.L9s T.Z9s] at hL
  rw [sum_add_distrib] at hZ
  change T.t1LL+_ =20 at hL
  change _+T.t1ZZ=18 at hZ
  omega

theorem t1_cost_exact : (∑ z∈T.O9s,degIn G T.X9s z*
        (∑ y∈G.neighborFinset z∩T.O9s,(T.directLabels9 y).card))=
      T.t1LL+T.t1HighInc := by
  classical
  rw [←T.t1_outer_partition K,sum_union (T.t1_outer_disjoint K)]
  -- Restore the ambient outer set in the two nested neighbor sums.
  have hO := T.t1_outer_partition K
  simp only [hO]
  have hl : ∀ z∈T.L9s,
      degIn G T.X9s z*(∑ y∈G.neighborFinset z∩T.O9s,(T.directLabels9 y).card)=
        degIn G T.L9s z+degIn G T.outerHigh9 z := by
    intro z hz
    have hq := T.t1_L_q K hz
    change degIn G T.X9s z=1 at hq
    rw [hq,one_mul]
    exact T.t1_neighbor_weight K z
  have hz : ∀ z∈T.Z9s,
      degIn G T.X9s z*(∑ y∈G.neighborFinset z∩T.O9s,(T.directLabels9 y).card)=0 := by
    intro z hz
    have hq := T.t1_Z_q K hz
    change degIn G T.X9s z=0 at hq
    rw [hq,zero_mul]
  rw [sum_congr rfl hl,sum_congr rfl hz,sum_const_zero,add_zero,sum_add_distrib,
    degIn_symm G T.L9s T.outerHigh9]
  rfl

theorem t1_LL_bound : T.t1LL+T.t1HighInc≤5 := by
  have h := T.outer9_full_slack K.hc K.hg K.hm K.hf
  rw [K.hs,K.hT,T.t1_cost_exact K] at h
  omega

theorem t1_LL_cases : T.t1LL=2 ∨ T.t1LL=4 := by
  obtain ⟨n,hn⟩ := degIn_even9 (G:=G) T.L9s
  change T.t1LL=2*n at hn
  have h := T.t1_LL_ZZ K
  have hle := T.t1_LL_bound K
  omega

#print axioms degIn_even9
#print axioms Cycle9Frame.t1_L_partition
#print axioms Cycle9Frame.t1_neighbor_weight
#print axioms Cycle9Frame.t1_price_formula
#print axioms Cycle9Frame.t1_LL_ZZ
#print axioms Cycle9Frame.t1_cost_exact
#print axioms Cycle9Frame.t1_LL_bound
#print axioms Cycle9Frame.t1_LL_cases
end Cycle9Frame
end Erdos934Subcubic
