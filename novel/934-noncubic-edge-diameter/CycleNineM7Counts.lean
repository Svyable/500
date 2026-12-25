/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Actual spoke multiplicity and seven-spoke degree/saturation ledger.
-/
import CycleNineExactTariff
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace Cycle9Frame
variable (T : Cycle9Frame G)

def rawFiber9 (x : V) : Finset (Fin 9) :=
  univ.filter fun i=>T.X i=x

theorem rawFiber9_card (hc : CubicOnSupport G) (hg : GirthSix G) {x : V}
    (hx : x∈T.X9s) : (T.rawFiber9 x).card=degIn G T.C9s x := by
  have he : (T.rawFiber9 x).image T.C=G.neighborFinset x∩T.C9s := by
    ext y
    constructor
    · intro hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      have hxi := (mem_filter.mp hi).2
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hxi ▸ (T.CX i).symm),T.C9s_mem i⟩
    · intro hy
      obtain ⟨ha,hc0⟩ := mem_inter.mp hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hc0
      have hN : x∈G.neighborFinset (T.C i)∩T.X9s :=
        mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp ha).symm,hx⟩
      rw [T.cycle9_spoke_neighbor hc hg] at hN
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(mem_singleton.mp hN).symm⟩,rfl⟩
  rw [←card_image_of_injective _ T.C.injective,he]
  rfl

theorem spoke_cycle_card_le_two9 (hc : CubicOnSupport G) (hg : GirthSix G) {x : V}
    (hx : x∈T.X9s) : degIn G T.C9s x≤2 := by
  rw [←T.rawFiber9_card hc hg hx]
  by_contra! h
  let A := T.rawFiber9 x
  have hA : 2<A.card := h
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0<A.card)
  have hAi := card_erase_of_mem hi
  obtain ⟨j,hj⟩ := card_pos.mp (by omega : 0<(A.erase i).card)
  have hAj := card_erase_of_mem hj
  obtain ⟨k,hk⟩ := card_pos.mp (by omega : 0<((A.erase i).erase j).card)
  obtain ⟨hji,hj0⟩ := mem_erase.mp hj
  obtain ⟨hkj,hk0⟩ := mem_erase.mp hk
  obtain ⟨hki,hk1⟩ := mem_erase.mp hk0
  have h1 : T.X i=x := (mem_filter.mp hi).2
  have h2 : T.X j=x := (mem_filter.mp hj0).2
  have h3 : T.X k=x := (mem_filter.mp hk1).2
  exact T.no_three_shared_spokes hc hg hji.symm hki.symm hkj.symm
    (h1.trans h2.symm) (h1.trans h3.symm)

theorem double_spoke_radius9 : ∀ i j k : Fin 9,cyclicDist9 i j=4→
    cyclicDist9 i k≤2 ∨ cyclicDist9 j k≤2 := by decide +kernel

/-- Every actual direct spoke edge has singleton labels at both
endpoints: a double label's radius-two arcs cover the full C9. -/
theorem direct_spoke_single9 (hc : CubicOnSupport G) (hg : GirthSix G) {x y : V}
    (hx : x∈T.X9s) (hy : y∈T.X9s) (he : G.Adj x y) : degIn G T.C9s x=1 := by
  have hpos := T.spoke_cycle_positive9 hx
  have hle := T.spoke_cycle_card_le_two9 hc hg hx
  by_contra hne
  have htwo : degIn G T.C9s x=2 := by omega
  let A := T.rawFiber9 x
  have hA : A.card=2 := (T.rawFiber9_card hc hg hx).trans htwo
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0<A.card)
  obtain ⟨j,hj⟩ := card_pos.mp (by rw [card_erase_of_mem hi,hA]; decide)
  obtain ⟨hji,hj0⟩ := mem_erase.mp hj
  have hi0 : T.X i=x := (mem_filter.mp hi).2
  have hj1 : T.X j=x := (mem_filter.mp hj0).2
  obtain ⟨k,_,hk⟩ := mem_image.mp hy
  have hdist := T.shared_spoke_distance_four hc hg hji.symm (hi0.trans hj1.symm)
  have hiD : 3≤cyclicDist9 i k := T.direct_spoke_distance hc hg (hi0.symm ▸ hk.symm ▸ he)
  have hjD : 3≤cyclicDist9 j k := T.direct_spoke_distance hc hg (hj1.symm ▸ hk.symm ▸ he)
  rcases double_spoke_radius9 i j k hdist with h|h <;> omega

theorem raw_budget_exact9 (hc : CubicOnSupport G) (hg : GirthSix G) :
    (∑ z∈T.O9s,(T.directLabels9 z).card)+(∑ r∈T.X9s,degIn G T.X9s r)=2*T.X9s.card := by
  rw [T.raw_label_total9,T.weighted_spoke_sum9 hc hg (degIn G T.O9s),←sum_add_distrib]
  have hloc : ∀ r∈T.X9s,degIn G T.C9s r*degIn G T.O9s r+degIn G T.X9s r=2 := by
    intro r hr
    have h := T.spoke_degree_partition9 hc hg hr
    have hpos := T.spoke_cycle_positive9 hr
    have hle := T.spoke_cycle_card_le_two9 hc hg hr
    by_cases hd : degIn G T.X9s r=0
    · have hcases : degIn G T.C9s r=1 ∨ degIn G T.C9s r=2 := by omega
      rcases hcases with h1|h2
      · rw [h1,hd]; omega
      · rw [h2,hd]; omega
    · obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0<degIn G T.X9s r)
      have hc1 := T.direct_spoke_single9 hc hg hr (mem_inter.mp hy).2
        ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)
      rw [hc1]
      omega
  rw [sum_congr rfl hloc]
  simp [Nat.mul_comm]

/-- Actual outside-to-spoke incidence total; it is not the
raw cycle-label mass. -/
theorem outside_spoke_degree_total9 (hc : CubicOnSupport G) (hg : GirthSix G) :
    (∑ z∈T.O9s,degIn G T.X9s z)+(∑ x∈T.X9s,degIn G T.X9s x)+9=3*T.X9s.card := by
  rw [degIn_symm G T.O9s T.X9s]
  have hS : (∑ x∈T.X9s,(degIn G T.C9s x+degIn G T.X9s x+degIn G T.O9s x))=
      3*T.X9s.card := by
    rw [sum_congr rfl (fun x hx=>T.spoke_degree_partition9 hc hg hx)]
    simp [Nat.mul_comm]
  rw [sum_add_distrib,sum_add_distrib,T.cycle9_spoke_incidence hc hg] at hS
  omega

/-- A nonzero ordered incidence sum on any undirected graph is
at least two. We need only this parity boundary when T≤2. -/
theorem direct_spoke_count_zero_or_ge_two9 :
    (∑ x∈T.X9s,degIn G T.X9s x)=0 ∨
      2≤∑ x∈T.X9s,degIn G T.X9s x := by
  classical
  by_cases h : (∑ x∈T.X9s,degIn G T.X9s x)=0
  · exact Or.inl h
  · right
    have hex : ∃ x∈T.X9s,0<degIn G T.X9s x := by
      by_contra! hn
      have hz : ∀ x∈T.X9s,degIn G T.X9s x=0 := by intro x hx; have hh := hn x hx; omega
      apply h
      rw [sum_congr rfl hz]
      simp
    obtain ⟨x,hx,hx0⟩ := hex
    obtain ⟨y,hy⟩ := card_pos.mp hx0
    obtain ⟨he,hy0⟩ := mem_inter.mp hy
    have hxy : G.Adj x y := (G.mem_neighborFinset _ _).mp he
    have hy1 : 0<degIn G T.X9s y := card_pos.mpr ⟨x,mem_inter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr hxy.symm,hx⟩⟩
    have hle : (∑ z∈({x,y}:Finset V),degIn G T.X9s z)≤∑ z∈T.X9s,degIn G T.X9s z :=
      sum_le_sum_of_subset_of_nonneg (by intro z hz; simp only [mem_insert,mem_singleton] at hz; rcases hz with rfl|rfl; exact hx; exact hy0)
        (fun _ _ _=>Nat.zero_le _)
    rw [sum_pair hxy.ne] at hle
    omega

/-- Seven-spoke arithmetic: direct-spoke edges are zero or one,
no three-parent child survives, and the number of two-parent
children is at most two (zero when one direct edge exists). -/
theorem seven_spoke_multiplicity9 (hc : CubicOnSupport G) (hg : GirthSix G)
    (hm : G.edgeFinset.card=48) (hf : ¬HasFarEdges G 4) (hs : T.X9s.card=7) :
    ((∑ x∈T.X9s,degIn G T.X9s x)=0 ∨ (∑ x∈T.X9s,degIn G T.X9s x)=2) ∧
    (∀ z∈T.O9s,degIn G T.X9s z≤2) ∧
    16*(T.O9s.filter (fun z=>degIn G T.X9s z=2)).card+
      17*(∑ x∈T.X9s,degIn G T.X9s x)≤44 := by
  classical
  have H := T.outer9_full_slack hc hg hm hf
  rw [hs] at H
  have hT := T.direct_spoke_count_zero_or_ge_two9
  have ht : (∑ x∈T.X9s,degIn G T.X9s x)=0 ∨ (∑ x∈T.X9s,degIn G T.X9s x)=2 := by omega
  have hcap : ∀ z∈T.O9s,degIn G T.X9s z≤2 := by
    intro z hz
    by_contra! h
    have hl := T.triple_parent_loss9 z h
    have hle := single_le_sum (f:=fun z=>(degIn G T.X9s z-1)*(T.directLabels9 z).card)
      (fun _ _=>Nat.zero_le _) hz
    omega
  let A := T.O9s.filter fun z=>degIn G T.X9s z=2
  have h1 : ∀ z∈A,2≤(degIn G T.X9s z-1)*(T.directLabels9 z).card := by
    intro z hz
    exact T.multi_parent_loss9 z (by rw [(mem_filter.mp hz).2])
  have hS := sum_le_sum h1
  have hS' : 2*A.card≤∑ z∈A,(degIn G T.X9s z-1)*(T.directLabels9 z).card := by
    simpa [Nat.mul_comm] using hS
  have hle : (∑ z∈A,(degIn G T.X9s z-1)*(T.directLabels9 z).card)≤
      ∑ z∈T.O9s,(degIn G T.X9s z-1)*(T.directLabels9 z).card :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>Nat.zero_le _)
  refine ⟨ht,hcap,?_⟩
  change 16*A.card+17*(∑ x∈T.X9s,degIn G T.X9s x)≤44
  omega

/-- Exact cardinality/degree counts used by the m7 structural
proof. T is the ordered spoke-edge count, r the two-parent
outside count. -/
theorem seven_spoke_counts9 (hc : CubicOnSupport G) (hg : GirthSix G)
    (hm : G.edgeFinset.card=48) (hf : ¬HasFarEdges G 4) (hs : T.X9s.card=7) :
    T.O9s.card=16 ∧
    (T.O9s.filter fun z=>degIn G T.X9s z=1).card+
      2*(T.O9s.filter fun z=>degIn G T.X9s z=2).card+
      (∑ x∈T.X9s,degIn G T.X9s x)=12 ∧
    T.Z9s.card=4+(∑ x∈T.X9s,degIn G T.X9s x)+
      (T.O9s.filter fun z=>degIn G T.X9s z=2).card := by
  classical
  let A := T.O9s.filter fun z=>degIn G T.X9s z=1
  let B := T.O9s.filter fun z=>degIn G T.X9s z=2
  have H := T.seven_spoke_multiplicity9 hc hg hm hf hs
  have hO := T.O9_card hc hg hm
  have hD := T.outside_spoke_degree_total9 hc hg
  rw [hs] at hO hD
  have hpart : A∪B=T.L9s := by
    ext z
    simp only [A,B,L9s,mem_union,mem_filter]
    constructor
    · rintro (⟨ho,hq⟩|⟨ho,hq⟩)
      · exact ⟨ho,by omega⟩
      · exact ⟨ho,by omega⟩
    · rintro ⟨ho,hq⟩
      have hc2 := H.2.1 z ho
      have he : degIn G T.X9s z=1 ∨ degIn G T.X9s z=2 := by omega
      rcases he with h|h
      · exact Or.inl ⟨ho,h⟩
      · exact Or.inr ⟨ho,h⟩
  have hdis : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    have h1 := (mem_filter.mp hz).2
    have h2 := (mem_filter.mp hz').2
    omega
  have hcard : A.card+B.card=T.L9s.card := by rw [←card_union_of_disjoint hdis,hpart]
  have hsumE := sum_filter_le_of_zero T.O9s (degIn G T.X9s) (fun z=>0<degIn G T.X9s z)
    (fun z hz h=>by omega)
  change (∑ z∈T.O9s,degIn G T.X9s z)=∑ z∈T.L9s,degIn G T.X9s z at hsumE
  rw [←hpart,sum_union hdis] at hsumE
  have hA : (∑ z∈A,degIn G T.X9s z)=A.card := by
    rw [sum_congr rfl (fun z hz=>(mem_filter.mp hz).2)]
    simp
    rfl
  have hB : (∑ z∈B,degIn G T.X9s z)=2*B.card := by
    rw [sum_congr rfl (fun z hz=>(mem_filter.mp hz).2)]
    simp [Nat.mul_comm]
    rfl
  rw [hA,hB] at hsumE
  have hZ := T.Z9L9_card
  refine ⟨by omega,?_⟩
  change A.card+2*B.card+(∑ x∈T.X9s,degIn G T.X9s x)=12 ∧
    T.Z9s.card=4+(∑ x∈T.X9s,degIn G T.X9s x)+B.card
  omega

#print axioms rawFiber9_card
#print axioms spoke_cycle_card_le_two9
#print axioms double_spoke_radius9
#print axioms direct_spoke_single9
#print axioms raw_budget_exact9
#print axioms outside_spoke_degree_total9
#print axioms direct_spoke_count_zero_or_ge_two9
#print axioms seven_spoke_multiplicity9
#print axioms seven_spoke_counts9
end Cycle9Frame
end Erdos934Subcubic
