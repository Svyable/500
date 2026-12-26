/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Actual whole-outer-edge Boolean and exact priced-incidence tariffs.
These are the two finite-search pruning rules of check-c9-tariff-48.mjs.
-/
import CycleNineSpokeBudget
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace Cycle9Frame
variable (T : Cycle9Frame G)

/-- Summing a vertex-price inequality over actual outer edges
in both orientations. -/
theorem outer_vertex_price_sum9 (b : V→ℕ) (k : ℕ)
    (h : ∀ u∈T.O9s,∀ v∈T.O9s,G.Adj u v→k≤b u+b v) :
    k*(∑ z∈T.O9s,degIn G T.O9s z)≤2*∑ z∈T.O9s,degIn G T.O9s z*b z := by
  classical
  let B := T.O9s
  let d := fun z : V=>degIn G B z
  have hloc : ∀ u∈B,k*d u≤∑ v∈G.neighborFinset u∩B,(b u+b v) := by
    intro u hu
    have hh := sum_le_sum (fun v hv=>h u hu v (mem_inter.mp hv).2
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp hv).1))
    simpa [d,B,degIn,Nat.mul_comm] using hh
  have hs := sum_le_sum hloc
  have he : ∀ u : V,(∑ v∈G.neighborFinset u∩B,(b u+b v))=
      d u*b u+∑ v∈G.neighborFinset u∩B,b v := by
    intro u
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    rfl
  simp_rw [he] at hs
  rw [←mul_sum,sum_add_distrib,weighted_incidence9 (G:=G) B B b] at hs
  change k*(∑ u∈B,d u)≤(∑ u∈B,d u*b u)+(∑ u∈B,d u*b u) at hs
  change k*(∑ u∈B,d u)≤2*(∑ u∈B,d u*b u)
  omega

theorem thirdCover_le_direct9 (i : Fin 9) (z : V) :
    (T.thirdCover9 i z).toNat≤(T.directCover9 i z).toNat := by
  cases h : T.thirdCover9 i z
  · simp
  · obtain ⟨k,hk,hk'⟩ := (T.thirdCover9_spec i z).mp h
    have hslot : k=i-1 ∨ k=i ∨ k=i+1 ∨ k=i+2 := by
      rcases hk' with h'|h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inl h'))
    have hD : T.directCover9 i z=true :=
      (T.directCover9_spec i z).mpr (Or.inl ⟨k,hk,hslot⟩)
    simp [hD]

/-- For a single cycle edge, raw overlapping arcs at one site
are charged as a Boolean flag, not their multiplicity. -/
theorem outer9_boolean_global_charge (hc : CubicOnSupport G)
    (hf : ¬HasFarEdges G 4) (i : Fin 9) :
    (∑ z∈T.O9s,degIn G T.O9s z)≤
      2*(∑ z∈T.O9s,degIn G T.O9s z*(T.directCover9 i z).toNat)+
      4*(∑ z∈T.O9s,degIn G T.O9s z*(T.thirdCover9 i z).toNat) := by
  classical
  let B := T.O9s
  let d := fun z : V=>degIn G B z
  let f := fun z : V=>(T.directCover9 i z).toNat
  let g := fun z : V=>(T.thirdCover9 i z).toNat
  let a := fun z : V=>f z-g z
  let M := fun z : V=>∑ y∈G.neighborFinset z∩B,g y
  let b := fun z : V=>a z+M z
  have ha : ∀ z,a z+g z=f z := fun z=>Nat.sub_add_cancel (T.thirdCover_le_direct9 i z)
  have hloc : ∀ u∈B,∀ v∈B,G.Adj u v→1≤b u+b v := by
    intro u hu v hv he
    have h := T.outer9_edge_flag_charge hf hu hv he i
    have h1 : v∈G.neighborFinset u∩B := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he,hv⟩
    have h2 : u∈G.neighborFinset v∩B := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he.symm,hu⟩
    have hs1 := sum_erase_add (G.neighborFinset u∩B) g h1
    have hs2 := sum_erase_add (G.neighborFinset v∩B) g h2
    change (∑ y∈T.thirdNeighbors9 u v,g y)+g v=M u at hs1
    change (∑ y∈T.thirdNeighbors9 v u,g y)+g u=M v at hs2
    change 1≤f u+f v+(∑ y∈T.thirdNeighbors9 u v,g y)+
      (∑ y∈T.thirdNeighbors9 v u,g y) at h
    have hu' := ha u
    have hv' := ha v
    change 1≤a u+M u+(a v+M v)
    omega
  have H := T.outer_vertex_price_sum9 b 1 hloc
  change 1*(∑ z∈B,d z)≤2*(∑ z∈B,d z*b z) at H
  have hdec : ∀ z,d z*b z=d z*a z+d z*M z := by intro z; exact mul_add _ _ _
  simp_rw [hdec] at H
  rw [sum_add_distrib] at H
  have hM := sum_le_sum (fun z (hz : z∈B)=>Nat.mul_le_mul_right (M z) (T.outside9_degree_le hc hz))
  rw [←mul_sum] at hM
  change (∑ z∈B,d z*M z)≤3*(∑ z∈B,M z) at hM
  have hM' : (∑ z∈B,M z)=∑ z∈B,d z*g z := weighted_incidence9 (G:=G) B B g
  rw [hM'] at hM
  have hF : (∑ z∈B,d z*a z)+(∑ z∈B,d z*g z)=∑ z∈B,d z*f z := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro z hz
    rw [←mul_add,ha]
  change (∑ z∈B,d z)≤2*(∑ z∈B,d z*f z)+4*(∑ z∈B,d z*g z)
  omega

/-- Exact cost slack, before rounding all label-bearing degrees
down to two. The nonnegative term on the left is the sum over
unordered outer edges of q_u*l_v+q_v*l_u, counted once. -/
theorem outer9_exact_cost_budget (hc : CubicOnSupport G) (hg : GirthSix G)
    (hf : ¬HasFarEdges G 4) :
    5*(∑ z∈T.O9s,degIn G T.O9s z)+
      2*(∑ z∈T.O9s,(degIn G T.X9s z*
        (∑ y∈G.neighborFinset z∩T.O9s,(T.directLabels9 y).card)))≤
      8*(∑ z∈T.O9s,degIn G T.O9s z*(T.directLabels9 z).card)+
      2*(∑ z∈T.O9s,degIn G T.O9s z*(T.spokePathLabels9 z).card) := by
  classical
  let B := T.O9s
  let d := fun z : V=>degIn G B z
  let q := fun z : V=>degIn G T.X9s z
  let l := fun z : V=>(T.directLabels9 z).card
  let p := fun z : V=>(T.spokePathLabels9 z).card
  let M := fun z : V=>∑ y∈G.neighborFinset z∩B,l y
  let b := T.vertexPrice9
  have H := T.outer_vertex_price_sum9 b 5 (fun u hu v hv he=>T.outer9_edge_price hf hu hv he)
  change 5*(∑ z∈B,d z)≤2*(∑ z∈B,d z*b z) at H
  have he : ∀ z,d z*b z=d z*l z+d z*M z+d z*p z := by
    intro z
    change d z*(l z+M z+p z)=_
    rw [mul_add,mul_add]
  simp_rw [he,sum_add_distrib] at H
  have hdeg : ∀ z∈B,d z+q z=3 := by
    intro z hz
    have h := T.active_degree_partition9 hc hg (mem_sdiff.mp hz).1
    rw [T.outside_no_cycle9 hz,zero_add] at h
    change q z+d z=3 at h
    omega
  have hM : (∑ z∈B,d z*M z)+(∑ z∈B,q z*M z)=3*(∑ z∈B,M z) := by
    rw [←sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro z hz
    rw [←add_mul,hdeg z hz]
  have hM' : (∑ z∈B,M z)=∑ z∈B,d z*l z := weighted_incidence9 (G:=G) B B l
  rw [hM'] at hM
  change 5*(∑ z∈B,d z)+2*(∑ z∈B,q z*M z)≤
    8*(∑ z∈B,d z*l z)+2*(∑ z∈B,d z*p z)
  omega


/-- Raw labels project onto the actual distinct-spoke neighbors. -/
theorem raw_label_image9 (z : V) :
    (T.directLabels9 z).image T.X=G.neighborFinset z∩T.X9s := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (T.mem_directLabels9.mp hi).symm,T.X9s_mem i⟩
  · intro hx
    obtain ⟨he,hX⟩ := mem_inter.mp hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hX
    exact mem_image.mpr ⟨i,T.mem_directLabels9.mpr ((G.mem_neighborFinset _ _).mp he).symm,rfl⟩

theorem raw_label_ge_spokes9 (z : V) :
    degIn G T.X9s z≤(T.directLabels9 z).card := by
  unfold degIn
  rw [←T.raw_label_image9]
  exact card_image_le

theorem raw_label_zero_of_no_spoke9 {z : V} (h : degIn G T.X9s z=0) :
    (T.directLabels9 z).card=0 := by
  by_contra! hpos
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0<(T.directLabels9 z).card)
  have hp : 0<degIn G T.X9s z := card_pos.mpr ⟨T.X i,
    mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (T.mem_directLabels9.mp hi).symm,T.X9s_mem i⟩⟩
  omega

/-- Keep the full multiplicity and adjacent-label slack instead
of rounding every degree to two. The direct-spoke sum is ordered.
For m=7 this leaves exactly 44−17T units, hence at most two
multi-parent vertices if T=0 and none if T=2. -/
theorem outer9_full_slack (hc : CubicOnSupport G) (hg : GirthSix G)
    (hm : G.edgeFinset.card=48) (hf : ¬HasFarEdges G 4) :
    390+17*(∑ x∈T.X9s,degIn G T.X9s x)+
      2*(∑ z∈T.O9s,(degIn G T.X9s z*
        (∑ y∈G.neighborFinset z∩T.O9s,(T.directLabels9 y).card)))+
      8*(∑ z∈T.O9s,(degIn G T.X9s z-1)*(T.directLabels9 z).card)≤
      62*T.X9s.card := by
  classical
  let B := T.O9s
  let d := fun z : V=>degIn G B z
  let q := fun z : V=>degIn G T.X9s z
  let l := fun z : V=>(T.directLabels9 z).card
  let p := fun z : V=>(T.spokePathLabels9 z).card
  let M := fun z : V=>∑ y∈G.neighborFinset z∩B,l y
  have hBudget := T.outer9_exact_cost_budget hc hg hf
  change 5*(∑ z∈B,d z)+2*(∑ z∈B,q z*M z)≤
    8*(∑ z∈B,d z*l z)+2*(∑ z∈B,d z*p z) at hBudget
  have hR := T.raw_budget9 hc hg
  change (∑ z∈B,l z)+(∑ x∈T.X9s,degIn G T.X9s x)≤2*T.X9s.card at hR
  have hP := T.spoke_path_budget9 hc hg
  change (∑ z∈B,p z)≤∑ x∈T.X9s,degIn G T.X9s x at hP
  have hD := T.outer9_degree_total hc hg hm
  change (∑ z∈B,d z)+6*T.X9s.card=78+(∑ x∈T.X9s,degIn G T.X9s x) at hD
  have hloss : (∑ z∈B,d z*l z)+(∑ z∈B,(q z-1)*l z)=2*(∑ z∈B,l z) := by
    rw [←sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro z hz
    by_cases hq : q z=0
    · have hl := T.raw_label_zero_of_no_spoke9 hq
      change l z=0 at hl
      simp [hl]
    · have hdeg := T.active_degree_partition9 hc hg (mem_sdiff.mp hz).1
      rw [T.outside_no_cycle9 hz,zero_add] at hdeg
      change q z+d z=3 at hdeg
      rw [←add_mul]
      have he : d z+(q z-1)=2 := by omega
      rw [he]
  have hp : ∀ z∈B,d z*p z≤2*p z := by
    intro z hz
    by_cases h : p z=0
    · simp [h]
    · exact Nat.mul_le_mul_right _ (T.outer9_path_degree_cap hc z (by change 0<p z; omega))
  have hps := sum_le_sum hp
  rw [←mul_sum] at hps
  change 390+17*(∑ x∈T.X9s,degIn G T.X9s x)+2*(∑ z∈B,q z*M z)+
    8*(∑ z∈B,(q z-1)*l z)≤62*T.X9s.card
  omega

/-- Any multi-spoke outer vertex spends at least 16 units of
the exact slack; a triple-spoke vertex spends at least 48. -/
theorem multi_parent_loss9 (z : V) (h : 2≤degIn G T.X9s z) :
    2≤(degIn G T.X9s z-1)*(T.directLabels9 z).card := by
  have hl := T.raw_label_ge_spokes9 z
  have h1 : 1≤degIn G T.X9s z-1 := by omega
  simpa only [one_mul] using Nat.mul_le_mul h1 (h.trans hl)

theorem triple_parent_loss9 (z : V) (h : 3≤degIn G T.X9s z) :
    6≤(degIn G T.X9s z-1)*(T.directLabels9 z).card := by
  have hl := T.raw_label_ge_spokes9 z
  have h1 : 2≤degIn G T.X9s z-1 := by omega
  have hh := Nat.mul_le_mul h1 (h.trans hl)
  exact hh

#print axioms outer_vertex_price_sum9
#print axioms thirdCover_le_direct9
#print axioms outer9_boolean_global_charge
#print axioms outer9_exact_cost_budget
#print axioms raw_label_image9
#print axioms raw_label_ge_spokes9
#print axioms raw_label_zero_of_no_spoke9
#print axioms outer9_full_slack
#print axioms multi_parent_loss9
#print axioms triple_parent_loss9
end Cycle9Frame
end Erdos934Subcubic
