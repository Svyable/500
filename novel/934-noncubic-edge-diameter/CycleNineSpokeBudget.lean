/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Actual 48-edge C9 parity budget, including direct spoke links.
-/
import CycleNineOuterParity
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace Cycle9Frame
variable (T : Cycle9Frame G)

theorem active_partition9 (_hc : CubicOnSupport G) (_hg : GirthSix G) :
    T.C9s∪T.X9s∪T.O9s=active G := by
  change T.CX9∪T.O9s=_
  ext x
  constructor
  · intro hx
    rcases mem_union.mp hx with hx|hx
    · exact T.CX9_active hx
    · exact (mem_sdiff.mp hx).1
  · intro hx
    by_cases h : x∈T.CX9
    · exact mem_union.mpr (Or.inl h)
    · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hx,h⟩))

theorem active_degree_partition9 (hc : CubicOnSupport G) (hg : GirthSix G) {y : V}
    (hy : y∈active G) : degIn G T.C9s y+degIn G T.X9s y+degIn G T.O9s y=3 := by
  have hd := active_degree G hc hy
  have hd1 := T.C9X9_disjoint hc hg
  have hd2 : Disjoint (T.C9s∪T.X9s) T.O9s := by
    rw [Finset.disjoint_left]
    intro x hx ho
    exact (mem_sdiff.mp ho).2 hx
  rw [←degIn_partition G _ _ _ hd1,←degIn_partition G _ _ _ hd2,T.active_partition9 hc hg]
  unfold degIn
  have he : G.neighborFinset y∩active G=G.neighborFinset y := by
    apply inter_eq_left.mpr
    intro z hz
    exact adj_active G ((G.mem_neighborFinset _ _).mp hz)
  rw [he,hd]

theorem outside_no_cycle9 {y : V} (hy : y∈T.O9s) :
    degIn G T.C9s y=0 := by
  unfold degIn
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨h1,h2⟩ := mem_inter.mp hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp h2
  exact (mem_sdiff.mp hy).2 (T.C9_step_core ((G.mem_neighborFinset _ _).mp h1).symm)

theorem spoke_cycle_positive9 {x : V} (hx : x∈T.X9s) : 0<degIn G T.C9s x := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact card_pos.mpr ⟨T.C i,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (T.CX i).symm,T.C9s_mem i⟩⟩

theorem spoke_degree_partition9 (hc : CubicOnSupport G) (hg : GirthSix G) {x : V}
    (hx : x∈T.X9s) : degIn G T.C9s x+degIn G T.X9s x+degIn G T.O9s x=3 := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact T.active_degree_partition9 hc hg (adj_active G (T.CX i))

/-- Sum any function of cycle-labelled spokes by actual spoke
multiplicity. This is the exact raw-label normalization. -/
theorem weighted_spoke_sum9 (hc : CubicOnSupport G) (hg : GirthSix G) (f : V→ℕ) :
    (∑ i : Fin 9,f (T.X i))=∑ x∈T.X9s,degIn G T.C9s x*f x := by
  classical
  have he := weighted_incidence9 (G:=G) T.C9s T.X9s f
  have hleft : (∑ c∈T.C9s,∑ y∈G.neighborFinset c∩T.X9s,f y)=
      ∑ i : Fin 9,f (T.X i) := by
    change (∑ c∈univ.image T.C,∑ y∈G.neighborFinset c∩T.X9s,f y)=_
    rw [sum_image]
    · apply sum_congr rfl
      intro i hi
      rw [T.cycle9_spoke_neighbor hc hg,sum_singleton]
    · intro i hi j hj he
      exact T.C.injective he
  rwa [hleft] at he

theorem raw_label_total9 :
    (∑ z∈T.O9s,(T.directLabels9 z).card)=∑ i : Fin 9,degIn G T.O9s (T.X i) := by
  classical
  have hcard : ∀ z : V,(T.directLabels9 z).card=
      ∑ i : Fin 9,if G.Adj (T.X i) z then 1 else 0 := by
    intro z
    rw [←sum_filter]
    change (T.directLabels9 z).card=∑ _∈T.directLabels9 z,(1:ℕ)
    simp
  simp_rw [hcard]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [←sum_filter]
  have he : T.O9s.filter (fun z=>G.Adj (T.X i) z)=G.neighborFinset (T.X i)∩T.O9s := by
    ext z
    simp [G.mem_neighborFinset,and_comm]
  rw [he]
  simp [degIn]

theorem raw_spoke_label_total9 (hc : CubicOnSupport G) (hg : GirthSix G) (x : V) :
    (T.directLabels9 x).card=∑ r∈G.neighborFinset x∩T.X9s,degIn G T.C9s r := by
  classical
  have hcard : (T.directLabels9 x).card=∑ i : Fin 9,if G.Adj (T.X i) x then 1 else 0 := by
    rw [←sum_filter]
    change (T.directLabels9 x).card=∑ _∈T.directLabels9 x,(1:ℕ)
    simp
  rw [hcard,T.weighted_spoke_sum9 hc hg (fun r=>if G.Adj r x then 1 else 0)]
  have he : ∀ r : V,degIn G T.C9s r*(if G.Adj r x then 1 else 0)=
      if G.Adj r x then degIn G T.C9s r else 0 := by
    intro r
    by_cases h : G.Adj r x <;> simp [h]
  simp_rw [he]
  rw [←sum_filter]
  have hN : T.X9s.filter (fun r=>G.Adj r x)=G.neighborFinset x∩T.X9s := by
    ext r
    simp only [mem_filter,mem_inter,G.mem_neighborFinset]
    exact ⟨fun h=>⟨h.2.symm,h.1⟩,fun h=>⟨h.2,h.1.symm⟩⟩
  rw [hN]

/-- Actual raw labels plus oriented direct-spoke incidences
cost at most two per distinct spoke. -/
theorem raw_budget9 (hc : CubicOnSupport G) (hg : GirthSix G) :
    (∑ z∈T.O9s,(T.directLabels9 z).card)+(∑ r∈T.X9s,degIn G T.X9s r)≤2*T.X9s.card := by
  rw [T.raw_label_total9,T.weighted_spoke_sum9 hc hg (degIn G T.O9s),←sum_add_distrib]
  have hb : ∀ r∈T.X9s,degIn G T.C9s r*degIn G T.O9s r+degIn G T.X9s r≤2 := by
    intro r hr
    have h := T.spoke_degree_partition9 hc hg hr
    have hpos := T.spoke_cycle_positive9 hr
    have hcases : degIn G T.C9s r=1 ∨ degIn G T.C9s r=2 ∨ degIn G T.C9s r=3 := by omega
    rcases hcases with h1|h2|h3
    · rw [h1]; omega
    · rw [h2]; omega
    · rw [h3]; omega
  have h := sum_le_sum hb
  simpa [Nat.mul_comm] using h

/-- A distinct path label has at least one actual intermediate
spoke; count all such witnesses to get an upper bound. -/
theorem spoke_path_label_bound9 (y : V) :
    (T.spokePathLabels9 y).card≤∑ r∈G.neighborFinset y∩T.X9s,(T.directLabels9 r).card := by
  classical
  let A := G.neighborFinset y∩T.X9s
  have hs : T.spokePathLabels9 y⊆A.biUnion T.directLabels9 := by
    intro i hi
    obtain ⟨r,hr,he⟩ := T.mem_spokePathLabels9.mp hi
    exact mem_biUnion.mpr ⟨T.X r,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he.symm,T.X9s_mem r⟩,
      T.mem_directLabels9.mpr hr⟩
  exact (card_le_card hs).trans card_biUnion_le

/-- Each actual direct-spoke edge pays at most two weighted
outside incidences in total, including the case of a double
spoke. No assumption that direct edges join singletons. -/
theorem direct_spoke_path_pair_cap9 (hc : CubicOnSupport G) (hg : GirthSix G)
    {x y : V} (hx : x∈T.X9s) (hy : y∈T.X9s) (he : G.Adj x y) :
    degIn G T.O9s x*degIn G T.C9s y+
      degIn G T.O9s y*degIn G T.C9s x≤2 := by
  have hx3 := T.spoke_degree_partition9 hc hg hx
  have hy3 := T.spoke_degree_partition9 hc hg hy
  have hx1 := T.spoke_cycle_positive9 hx
  have hy1 := T.spoke_cycle_positive9 hy
  have hxd : 0<degIn G T.X9s x := card_pos.mpr ⟨y,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he,hy⟩⟩
  have hyd : 0<degIn G T.X9s y := card_pos.mpr ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he.symm,hx⟩⟩
  have hxc : degIn G T.C9s x=1 ∨ degIn G T.C9s x=2 := by omega
  have hyc : degIn G T.C9s y=1 ∨ degIn G T.C9s y=2 := by omega
  rcases hxc with hx'|hx' <;> rcases hyc with hy'|hy' <;> rw [hx',hy'] <;> omega

theorem spoke_path_budget9 (hc : CubicOnSupport G) (hg : GirthSix G) :
    (∑ z∈T.O9s,(T.spokePathLabels9 z).card)≤∑ r∈T.X9s,degIn G T.X9s r := by
  classical
  let B := T.X9s
  let f := fun x y : V=>degIn G T.O9s x*degIn G T.C9s y
  have h := sum_le_sum (fun y (_ : y∈T.O9s)=>T.spoke_path_label_bound9 y)
  rw [weighted_incidence9 (G:=G) T.O9s T.X9s (fun r=>(T.directLabels9 r).card)] at h
  simp_rw [T.raw_spoke_label_total9 hc hg,mul_sum] at h
  change (∑ z∈T.O9s,(T.spokePathLabels9 z).card)≤∑ x∈B,∑ y∈G.neighborFinset x∩B,f x y at h
  have hsum : ∀ x∈B,(∑ y∈G.neighborFinset x∩B,(f x y+f y x))≤2*degIn G B x := by
    intro x hx
    have hh := sum_le_sum (fun y hy=>T.direct_spoke_path_pair_cap9 hc hg hx
      (mem_inter.mp hy).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1))
    simpa [degIn,B,f,Nat.mul_comm] using hh
  have hb := sum_le_sum hsum
  simp_rw [sum_add_distrib] at hb
  rw [sum_add_distrib,←edge_stat_reversal9 (G:=G) B f,←mul_sum] at hb
  change (∑ z∈T.O9s,(T.spokePathLabels9 z).card)≤∑ r∈B,degIn G B r
  omega

theorem outer9_degree_total (hc : CubicOnSupport G) (hg : GirthSix G)
    (hm : G.edgeFinset.card=48) :
    (∑ z∈T.O9s,degIn G T.O9s z)+6*T.X9s.card=
      78+(∑ x∈T.X9s,degIn G T.X9s x) := by
  have h1 : ∀ x∈T.X9s,degIn G T.C9s x+degIn G T.X9s x+degIn G T.O9s x=3 :=
    fun x hx=>T.spoke_degree_partition9 hc hg hx
  have h2 : ∀ y∈T.O9s,degIn G T.X9s y+degIn G T.O9s y=3 := by
    intro y hy
    have h := T.active_degree_partition9 hc hg (mem_sdiff.mp hy).1
    rw [T.outside_no_cycle9 hy,zero_add] at h
    exact h
  have hs1 : (∑ x∈T.X9s,(degIn G T.C9s x+degIn G T.X9s x+degIn G T.O9s x))=
      3*T.X9s.card := by
    rw [sum_congr rfl h1]
    simp [Nat.mul_comm]
  have hs2 : (∑ y∈T.O9s,(degIn G T.X9s y+degIn G T.O9s y))=3*T.O9s.card := by
    rw [sum_congr rfl h2]
    simp [Nat.mul_comm]
  rw [sum_add_distrib,sum_add_distrib,T.cycle9_spoke_incidence hc hg] at hs1
  rw [sum_add_distrib,degIn_symm G T.O9s T.X9s] at hs2
  have hO := T.O9_card hc hg hm
  omega

/-- Universal C9-rooted 48-edge obstruction inequality. The
direct-spoke sum is oriented: it counts each actual edge twice.
In particular there must be at least seven distinct spokes. -/
theorem outer9_parity_spoke_budget (hc : CubicOnSupport G) (hg : GirthSix G)
    (hm : G.edgeFinset.card=48) (hf : ¬HasFarEdges G 4) :
    780+34*(∑ x∈T.X9s,degIn G T.X9s x)≤124*T.X9s.card := by
  have h := T.outer9_global_even_charge hc hf
  have hR := T.raw_budget9 hc hg
  have hP := T.spoke_path_budget9 hc hg
  have hO := T.outer9_degree_total hc hg hm
  omega

theorem seven_spokes_of_48 (hc : CubicOnSupport G) (hg : GirthSix G)
    (hm : G.edgeFinset.card=48) (hf : ¬HasFarEdges G 4) : 7≤T.X9s.card := by
  have h := T.outer9_parity_spoke_budget hc hg hm hf
  omega

#print axioms active_degree_partition9
#print axioms weighted_spoke_sum9
#print axioms raw_label_total9
#print axioms raw_budget9
#print axioms direct_spoke_path_pair_cap9
#print axioms spoke_path_budget9
#print axioms outer9_degree_total
#print axioms outer9_parity_spoke_budget
#print axioms seven_spokes_of_48
end Cycle9Frame
end Erdos934Subcubic
