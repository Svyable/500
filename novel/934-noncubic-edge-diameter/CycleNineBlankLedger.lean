/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CycleNineBlankLocal
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Weighted incidence reversal; no vertex overlap is required. -/
theorem weighted_incidence9 (A B : Finset V) (f : V→ℕ) :
    ∑ x∈A,∑ y∈(G.neighborFinset x∩B),f y
      =∑ y∈B,degIn G A y*f y := by
  classical
  have hN : ∀ x : V,G.neighborFinset x∩B=B.filter fun y=>G.Adj x y := by
    intro x
    ext y
    simp only [mem_inter,G.mem_neighborFinset,mem_filter,and_comm]
  simp_rw [hN,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  have he : A.filter (fun x=>G.Adj x y)=G.neighborFinset y∩A := by
    ext x
    simp only [mem_filter,mem_inter,G.mem_neighborFinset]
    exact ⟨fun h=>⟨h.2.symm,h.1⟩,fun h=>⟨h.2,h.1.symm⟩⟩
  rw [he]
  rfl

namespace Cycle9Frame
variable (T : Cycle9Frame G)

theorem blank9_edge_charge (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4) :
    5*(∑ z∈T.Z9s,degIn G T.Z9s z)≤8*(∑ i : Fin 9,degIn G T.O9s (T.X i)) := by
  classical
  let D := fun z : V=>(T.blankLabels9 z).card
  let d := fun z : V=>degIn G T.Z9s z
  have hloc : ∀ z∈T.Z9s,
      5*d z≤∑ y∈G.neighborFinset z∩T.Z9s,(D z+D y) := by
    intro z hz
    have hsum := sum_le_sum (fun y hy=>T.blank9_edge_cover hf hz
      (mem_inter.mp hy).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1))
    rw [sum_const,nsmul_eq_mul] at hsum
    change d z*5≤_ at hsum
    simpa [Nat.mul_comm] using hsum
  have hcharge := sum_le_sum hloc
  have hsplit : ∀ z : V,(∑ y∈G.neighborFinset z∩T.Z9s,(D z+D y))=
      d z*D z+∑ y∈G.neighborFinset z∩T.Z9s,D y := by
    intro z
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    rfl
  simp_rw [hsplit] at hcharge
  rw [←mul_sum,sum_add_distrib,weighted_incidence9 (G:=G) T.Z9s T.Z9s D] at hcharge
  change 5*(∑ z∈T.Z9s,d z)≤(∑ z∈T.Z9s,d z*D z)+(∑ z∈T.Z9s,d z*D z) at hcharge
  have hcap : ∀ z∈T.Z9s,d z*D z≤2*D z := by
    intro z hz
    by_cases h : D z=0
    · simp [h]
    · have hh := T.blank9_positive_deg_cap hc hz (by change 0<D z; omega)
      exact Nat.mul_le_mul_right (D z) hh
  have hh := sum_le_sum hcap
  rw [←mul_sum] at hh
  have htotal := T.blank_label_total_bound hc
  change ∑ z∈T.Z9s,D z≤_ at htotal
  change 5*(∑ z∈T.Z9s,d z)≤_
  omega

theorem C9X9_disjoint (hc : CubicOnSupport G) (hg : GirthSix G) :
    Disjoint T.C9s T.X9s := by
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,he⟩ := mem_image.mp hy
  exact T.spoke9_off_cycle hc hg j i he

theorem CX9_active : T.CX9⊆active G := by
  intro x hx
  rcases mem_union.mp hx with h|h
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact adj_active G (T.CX i).symm
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact adj_active G (T.CX i)

theorem O9_card (hc : CubicOnSupport G) (hg : GirthSix G)
    (hm : G.edgeFinset.card=48) : T.O9s.card+T.X9s.card=23 := by
  have hact := active_degree_sum G hc
  have hC : T.C9s.card=9 := by
    change (univ.image T.C).card=_
    rw [card_image_of_injective _ T.C.injective,card_univ,Fintype.card_fin]
  have hcore : T.CX9.card=T.C9s.card+T.X9s.card :=
    card_union_of_disjoint (T.C9X9_disjoint hc hg)
  change (active G \ T.CX9).card+T.X9s.card=_
  rw [card_sdiff_of_subset T.CX9_active,hcore,hC]
  have hle := card_le_card T.CX9_active
  rw [hcore,hC] at hle
  omega

theorem cycle9_spoke_neighbor (hc : CubicOnSupport G) (hg : GirthSix G)
    (i : Fin 9) : G.neighborFinset (T.C i)∩T.X9s={T.X i} := by
  ext x
  constructor
  · intro hx
    obtain ⟨ha,hs⟩ := mem_inter.mp hx
    rw [T.nbr,mem_insert,mem_insert,mem_singleton] at ha
    rcases ha with h|h|h
    · obtain ⟨j,_,hj⟩ := mem_image.mp hs
      exact (T.spoke9_off_cycle hc hg j _ (hj.trans h)).elim
    · obtain ⟨j,_,hj⟩ := mem_image.mp hs
      exact (T.spoke9_off_cycle hc hg j _ (hj.trans h)).elim
    · exact mem_singleton.mpr h
  · intro hx
    rw [mem_singleton] at hx
    subst x
    exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (T.CX i),T.X9s_mem i⟩

theorem cycle9_spoke_incidence (hc : CubicOnSupport G) (hg : GirthSix G) :
    ∑ x∈T.X9s,degIn G T.C9s x=9 := by
  rw [degIn_symm G T.X9s T.C9s]
  change ∑ c∈univ.image T.C,degIn G T.X9s c=_
  rw [sum_image]
  · have h : ∀ i : Fin 9,degIn G T.X9s (T.C i)=1 := by
      intro i
      unfold degIn
      rw [T.cycle9_spoke_neighbor hc hg,card_singleton]
    simp_rw [h]
    simp
  · intro i hi j hj he
    exact T.C.injective he

theorem spoke9_budget (hc : CubicOnSupport G) {x : V} (hx : x∈T.X9s) :
    degIn G T.C9s x+degIn G T.O9s x≤3 := by
  have hdis : Disjoint T.C9s T.O9s := by
    rw [Finset.disjoint_left]
    intro y hy ho
    exact (mem_sdiff.mp ho).2 (mem_union.mpr (Or.inl hy))
  rw [←degIn_partition G _ _ _ hdis]
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  have hsub := card_le_card (inter_subset_left : G.neighborFinset (T.X i)∩(T.C9s∪T.O9s)⊆_)
  rw [hc _ _ (T.CX i)] at hsub
  exact hsub

theorem outside9_slot_budget (hc : CubicOnSupport G) (hg : GirthSix G) :
    (∑ x∈T.X9s,degIn G T.O9s x)+9≤3*T.X9s.card := by
  have h := sum_le_sum (fun x hx=>T.spoke9_budget hc hx)
  have h' : (∑ x∈T.X9s,(degIn G T.C9s x+degIn G T.O9s x))≤3*T.X9s.card := by
    simpa [Nat.mul_comm] using h
  rw [sum_add_distrib,T.cycle9_spoke_incidence hc hg] at h'
  omega

theorem outside9_weight_budget (hc : CubicOnSupport G) (hg : GirthSix G) :
    ∑ i : Fin 9,degIn G T.O9s (T.X i)≤2*T.X9s.card := by
  classical
  let f := fun x : V=>degIn G T.O9s x
  have he := weighted_incidence9 (G:=G) T.C9s T.X9s f
  have hleft : ∑ c∈T.C9s,∑ y∈G.neighborFinset c∩T.X9s,f y=
      ∑ i : Fin 9,f (T.X i) := by
    change (∑ c∈univ.image T.C,∑ y∈G.neighborFinset c∩T.X9s,f y)=_
    rw [sum_image]
    · apply sum_congr rfl
      intro i hi
      rw [T.cycle9_spoke_neighbor hc hg,sum_singleton]
    · intro i hi j hj he
      exact T.C.injective he
  rw [hleft] at he
  have hh : ∀ x∈T.X9s,degIn G T.C9s x*f x≤2 := by
    intro x hx
    have h := T.spoke9_budget hc hx
    change degIn G T.C9s x+f x≤3 at h
    have hcases : degIn G T.C9s x=0 ∨ degIn G T.C9s x=1 ∨
        degIn G T.C9s x=2 ∨ degIn G T.C9s x=3 := by omega
    rcases hcases with h0|h1|h2|h3
    · rw [h0]; omega
    · rw [h1]; omega
    · rw [h2]; omega
    · rw [h3]; omega
  have hb := sum_le_sum hh
  have hb' : (∑ x∈T.X9s,degIn G T.C9s x*f x)≤2*T.X9s.card := by
    simpa [Nat.mul_comm] using hb
  change (∑ i : Fin 9,f (T.X i))≤_
  rw [he]
  exact hb'

theorem L9_card_budget (hc : CubicOnSupport G) (hg : GirthSix G) :
    T.L9s.card+9≤3*T.X9s.card := by
  have h1 : ∀ y∈T.L9s,1≤degIn G T.X9s y := fun y hy=>(mem_filter.mp hy).2
  have hh := sum_le_sum h1
  have hh' : T.L9s.card≤∑ y∈T.L9s,degIn G T.X9s y := by simpa using hh
  have hle : (∑ y∈T.L9s,degIn G T.X9s y)≤∑ y∈T.O9s,degIn G T.X9s y :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>Nat.zero_le _)
  rw [degIn_symm G T.O9s T.X9s] at hle
  have hb := T.outside9_slot_budget hc hg
  omega

theorem Z9L9_card : T.Z9s.card+T.L9s.card=T.O9s.card := by
  exact card_sdiff_add_card_eq_card (filter_subset _ _)

theorem blank9_degree_budget (hc : CubicOnSupport G) :
    3*T.Z9s.card≤(∑ z∈T.Z9s,degIn G T.Z9s z)+2*T.L9s.card := by
  classical
  have hsplit : ∀ z∈T.Z9s,degIn G T.Z9s z+degIn G T.L9s z=3 := by
    intro z hz
    have hd := active_degree G hc (T.blank9_active hz)
    have he : G.neighborFinset z∩T.O9s=G.neighborFinset z := by
      apply inter_eq_left.mpr
      intro y hy
      exact T.blank9_neighbor_outside hz ((G.mem_neighborFinset _ _).mp hy)
    have hdis : Disjoint T.Z9s T.L9s := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      exact (mem_sdiff.mp hx).2 hx'
    have hu : T.Z9s∪T.L9s=T.O9s := sdiff_union_of_subset (filter_subset _ _)
    rw [←degIn_partition G _ _ _ hdis,hu]
    unfold degIn
    rw [he,hd]
  have hs : (∑ z∈T.Z9s,(degIn G T.Z9s z+degIn G T.L9s z))=3*T.Z9s.card := by
    calc
      _ = ∑ z∈T.Z9s,(3:ℕ) := sum_congr rfl hsplit
      _ = _ := by simp [Nat.mul_comm]
  rw [sum_add_distrib,degIn_symm G T.Z9s T.L9s] at hs
  have hl : ∀ y∈T.L9s,degIn G T.Z9s y≤2 := by
    intro y hy
    obtain ⟨x,hx⟩ := card_pos.mp (mem_filter.mp hy).2
    obtain ⟨he,hx0⟩ := mem_inter.mp hx
    have hn : x∉T.Z9s := fun hz=>(mem_sdiff.mp (mem_sdiff.mp hz).1).2 (mem_union.mpr (Or.inr hx0))
    exact T.blank9_deg_cap hc ((G.mem_neighborFinset _ _).mp he) hn
  have hle := sum_le_sum hl
  have hle' : (∑ y∈T.L9s,degIn G T.Z9s y)≤2*T.L9s.card := by
    simpa [Nat.mul_comm] using hle
  omega

/-- Actual graph theorem: any cubic 48-edge, girth-six, no-far
graph containing a 9-cycle has at least six distinct spokes.
The five-spoke stratum is excluded by the weighted blank charge. -/
theorem six_spokes_of_48 (hc : CubicOnSupport G) (hg : GirthSix G)
    (hm : G.edgeFinset.card=48) (hf : ¬HasFarEdges G 4) : 6≤T.X9s.card := by
  have hO := T.O9_card hc hg hm
  have hL := T.L9_card_budget hc hg
  have hZ := T.Z9L9_card
  have hB := T.blank9_degree_budget hc
  have hW := T.outside9_weight_budget hc hg
  have hCharge := T.blank9_edge_charge hc hf
  omega

#print axioms weighted_incidence9
#print axioms Cycle9Frame.blank9_edge_charge
#print axioms Cycle9Frame.O9_card
#print axioms Cycle9Frame.cycle9_spoke_incidence
#print axioms Cycle9Frame.outside9_slot_budget
#print axioms Cycle9Frame.outside9_weight_budget
#print axioms Cycle9Frame.L9_card_budget
#print axioms Cycle9Frame.blank9_degree_budget
#print axioms Cycle9Frame.six_spokes_of_48
end Cycle9Frame
end Erdos934Subcubic
