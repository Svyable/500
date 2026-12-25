/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CycleNineT1Mark
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace Cycle9Frame
variable (T : Cycle9Frame G)

def t1D1 : Finset V := T.outerSingle9.filter (fun x=>degIn G T.L9s x=1)
def t1D2 : Finset V := T.outerSingle9.filter (fun x=>degIn G T.L9s x=2)
def t1P0 : Finset V := T.outerSpecial9.filter (fun x=>degIn G T.L9s x=0)
def t1Z1 : Finset V := T.Z9s.filter (fun x=>0<degIn G T.Z9s x)

variable (K : T.T1Context)
include K

theorem t1_H_noL {x : V} (hx : x∈T.outerHigh9) : degIn G T.L9s x=0 := by
  have h0 := (T.t1_internal_shape K).2
  have h := single_le_sum (f:=degIn G T.L9s) (fun _ _=>Nat.zero_le _) hx
  change degIn G T.L9s x≤T.t1HighInc at h
  omega

theorem t1_LL_neighbor_single {x y : V} (hx : x∈T.L9s) (hy : y∈T.L9s)
    (he : G.Adj x y) : y∈T.outerSingle9 := by
  rw [←T.t1_L_partition K] at hy
  rcases mem_union.mp hy with h|h
  · exact h
  · have hd : 0<degIn G T.L9s y := card_pos.mpr
      ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he.symm,hx⟩⟩
    have := T.t1_H_noL K h
    omega

theorem t1_L_noHigh {x : V} (hx : x∈T.L9s) : degIn G T.outerHigh9 x=0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  have hh: y∈T.outerHigh9 := (mem_inter.mp hy).2
  have hs:=T.t1_LL_neighbor_single K hx (T.t1_H_subset_L K hh)
    ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)
  have h1:T.outerW9 y=1:=(mem_filter.mp hs).2
  have h2:T.outerW9 y=2:=(mem_filter.mp hh).2
  omega

theorem t1_Dcard_eq : T.t1D1.card+2*T.t1D2.card=4 := by
  have h : ∀ x∈T.outerSingle9,degIn G T.L9s x =
      (if degIn G T.L9s x=1 then 1 else 0)+2*(if degIn G T.L9s x=2 then 1 else 0) := by
    intro x hx
    have hd:=T.t1_outer_degree_L K (T.t1_S_subset_L K hx)
    split <;> split <;> omega
  have hs:=T.t1_single_budget K
  rw [sum_congr rfl h,sum_add_distrib,←mul_sum,←sum_filter,←sum_filter] at hs
  simp only [sum_const,nsmul_eq_mul,Nat.mul_one] at hs
  change T.t1D1.card+2*T.t1D2.card+T.t1HighInc=T.t1LL at hs
  have hh:=T.t1_internal_shape K
  omega

theorem t1_D2_le_one : T.t1D2.card≤1 := by
  have hd:=T.t1_Dcard_eq K
  by_contra! hh
  have h2:T.t1D2.card=2:=by omega
  have h1:T.t1D1=∅:=card_eq_zero.mp (by omega)
  obtain ⟨x,hx⟩:=card_pos.mp (by omega:T.t1D2.card>0)
  obtain ⟨hxS,hxd⟩:=mem_filter.mp hx
  have hsub : G.neighborFinset x∩T.L9s⊆T.t1D2.erase x := by
    intro y hy
    obtain ⟨hAdj,hyL⟩:=mem_inter.mp hy
    have he := (G.mem_neighborFinset _ _).mp hAdj
    have hyS:=T.t1_LL_neighbor_single K (T.t1_S_subset_L K hxS) hyL he
    have hpos:0<degIn G T.L9s y := card_pos.mpr
      ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he.symm,T.t1_S_subset_L K hxS⟩⟩
    have hdy:=T.t1_outer_degree_L K hyL
    have hne:degIn G T.L9s y≠1 := by
      intro h
      have hm:y∈T.t1D1:=mem_filter.mpr ⟨hyS,h⟩
      rw [h1] at hm
      exact notMem_empty _ hm
    exact mem_erase.mpr ⟨he.ne.symm,mem_filter.mpr ⟨hyS,by omega⟩⟩
  have h := card_le_card hsub
  rw [card_erase_of_mem hx,h2] at h
  change degIn G T.L9s x≤_ at h
  omega

theorem t1_mark_capacity_exact :
    (∑ x∈T.t1Marked,degIn G T.Z9s x)=T.t1D1.card+2*T.t1P0.card := by
  classical
  have h : ∀ x∈T.outerSingle9,
      (if x∈T.t1Marked then degIn G T.Z9s x else 0)=
       (if degIn G T.L9s x=1 then 1 else 0)+2*(if x∈T.t1P0 then 1 else 0) := by
    intro x hx
    have hd:=T.t1_outer_degree_L K (T.t1_S_subset_L K hx)
    by_cases hp:x∈T.outerSpecial9 <;> by_cases h0:degIn G T.L9s x=0 <;>
      by_cases h1:degIn G T.L9s x=1 <;>
      simp [t1Marked,t1P0,hx,hp,h0,h1,Nat.pos_iff_ne_zero] <;> omega
  have he : (∑ x∈T.outerSingle9,(if x∈T.t1Marked then degIn G T.Z9s x else 0))=
      ∑ x∈T.t1Marked,degIn G T.Z9s x := by
    rw [←sum_filter]
    congr 1
    ext x
    simp only [t1Marked,mem_filter]
    tauto
  have hsum:=sum_congr rfl h
  rw [he,sum_add_distrib,←mul_sum,←sum_filter,←sum_filter] at hsum
  have hp : T.outerSingle9.filter (fun x=>x∈T.t1P0)=T.t1P0 := by
    ext x
    constructor
    · exact fun hx=>(mem_filter.mp hx).2
    · intro hx
      exact mem_filter.mpr ⟨T.t1_P_subset_S K (mem_filter.mp hx).1,hx⟩
  rw [hp] at hsum
  simpa [t1D1] using hsum

/-- The unique outer blank edge has two degree-one endpoints.
Every other blank has three neighbors in L. -/
theorem t1_Z1_card : T.t1Z1.card=2 ∧ (∀ z∈T.t1Z1,degIn G T.Z9s z=1) := by
  have hZ:=T.t1_LL_ZZ K
  have hL: T.t1LL=4 := (T.t1_internal_shape K).1
  have hsum:T.t1ZZ=2:=by omega
  have hcap : ∀ z∈T.Z9s,degIn G T.Z9s z≤1 := by
    intro z hz
    by_contra! h
    have hpos:0<degIn G T.Z9s z:=by omega
    obtain ⟨y,hy⟩:=card_pos.mp hpos
    have hyZ := (mem_inter.mp hy).2
    have he := (G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1
    have hypos:0<degIn G T.Z9s y:=card_pos.mpr
      ⟨z,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he.symm,hz⟩⟩
    have hp : ({z,y}:Finset V)⊆T.Z9s := by simp [insert_subset_iff,hz,hyZ]
    have hs:=sum_le_sum_of_subset_of_nonneg (f:=degIn G T.Z9s) hp (fun _ _ _=>Nat.zero_le _)
    rw [sum_insert (by simpa using he.ne),sum_singleton] at hs
    change _≤T.t1ZZ at hs
    omega
  have hval : ∀ z∈T.Z9s,degIn G T.Z9s z=(if 0<degIn G T.Z9s z then 1 else 0) := by
    intro z hz
    have := hcap z hz
    split <;> omega
  unfold t1ZZ at hsum
  rw [sum_congr rfl hval,←sum_filter] at hsum
  refine ⟨by simpa [t1Z1] using hsum,?_⟩
  intro z hz
  obtain ⟨hz,hpos⟩:=mem_filter.mp hz
  have := hcap z hz
  omega


theorem t1_P0_card_le : T.t1P0.card≤2 := by
  simpa [t1P0,T.t1_special_card K] using (card_le_card (filter_subset (fun x=>degIn G T.L9s x=0) T.outerSpecial9))

theorem t1_P0_disjoint_D1 : Disjoint T.t1P0 (T.t1D1∩T.outerSpecial9) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  have h0:degIn G T.L9s x=0:=(mem_filter.mp hx).2
  have h1:degIn G T.L9s x=1:=(mem_filter.mp (mem_inter.mp hy).1).2
  omega

theorem t1_P0_and_D1_budget : T.t1P0.card+(T.t1D1∩T.outerSpecial9).card≤2 := by
  rw [←card_union_of_disjoint (T.t1_P0_disjoint_D1 K)]
  have h: T.t1P0∪(T.t1D1∩T.outerSpecial9)⊆T.outerSpecial9 :=
    union_subset (filter_subset _ _) inter_subset_right
  simpa [T.t1_special_card K] using card_le_card h

theorem t1_D1_neighbor_special (h0:T.t1D2=∅) {x : V} (hx:x∈T.t1D1)
    (hn:x∉T.outerSpecial9) :
    0<degIn G (T.t1D1∩T.outerSpecial9) x := by
  obtain ⟨hxS,hxd⟩:=mem_filter.mp hx
  have hxL:=T.t1_S_subset_L K hxS
  obtain ⟨y,hy⟩:=card_pos.mp (by change 0<degIn G T.L9s x; omega :
    0<(G.neighborFinset x∩T.L9s).card)
  obtain ⟨he,hyL⟩:=mem_inter.mp hy
  have he' := (G.mem_neighborFinset _ _).mp he
  have hyS:=T.t1_LL_neighbor_single K hxL hyL he'
  have hyd0:0<degIn G T.L9s y:=card_pos.mpr
    ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he'.symm,hxL⟩⟩
  have hdy:=T.t1_outer_degree_L K hyL
  have hne:degIn G T.L9s y≠2:=by
    intro h
    have hmem:y∈T.t1D2:=mem_filter.mpr ⟨hyS,h⟩
    rw [h0] at hmem
    exact notMem_empty _ hmem
  have hyd:degIn G T.L9s y=1:=by omega
  have hp := T.t1_p_cap K (mem_filter.mp hxS).1
  have hpx:T.outerP9 x=0:=by
    by_contra! h
    exact hn (mem_filter.mpr ⟨(mem_filter.mp hxS).1,by omega⟩)
  have H:=T.outer9_edge_price K.hf (mem_filter.mp hxS).1 (mem_filter.mp hyS).1 he'
  rw [T.t1_single_price K hxS,T.t1_single_price K hyS,T.t1_L_noHigh K hxL,T.t1_L_noHigh K hyL,
    hxd,hyd,hpx] at H
  have hpy:=T.t1_p_cap K (mem_filter.mp hyS).1
  have hspecial:y∈T.outerSpecial9:=mem_filter.mpr ⟨(mem_filter.mp hyS).1,by omega⟩
  exact card_pos.mpr ⟨y,mem_inter.mpr ⟨he,mem_inter.mpr
    ⟨mem_filter.mpr ⟨hyS,hyd⟩,hspecial⟩⟩⟩

theorem t1_D1_disjoint_capacity (h0:T.t1D2=∅) :
    (∑ x∈T.t1Marked,degIn G T.Z9s x)=4 := by
  classical
  let A:=T.t1D1∩T.outerSpecial9
  let B:=T.t1D1\T.outerSpecial9
  have hcard:A.card+B.card=T.t1D1.card := by
    rw [←card_union_of_disjoint (by
      rw [Finset.disjoint_left]
      intro x ha hb
      exact (mem_sdiff.mp hb).2 (mem_inter.mp ha).2 : Disjoint A B)]
    congr 1
    ext x
    simp only [A,B,mem_union,mem_inter,mem_sdiff]
    tauto
  have hD:=T.t1_Dcard_eq K
  rw [h0,card_empty] at hD
  have hB : B.card≤∑ x∈B,degIn G A x := by
    simpa using (sum_le_sum (fun x (hx:x∈B)=>
      T.t1_D1_neighbor_special K h0 (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2):
      (∑ x∈B,1)≤∑ x∈B,degIn G A x)
  rw [degIn_symm G B A] at hB
  have hA : (∑ x∈A,degIn G B x)≤A.card := by
    have h := sum_le_sum (fun x (hx:x∈A)=>show degIn G B x≤1 from by
      have hs:B⊆T.L9s:=fun y hy=>T.t1_S_subset_L K (mem_filter.mp (mem_sdiff.mp hy).1).1
      have hle:=card_le_card (show G.neighborFinset x∩B⊆G.neighborFinset x∩T.L9s from fun y hy=>mem_inter.mpr ⟨(mem_inter.mp hy).1,hs (mem_inter.mp hy).2⟩)
      have hd:degIn G T.L9s x=1:=(mem_filter.mp (mem_inter.mp hx).1).2
      change degIn G B x≤degIn G T.L9s x at hle
      omega)
    simpa using h
  have hP:=T.t1_P0_and_D1_budget K
  change T.t1P0.card+A.card≤2 at hP
  have he:=T.t1_mark_capacity_exact K
  omega

/-- If a blank edge has both ends no-high, its two endpoint prices
sum to four, contradicting actual C9 demand. -/
theorem t1_noHigh_Zinc_le_one :
    (∑ z∈T.t1NoHigh,degIn G T.Z9s z)≤1 := by
  classical
  obtain ⟨hz1,hdeg⟩:=T.t1_Z1_card K
  have he : (∑ z∈T.t1NoHigh,degIn G T.Z9s z)=(T.t1NoHigh∩T.t1Z1).card := by
    have hp : ∀ z∈T.t1NoHigh,degIn G T.Z9s z=if z∈T.t1Z1 then 1 else 0 := by
      intro z hz
      split
      · exact hdeg _ ‹z∈T.t1Z1›
      · by_contra! h
        have h1:0<degIn G T.Z9s z:=by omega
        exact ‹z∉T.t1Z1› (mem_filter.mpr ⟨(mem_filter.mp hz).1,h1⟩)
    rw [sum_congr rfl hp,←sum_filter]
    have hh : T.t1NoHigh.filter (fun z=>z∈T.t1Z1)=T.t1NoHigh∩T.t1Z1 := by ext z; simp
    rw [hh]
    simp
  by_contra! h
  have hsub: T.t1NoHigh∩T.t1Z1⊆T.t1Z1:=inter_subset_right
  have hcard:=card_le_card hsub
  have hall:T.t1NoHigh∩T.t1Z1=T.t1Z1:=eq_of_subset_of_card_le hsub (by omega)
  have hZsub:T.t1Z1⊆T.t1NoHigh:=by
    intro z hz
    rw [←hall] at hz
    exact (mem_inter.mp hz).1
  obtain ⟨z,hz⟩:=card_pos.mp (by omega:T.t1Z1.card>0)
  obtain ⟨y,hy⟩:=card_pos.mp (by change 0<degIn G T.Z9s z; rw [hdeg z hz]; omega :
    0<(G.neighborFinset z∩T.Z9s).card)
  have hAdj := (G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1
  have hyZ:= (mem_inter.mp hy).2
  have hypos:0<degIn G T.Z9s y:=card_pos.mpr
    ⟨z,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hAdj.symm,(mem_filter.mp hz).1⟩⟩
  have hy':y∈T.t1Z1:=mem_filter.mpr ⟨hyZ,hypos⟩
  have hdz:=T.t1_outer_degree_Z K (mem_filter.mp hz).1
  have hdy:=T.t1_outer_degree_Z K hyZ
  have hp:=T.outer9_edge_price K.hf (mem_sdiff.mp (mem_filter.mp hz).1).1 (mem_sdiff.mp hyZ).1 hAdj
  rw [T.t1_noHigh_price K (hZsub hz),T.t1_noHigh_price K (hZsub hy')] at hp
  have hzD:=hdeg z hz
  have hyD:=hdeg y hy'
  omega

theorem t1_D2_nonempty : T.t1D2.card=1 := by
  have hb:=T.t1_D2_le_one K
  by_contra! h
  have h0:T.t1D2=∅:=card_eq_zero.mp (by omega)
  have hcap:=T.t1_D1_disjoint_capacity K h0
  have hN:=T.t1_noHigh_count K
  have hD: (∑ z∈T.t1NoHigh,(degIn G T.L9s z+degIn G T.Z9s z))=3*T.t1NoHigh.card := by
    have hloc:∀ z∈T.t1NoHigh,degIn G T.L9s z+degIn G T.Z9s z=3:=fun z hz=>T.t1_outer_degree_Z K (mem_filter.mp hz).1
    rw [sum_congr rfl hloc]
    simp [Nat.mul_comm]
  rw [sum_add_distrib] at hD
  have hZ:=T.t1_noHigh_Zinc_le_one K
  have hm:=T.t1_marked_demand K
  omega


theorem t1_Z1_not_noHigh {z : V} (hz : z∈T.t1Z1) (hn:z∈T.t1NoHigh) : False := by
  have hZ: z∈T.Z9s := (mem_filter.mp hz).1
  have hd:=T.t1_outer_degree_Z K hZ
  have hz1:degIn G T.Z9s z=1 := (T.t1_Z1_card K).2 z hz
  have hsub : G.neighborFinset z∩T.L9s⊆T.t1D1∩T.outerSpecial9 := by
    intro x hx
    have hxL: x∈T.L9s := (mem_inter.mp hx).2
    have he := (G.mem_neighborFinset _ _).mp (mem_inter.mp hx).1
    have hnH: x∉T.outerHigh9 := by
      intro hh
      have hpos:0<degIn G T.outerHigh9 z:=card_pos.mpr
        ⟨x,mem_inter.mpr ⟨(mem_inter.mp hx).1,hh⟩⟩
      have he0:degIn G T.outerHigh9 z=0:=(mem_filter.mp hn).2
      omega
    have hxS:x∈T.outerSingle9:=by
      rw [←T.t1_L_partition K] at hxL
      exact (mem_union.mp hxL).resolve_right hnH
    have hdx:=T.t1_outer_degree_L K hxL
    have hxp:0<degIn G T.Z9s x:=card_pos.mpr
      ⟨z,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he.symm,hZ⟩⟩
    have hP:=T.t1_p_cap K (mem_filter.mp hxS).1
    have hprice:=T.outer9_edge_price K.hf (mem_sdiff.mp hZ).1 (mem_filter.mp hxS).1 he
    rw [T.t1_noHigh_price K hn,T.t1_single_price K hxS,T.t1_L_noHigh K hxL] at hprice
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨hxS,by omega⟩,
        mem_filter.mpr ⟨(mem_filter.mp hxS).1,by omega⟩⟩
  have h2 := card_le_card hsub
  change degIn G T.L9s z≤_ at h2
  have hp:=T.t1_P0_and_D1_budget K
  have hm:=T.t1_mark_capacity_exact K
  have hD:=T.t1_Dcard_eq K
  rw [T.t1_D2_nonempty K] at hD
  have hB:=T.t1_marked_total_lower K
  have hZ' := T.t1_LL_ZZ K
  have hS:=T.t1_internal_shape K
  omega

theorem t1_noHigh_three {z : V} (hz : z∈T.t1NoHigh) : degIn G T.L9s z=3 := by
  have hd:=T.t1_outer_degree_Z K (mem_filter.mp hz).1
  by_contra! h
  have hp:0<degIn G T.Z9s z:=by omega
  exact T.t1_Z1_not_noHigh K (mem_filter.mpr ⟨(mem_filter.mp hz).1,hp⟩) hz

theorem t1_noHigh_two : T.t1NoHigh.card=2 ∧
    (∑ x∈T.t1Marked,degIn G T.Z9s x)≤6 := by
  have hD:=T.t1_Dcard_eq K
  rw [T.t1_D2_nonempty K] at hD
  have hP:=T.t1_P0_card_le K
  have hC:=T.t1_mark_capacity_exact K
  have hM:=T.t1_marked_demand K
  have hloc:∀ z∈T.t1NoHigh,degIn G T.L9s z=3:=fun z hz=>T.t1_noHigh_three K hz
  have he : (∑ z∈T.t1NoHigh,degIn G T.L9s z)=3*T.t1NoHigh.card := by
    rw [sum_congr rfl hloc]
    simp [Nat.mul_comm]
  rw [he] at hM
  have hN:=T.t1_noHigh_count K
  omega

/-- Every blank that is not no-high has exactly one high neighbor.
Four such blanks exhaust the four high-to-blank incidences. -/
theorem t1_other_blank_high_one {z : V} (hz : z∈T.Z9s) (hn:z∉T.t1NoHigh) :
    degIn G T.outerHigh9 z=1 := by
  classical
  let B:=T.Z9s\T.t1NoHigh
  have hsub: T.t1NoHigh⊆T.Z9s:=filter_subset _ _
  have hc:B.card=4:=by
    rw [card_sdiff_of_subset hsub,T.t1_Z_card K,(T.t1_noHigh_two K).1]
  have htot:(∑ x∈T.outerHigh9,degIn G T.Z9s x)=4:=by
    have hh : ∀ x∈T.outerHigh9,degIn G T.Z9s x=2:=by
      intro x hx
      have hd:=T.t1_outer_degree_L K (T.t1_H_subset_L K hx)
      have h0:=T.t1_H_noL K hx
      omega
    rw [sum_congr rfl hh]
    simp [T.t1_high_card K]
  rw [degIn_symm G T.outerHigh9 T.Z9s] at htot
  have hB : (∑ x∈B,degIn G T.outerHigh9 x)≤4 := by
    have hle:=sum_le_sum_of_subset_of_nonneg
      (f:=degIn G T.outerHigh9) (sdiff_subset : B⊆T.Z9s) (fun _ _ _=>Nat.zero_le _)
    change (∑ x∈B,degIn G T.outerHigh9 x)≤_ at hle
    omega
  have hp:∀ x∈B,1≤degIn G T.outerHigh9 x:=by
    intro x hx
    obtain ⟨hxZ,hxN⟩:=mem_sdiff.mp hx
    by_contra! h
    exact hxN (mem_filter.mpr ⟨hxZ,by omega⟩)
  have hmem:z∈B:=mem_sdiff.mpr ⟨hz,hn⟩
  by_contra! h
  have hlt:(∑ x∈B,1)<∑ x∈B,degIn G T.outerHigh9 x:=
    sum_lt_sum hp ⟨z,hmem,by have :=hp z hmem; omega⟩
  simp [hc] at hlt
  omega

theorem t1_Z1_mark {z : V} (hz : z∈T.t1Z1) :
    1≤degIn G T.t1Marked z := by
  have hZ:= (mem_filter.mp hz).1
  have h1:= (T.t1_Z1_card K).2 z hz
  have hD:=T.t1_outer_degree_Z K hZ
  have hN:z∉T.t1NoHigh:=fun h=>T.t1_Z1_not_noHigh K hz h
  have hH:=T.t1_other_blank_high_one K hZ hN
  have hL : degIn G T.L9s z=2 := by omega
  have hxexists : ∃ x∈G.neighborFinset z∩T.L9s,x∉T.outerHigh9 := by
    by_contra! h
    have hsub : G.neighborFinset z∩T.L9s⊆G.neighborFinset z∩T.outerHigh9 :=
      fun x hx=>mem_inter.mpr ⟨(mem_inter.mp hx).1,h x hx⟩
    have hle:=card_le_card hsub
    change degIn G T.L9s z≤degIn G T.outerHigh9 z at hle
    omega
  obtain ⟨x,hx,hxH⟩:=hxexists
  have he := (G.mem_neighborFinset _ _).mp (mem_inter.mp hx).1
  have hxL:= (mem_inter.mp hx).2
  have hxS : x∈T.outerSingle9 := by
    have hh:=hxL
    rw [←T.t1_L_partition K] at hh
    exact (mem_union.mp hh).resolve_right hxH
  have hprice:=T.outer9_edge_price K.hf (mem_sdiff.mp hZ).1 (mem_filter.mp hxS).1 he
  rw [T.t1_price_formula K z,T.t1_Z_weight K hZ,T.t1_Z_path K hZ,hL,hH,
    T.t1_single_price K hxS,T.t1_L_noHigh K hxL] at hprice
  have hmark:x∈T.t1Marked:=by
    refine mem_filter.mpr ⟨hxS,?_⟩
    by_contra! h
    have hp:=T.t1_p_cap K (mem_filter.mp hxS).1
    have hp0:T.outerP9 x=0:=by
      by_contra! hh
      exact h.2 (mem_filter.mpr ⟨(mem_filter.mp hxS).1,by omega⟩)
    omega
  exact card_pos.mpr ⟨x,mem_inter.mpr ⟨(mem_inter.mp hx).1,hmark⟩⟩

/-- Actual seven-spoke frame cannot have one direct-spoke edge. -/
theorem no_t1_48_9 : False := by
  classical
  have hdis:Disjoint T.t1NoHigh T.t1Z1:=by
    rw [Finset.disjoint_left]
    intro z hz h1
    exact T.t1_Z1_not_noHigh K h1 hz
  have hN : (∑ z∈T.t1NoHigh,degIn G T.t1Marked z)=6 := by
    have hp:∀ z∈T.t1NoHigh,degIn G T.t1Marked z=3:=by
      intro z hz
      have hsub:G.neighborFinset z∩T.L9s⊆G.neighborFinset z∩T.t1Marked:=
        fun x hx=>mem_inter.mpr ⟨(mem_inter.mp hx).1,
          T.t1_noHigh_neighbor K hz (mem_inter.mp hx).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hx).1)⟩
      have hsub':G.neighborFinset z∩T.t1Marked⊆G.neighborFinset z∩T.L9s:=
        fun x hx=>mem_inter.mpr ⟨(mem_inter.mp hx).1,T.t1_S_subset_L K (mem_filter.mp (mem_inter.mp hx).2).1⟩
      have hle:=card_le_card hsub
      have hle':=card_le_card hsub'
      change degIn G T.L9s z≤degIn G T.t1Marked z at hle
      change degIn G T.t1Marked z≤degIn G T.L9s z at hle'
      have h3:=T.t1_noHigh_three K hz
      omega
    rw [sum_congr rfl hp]
    simp [(T.t1_noHigh_two K).1]
  have h1:2≤∑ z∈T.t1Z1,degIn G T.t1Marked z := by
    have h:=sum_le_sum (fun z hz=>T.t1_Z1_mark K hz)
    simpa [(T.t1_Z1_card K).1] using h
  have hsub:T.t1NoHigh∪T.t1Z1⊆T.Z9s:=union_subset (filter_subset _ _) (filter_subset _ _)
  have hsum:=sum_le_sum_of_subset_of_nonneg (f:=degIn G T.t1Marked) hsub (fun _ _ _=>Nat.zero_le _)
  rw [sum_union hdis,degIn_symm G T.Z9s T.t1Marked] at hsum
  have hcap:=(T.t1_noHigh_two K).2
  omega

#print axioms no_t1_48_9
#print axioms t1_Z1_not_noHigh
#print axioms t1_noHigh_two
#print axioms t1_other_blank_high_one
#print axioms t1_Z1_mark
#print axioms t1_D2_nonempty
#print axioms t1_noHigh_Zinc_le_one
#print axioms t1_Dcard_eq
#print axioms t1_D2_le_one
#print axioms t1_mark_capacity_exact
#print axioms t1_Z1_card
end Cycle9Frame
end Erdos934Subcubic
