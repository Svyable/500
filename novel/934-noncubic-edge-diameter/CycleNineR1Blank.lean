/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Actual blank-neighborhood demands for the single-shared-child
seven-spoke case.
-/
import CycleNineR1Ledger
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace Cycle9Frame
variable (T : Cycle9Frame G)

abbrev nL_R1 (z : V) := G.neighborFinset z∩T.L9s
abbrev nO_R1 (z : V) := G.neighborFinset z∩T.O9s
abbrev nZ_R1 (z : V) := G.neighborFinset z∩T.Z9s
def lowA_R1 : Finset V := T.Z9s.filter fun z=>T.dZ1 z=0 ∧ T.massR1 z=3
def lowB_R1 : Finset V := T.Z9s.filter fun z=>T.dZ1 z=1 ∧ T.massR1 z=2
def ordC_R1 : Finset V := T.Z9s.filter fun z=>T.dZ1 z=0 ∧ T.massR1 z=4
def deg1Z_R1 : Finset V := T.Z9s.filter fun z=>T.dZ1 z=1
def deg2Z_R1 : Finset V := T.Z9s.filter fun z=>T.dZ1 z=2
def highLL_R1 : Finset V := T.highR1.filter fun y=>0<T.dL1 y

theorem pair_sep_invariant_R1 :
    ∀ a b c d : Fin 9,({a,b}:Finset (Fin 9))={c,d}→
      min (a-b).val (b-a).val=min (c-d).val (d-c).val := by decide +kernel

namespace R1Context9
variable {T} (F : T.R1Context9)
include F

theorem high_sep {w : V} (hw : w∈T.highR1) {c d : Fin 9} (hne : c≠d)
    (hraw : T.directLabels9 w={c,d}) : min (c-d).val (d-c).val=4 := by
  have hwL := T.high_subset_R1 hw
  have hwO := T.L_outer_R1 hwL
  have hqpos := T.L_qpos_R1 hwL
  have hqcap := F.qcap hwO
  by_cases hq : T.qR1 w=1
  · exact T.raw_double_single_parent_four9 F.cubic F.girth hne hq hraw
  · have hq2 : T.qR1 w=2 := by omega
    obtain ⟨a,b,_,he,hsep⟩ := F.q2_raw hwO hq2
    exact (pair_sep_invariant_R1 c d a b (hraw.symm.trans he)).trans hsep

theorem blank_degree {z : V} (hz : z∈T.Z9s) : T.dL1 z+T.dZ1 z=3 := by
  have h := F.qd3 (T.Z_outer_R1 hz)
  rw [T.Z_q0_R1 hz,zero_add] at h
  exact (T.degLZ_R1 z).trans h

theorem mass_le_two_dL (z : V) : T.massR1 z≤2*T.dL1 z := by
  rw [T.massL_R1]
  have h := sum_le_sum (fun y (hy : y∈T.nL_R1 z)=>F.lcap (T.L_outer_R1 (mem_inter.mp hy).2))
  rw [sum_const,nsmul_eq_mul] at h
  change (∑ y∈T.nL_R1 z,T.lR1 y)≤2*(T.nL_R1 z).card
  simpa [Nat.mul_comm] using h

theorem blank_degree_le_two {z : V} (hz : z∈T.Z9s) : T.dZ1 z≤2 := by
  have hd := F.blank_degree hz
  by_contra! h
  have hL : T.dL1 z=0 := by omega
  have hM := F.mass_le_two_dL z
  have hM0 : T.massR1 z=0 := by omega
  obtain ⟨w,hw⟩ := card_pos.mp (by change 0<T.dZ1 z; omega : 0<(T.nZ_R1 z).card)
  have hwZ := (mem_inter.mp hw).2
  have he := (G.mem_neighborFinset _ _).mp (mem_inter.mp hw).1
  have hdw := F.blank_degree hwZ
  have hwpos : 0<T.dZ1 w := card_pos.mpr ⟨z,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he.symm,hz⟩⟩
  have hMw := F.mass_le_two_dL w
  have hp := F.price (T.Z_outer_R1 hz) (T.Z_outer_R1 hwZ) he
  rw [T.Z_l0_R1 hz,T.Z_l0_R1 hwZ,hM0] at hp
  omega

theorem mass_one_L {z u : V} (hu : u∈T.nL_R1 z) (h : T.dL1 z=1) :
    T.massR1 z=T.lR1 u := by
  change (T.nL_R1 z).card=1 at h
  obtain ⟨v,hv⟩ := card_eq_one.mp h
  have he : u=v := by rwa [hv,mem_singleton] at hu
  rw [T.massL_R1]
  change (∑ y∈T.nL_R1 z,T.lR1 y)=T.lR1 u
  rw [hv,←he,sum_singleton]

theorem mass_gap {z u : V} (hu : u∈T.nL_R1 z) :
    T.lR1 u+(T.dL1 z-1)≤T.massR1 z := by
  let A := T.nL_R1 z
  have hsub : ∀ y∈A.erase u,1≤T.lR1 y := fun y hy=>
    T.L_lpos_R1 (mem_inter.mp (mem_erase.mp hy).2).2
  have hs := sum_le_sum hsub
  rw [sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem hu] at hs
  rw [T.massL_R1]
  change T.lR1 u+(A.card-1)≤∑ y∈A,T.lR1 y
  have he : (∑ y∈A,T.lR1 y)=T.lR1 u+∑ y∈A.erase u,T.lR1 y := by
    calc
      _ = ∑ y∈insert u (A.erase u),T.lR1 y := congrArg (fun B : Finset V=>∑ y∈B,T.lR1 y) (insert_erase (show u∈A from hu)).symm
      _ = _ := sum_insert (by simp)
  rw [he]
  exact Nat.add_le_add_left hs _

theorem degree2_blank_high {z : V} (hz : z∈T.Z9s) (hd2 : T.dZ1 z=2) :
    T.massR1 z=2 ∧ ∃ u∈T.nL_R1 z,u∈T.highLL_R1 := by
  have hd := F.blank_degree hz
  have hL : T.dL1 z=1 := by omega
  obtain ⟨u,hu⟩ := card_pos.mp (by change 0<T.dL1 z; omega : 0<(T.nL_R1 z).card)
  have huL := (mem_inter.mp hu).2
  have he := (G.mem_neighborFinset _ _).mp (mem_inter.mp hu).1
  have hMz := F.mass_one_L hu hL
  have hdu := F.qd3 (T.L_outer_R1 huL)
  have hq := T.L_qpos_R1 huL
  have hdu' := T.degLZ_R1 u
  have hZpos : 0<T.dZ1 u := card_pos.mpr ⟨z,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he.symm,hz⟩⟩
  have hMu := F.mass_le_two_dL u
  have hlcap := F.lcap (T.L_outer_R1 huL)
  have hp := F.price (T.Z_outer_R1 hz) (T.L_outer_R1 huL) he
  rw [T.Z_l0_R1 hz,hMz] at hp
  have hl2 : T.lR1 u=2 := by omega
  have hLpos : 0<T.dL1 u := by omega
  exact ⟨hMz.trans hl2,u,hu,mem_filter.mpr ⟨mem_filter.mpr ⟨huL,hl2⟩,hLpos⟩⟩

theorem highLL_budget :
    (∑ z∈T.Z9s,degIn G T.highLL_R1 z)≤T.H_R1 := by
  classical
  have h := degIn_symm G T.Z9s T.highLL_R1
  have hl : ∀ y∈T.highLL_R1,T.dZ1 y≤T.dL1 y := by
    intro y hy
    have hyL := T.high_subset_R1 (mem_filter.mp hy).1
    have hq := T.L_qpos_R1 hyL
    have hd := F.qd3 (T.L_outer_R1 hyL)
    have hpart := T.degLZ_R1 y
    have hpos := (mem_filter.mp hy).2
    change 0<T.dL1 y at hpos
    omega
  have hsum := sum_le_sum hl
  have hsub : T.highLL_R1⊆T.highR1 := filter_subset _ _
  have hle : (∑ y∈T.highLL_R1,T.dL1 y)≤∑ y∈T.highR1,T.dL1 y :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>Nat.zero_le _)
  have h' : (∑ z∈T.Z9s,degIn G T.highLL_R1 z)=∑ y∈T.highLL_R1,T.dZ1 y := h
  unfold H_R1
  rw [h']
  exact hsum.trans hle

theorem h2_budget : T.deg2Z_R1.card≤T.H_R1 := by
  have hloc : ∀ z∈T.deg2Z_R1,1≤degIn G T.highLL_R1 z := by
    intro z hz
    obtain ⟨_,u,hu,huH⟩ := F.degree2_blank_high (mem_filter.mp hz).1 (mem_filter.mp hz).2
    exact card_pos.mpr ⟨u,mem_inter.mpr ⟨(mem_inter.mp hu).1,huH⟩⟩
  have hs := sum_le_sum hloc
  rw [sum_const,nsmul_eq_mul,mul_one] at hs
  have hle : (∑ z∈T.deg2Z_R1,degIn G T.highLL_R1 z)≤∑ z∈T.Z9s,degIn G T.highLL_R1 z :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>Nat.zero_le _)
  exact hs.trans (hle.trans F.highLL_budget)

/-- The single child has exactly one other outside neighbor;
its mass is precisely that neighbor's raw label count. -/
theorem single_other_R1 {u z : V} (hu : u∈T.L9s) (hl : T.lR1 u=1)
    (hz : z∈T.Z9s) (he : G.Adj u z) :
    ∃ x∈T.O9s,G.Adj u x ∧ x≠z ∧ T.thirdNeighbors9 u z={x} ∧ T.massR1 u=T.lR1 x := by
  let A := T.nO_R1 u
  have hA : A.card=2 := F.single_d2 hu hl
  have hzA : z∈A := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he,T.Z_outer_R1 hz⟩
  have hrest : (A.erase z).card=1 := by rw [card_erase_of_mem hzA,hA]
  obtain ⟨x,hx⟩ := card_eq_one.mp hrest
  have hxm : x∈A.erase z := by rw [hx]; simp
  obtain ⟨hne,hxm⟩ := mem_erase.mp hxm
  have heA : A=insert z {x} := by rw [←hx,insert_erase hzA]
  have hM : T.massR1 u=T.lR1 x := by
    change (∑ y∈A,T.lR1 y)=_
    rw [heA,sum_insert (by simpa using hne.symm),sum_singleton,T.Z_l0_R1 hz,zero_add]
  exact ⟨x,(mem_inter.mp hxm).2,(G.mem_neighborFinset _ _).mp (mem_inter.mp hxm).1,hne,hx,hM⟩

theorem marked_low_R1 {z u : V} (hz : z∈T.Z9s) (hu : u∈T.nL_R1 z)
    (hl : T.lR1 u=1) (hM : T.massR1 z≤3) : u∈T.markedR1 := by
  have huL := (mem_inter.mp hu).2
  have he := (G.mem_neighborFinset _ _).mp (mem_inter.mp hu).1
  obtain ⟨x,hx,hex,_,_,hMu⟩ := F.single_other_R1 huL hl hz he.symm
  have hp := F.price (T.L_outer_R1 huL) (T.Z_outer_R1 hz) he.symm
  rw [hl,hMu,T.Z_l0_R1 hz] at hp
  have hlx : 0<T.lR1 x := by omega
  have hxL : x∈T.L9s := by
    apply mem_filter.mpr
    refine ⟨hx,?_⟩
    change 0<T.qR1 x
    by_contra! h
    have h0 := T.raw_label_zero_of_no_spoke9 (by change T.qR1 x=0; omega)
    change T.lR1 x=0 at h0
    omega
  have hL : 0<T.dL1 u := card_pos.mpr ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hex,hxL⟩⟩
  have hZ : 0<T.dZ1 u := card_pos.mpr ⟨z,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he.symm,hz⟩⟩
  exact F.marked_of_neighbors huL hl hL hZ

theorem strong_low_R1 {z u : V} (hz : z∈T.Z9s) (hu : u∈T.nL_R1 z)
    (hl : T.lR1 u=1) (hM : T.massR1 z=2) : u∈T.strongR1 := by
  have hm := F.marked_low_R1 hz hu hl (by omega)
  have huL := (mem_inter.mp hu).2
  have he := (G.mem_neighborFinset _ _).mp (mem_inter.mp hu).1
  obtain ⟨x,hx,hex,_,_,hMu⟩ := F.single_other_R1 huL hl hz he.symm
  have hp := F.price (T.L_outer_R1 huL) (T.Z_outer_R1 hz) he.symm
  rw [hl,hMu,T.Z_l0_R1 hz,hM] at hp
  have hcap := F.lcap hx
  have hlx : T.lR1 x=2 := by omega
  have hxL : x∈T.L9s := by
    apply mem_filter.mpr
    refine ⟨hx,?_⟩
    change 0<T.qR1 x
    by_contra! h
    have h0 := T.raw_label_zero_of_no_spoke9 (by change T.qR1 x=0; omega)
    change T.lR1 x=0 at h0
    omega
  have hh : x∈T.highR1 := mem_filter.mpr ⟨hxL,hlx⟩
  exact mem_filter.mpr ⟨hm,card_pos.mpr ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hex,hh⟩⟩⟩

theorem lowA_marked {z : V} (hz : z∈T.lowA_R1) : 3≤degIn G T.markedR1 z := by
  obtain ⟨hzZ,h0,hM⟩ := mem_filter.mp hz
  have hd := F.blank_degree hzZ
  have hdL : T.dL1 z=3 := by omega
  have hsub : T.nL_R1 z⊆G.neighborFinset z∩T.markedR1 := by
    intro u hu
    have hgap := F.mass_gap hu
    have hpos := T.L_lpos_R1 (mem_inter.mp hu).2
    have hl : T.lR1 u=1 := by omega
    exact mem_inter.mpr ⟨(mem_inter.mp hu).1,F.marked_low_R1 hzZ hu hl (by omega)⟩
  have h := card_le_card hsub
  change T.dL1 z≤degIn G T.markedR1 z at h
  omega

theorem lowB_strong {z : V} (hz : z∈T.lowB_R1) : 2≤degIn G T.strongR1 z := by
  obtain ⟨hzZ,h1,hM⟩ := mem_filter.mp hz
  have hd := F.blank_degree hzZ
  have hdL : T.dL1 z=2 := by omega
  have hsub : T.nL_R1 z⊆G.neighborFinset z∩T.strongR1 := by
    intro u hu
    have hgap := F.mass_gap hu
    have hpos := T.L_lpos_R1 (mem_inter.mp hu).2
    have hl : T.lR1 u=1 := by omega
    exact mem_inter.mpr ⟨(mem_inter.mp hu).1,F.strong_low_R1 hzZ hu hl hM⟩
  have h := card_le_card hsub
  change T.dL1 z≤degIn G T.strongR1 z at h
  omega

theorem nL_three_outer {z : V} (hz : z∈T.Z9s) (h0 : T.dZ1 z=0) :
    ∃ u v w : V,u≠v ∧ u≠w ∧ v≠w ∧ T.nL_R1 z={u,v,w} ∧ T.nO_R1 z={u,v,w} := by
  have hd := F.blank_degree hz
  have hdL : (T.nL_R1 z).card=3 := by change T.dL1 z=3; omega
  obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0<(T.nL_R1 z).card)
  have he : ((T.nL_R1 z).erase u).card=2 := by rw [card_erase_of_mem hu,hdL]
  obtain ⟨v,w,hvw,hset⟩ := card_eq_two.mp he
  have hvm : v∈(T.nL_R1 z).erase u := by rw [hset]; simp
  have hwm : w∈(T.nL_R1 z).erase u := by rw [hset]; simp
  have huv := (mem_erase.mp hvm).1.symm
  have huw := (mem_erase.mp hwm).1.symm
  have hL : T.nL_R1 z={u,v,w} := by rw [←hset,insert_erase hu]
  have hsub : T.nL_R1 z⊆T.nO_R1 z := by
    intro x hx
    exact mem_inter.mpr ⟨(mem_inter.mp hx).1,T.L_outer_R1 (mem_inter.mp hx).2⟩
  have hcard : (T.nO_R1 z).card≤(T.nL_R1 z).card := by
    have h := T.degLZ_R1 z
    change T.dR1 z≤T.dL1 z
    omega
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  exact ⟨u,v,w,huv,huw,hvw,hL,heq.symm.trans hL⟩

theorem nO_third_from_three {z u v w : V} (hne1 : u≠v) (hne2 : u≠w) (hne3 : v≠w)
    (h : T.nO_R1 z={u,v,w}) :
    T.thirdNeighbors9 z u={v,w} ∧ T.thirdNeighbors9 z v={u,w} ∧ T.thirdNeighbors9 z w={u,v} := by
  unfold thirdNeighbors9
  change (T.nO_R1 z).erase u={v,w} ∧ (T.nO_R1 z).erase v={u,w} ∧
    (T.nO_R1 z).erase w={u,v}
  rw [h]
  constructor
  · ext x
    simp only [mem_erase,mem_insert,mem_singleton]
    constructor
    · rintro ⟨h,rfl|rfl|rfl⟩
      · exact (h rfl).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl|rfl)
      · exact ⟨hne1.symm,Or.inr (Or.inl rfl)⟩
      · exact ⟨hne2.symm,Or.inr (Or.inr rfl)⟩
  · constructor
    · ext x
      simp only [mem_erase,mem_insert,mem_singleton]
      constructor
      · rintro ⟨h,rfl|rfl|rfl⟩
        · exact Or.inl rfl
        · exact (h rfl).elim
        · exact Or.inr rfl
      · rintro (rfl|rfl)
        · exact ⟨hne1,Or.inl rfl⟩
        · exact ⟨hne3.symm,Or.inr (Or.inr rfl)⟩
    · ext x
      simp only [mem_erase,mem_insert,mem_singleton]
      constructor
      · rintro ⟨h,rfl|rfl|rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (h rfl).elim
      · rintro (rfl|rfl)
        · exact ⟨hne2,Or.inl rfl⟩
        · exact ⟨hne3,Or.inr (Or.inl rfl)⟩

theorem lowA_strong {z : V} (hz : z∈T.lowA_R1) : 0<degIn G T.strongR1 z := by
  obtain ⟨hzZ,h0,hM⟩ := mem_filter.mp hz
  obtain ⟨u,v,w,huv,huw,hvw,hL,hO⟩ := F.nL_three_outer hzZ h0
  have hu : u∈T.nL_R1 z := by rw [hL]; simp
  have hv : v∈T.nL_R1 z := by rw [hL]; simp
  have hw : w∈T.nL_R1 z := by rw [hL]; simp
  have hdL : T.dL1 z=3 := by have h := F.blank_degree hzZ; omega
  by_contra! hn
  have hlocal : ∀ t∈T.nL_R1 z,∃ x : V,T.lR1 t=1 ∧ T.lR1 x=1 ∧ T.thirdNeighbors9 t z={x} := by
    intro t ht
    have htL := (mem_inter.mp ht).2
    have he := (G.mem_neighborFinset _ _).mp (mem_inter.mp ht).1
    have hgap := F.mass_gap ht
    have hpos := T.L_lpos_R1 htL
    have hl : T.lR1 t=1 := by omega
    have hm := F.marked_low_R1 hzZ ht hl (by omega)
    obtain ⟨x,hx,hex,_,hxN,hMx⟩ := F.single_other_R1 htL hl hzZ he.symm
    have hp := F.price (T.L_outer_R1 htL) (T.Z_outer_R1 hzZ) he.symm
    rw [hl,hMx,T.Z_l0_R1 hzZ,hM] at hp
    have hxcap := F.lcap hx
    have hlx : T.lR1 x=1 := by
      by_contra hne
      have h2 : T.lR1 x=2 := by omega
      have hxL : x∈T.L9s := by
        apply mem_filter.mpr
        refine ⟨hx,?_⟩
        change 0<T.qR1 x
        by_contra! h
        have hz0 := T.raw_label_zero_of_no_spoke9 (by change T.qR1 x=0; omega)
        change T.lR1 x=0 at hz0
        omega
      have hh : x∈T.highR1 := mem_filter.mpr ⟨hxL,h2⟩
      have hstrong : t∈T.strongR1 := mem_filter.mpr ⟨hm,
        card_pos.mpr ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hex,hh⟩⟩⟩
      have hpos' : 0<degIn G T.strongR1 z := card_pos.mpr ⟨t,mem_inter.mpr ⟨(mem_inter.mp ht).1,hstrong⟩⟩
      omega
    exact ⟨x,hl,hlx,hxN⟩
  obtain ⟨x,hu1,hx1,huN⟩ := hlocal u hu
  obtain ⟨y,hv1,hy1,hvN⟩ := hlocal v hv
  obtain ⟨t,hw1,ht1,hwN⟩ := hlocal w hw
  obtain ⟨a,ha⟩ := card_eq_one.mp hu1
  obtain ⟨b,hb⟩ := card_eq_one.mp hv1
  obtain ⟨c,hc⟩ := card_eq_one.mp hw1
  obtain ⟨α,hα⟩ := card_eq_one.mp hx1
  obtain ⟨β,hβ⟩ := card_eq_one.mp hy1
  obtain ⟨γ,hγ⟩ := card_eq_one.mp ht1
  obtain ⟨hzu,hzv,hzw⟩ := F.nO_third_from_three huv huw hvw hO
  have hz' : T.directLabels9 z=∅ := card_eq_zero.mp (T.Z_l0_R1 hzZ)
  exact T.no_three_single_partners9 F.noFar F.noDirect F.Dcases
    (T.L_outer_R1 (mem_inter.mp hu).2) (T.L_outer_R1 (mem_inter.mp hv).2)
    (T.L_outer_R1 (mem_inter.mp hw).2) (T.Z_outer_R1 hzZ)
    ((G.mem_neighborFinset _ _).mp (mem_inter.mp hu).1).symm
    ((G.mem_neighborFinset _ _).mp (mem_inter.mp hv).1).symm
    ((G.mem_neighborFinset _ _).mp (mem_inter.mp hw).1).symm
    ha hb hc hz' hα hβ hγ huN hvN hwN hzu hzv hzw
    (T.raw_singleton_alphabet9 F.cubic F.girth ha)
    (T.raw_singleton_alphabet9 F.cubic F.girth hb)
    (T.raw_singleton_alphabet9 F.cubic F.girth hc)
    (T.raw_singleton_alphabet9 F.cubic F.girth hα)
    (T.raw_singleton_alphabet9 F.cubic F.girth hβ)
    (T.raw_singleton_alphabet9 F.cubic F.girth hγ)

theorem deg1_baseline_marked {z : V} (hz : z∈T.Z9s) (h1 : T.dZ1 z=1) (hM : T.massR1 z=3) :
    0<degIn G T.markedR1 z := by
  have hd := F.blank_degree hz
  have hdL : T.dL1 z=2 := by omega
  have hex : ∃ u∈T.nL_R1 z,T.lR1 u=1 := by
    by_contra! hn
    have hloc : ∀ u∈T.nL_R1 z,2≤T.lR1 u := by
      intro u hu
      have hp := T.L_lpos_R1 (mem_inter.mp hu).2
      have hne := hn u hu
      omega
    have hs := sum_le_sum hloc
    rw [sum_const,nsmul_eq_mul] at hs
    have h : (∑ y∈T.nL_R1 z,T.lR1 y)=3 := (T.massL_R1 z).symm.trans hM
    change T.dL1 z*2≤_ at hs
    omega
  obtain ⟨u,hu,hl⟩ := hex
  exact card_pos.mpr ⟨u,mem_inter.mpr ⟨(mem_inter.mp hu).1,F.marked_low_R1 hz hu hl (by omega)⟩⟩

theorem ordC_marked {z : V} (hz : z∈T.ordC_R1) : 0<degIn G T.markedR1 z := by
  obtain ⟨hzZ,h0,hM⟩ := mem_filter.mp hz
  have hd := F.blank_degree hzZ
  have hdL : (T.nL_R1 z).card=3 := by change T.dL1 z=3; omega
  have hex : ∃ w∈T.nL_R1 z,T.lR1 w=2 := by
    by_contra! hn
    have hloc : ∀ w∈T.nL_R1 z,T.lR1 w=1 := by
      intro w hw
      have hpos := T.L_lpos_R1 (mem_inter.mp hw).2
      have hcap := F.lcap (T.L_outer_R1 (mem_inter.mp hw).2)
      have hne := hn w hw
      omega
    rw [T.massL_R1,sum_congr rfl hloc,sum_const,nsmul_eq_mul,mul_one,hdL] at hM
    omega
  obtain ⟨w,hw,hw2⟩ := hex
  have hrest : ((T.nL_R1 z).erase w).card=2 := by rw [card_erase_of_mem hw,hdL]
  obtain ⟨u,v,huv,hset⟩ := card_eq_two.mp hrest
  have hum : u∈(T.nL_R1 z).erase w := by rw [hset]; simp
  have hvm : v∈(T.nL_R1 z).erase w := by rw [hset]; simp
  obtain ⟨huw,hu⟩ := mem_erase.mp hum
  obtain ⟨hvw,hv⟩ := mem_erase.mp hvm
  have hL : T.nL_R1 z={w,u,v} := by rw [←hset,insert_erase hw]
  have hsub : T.nL_R1 z⊆T.nO_R1 z := fun x hx=>mem_inter.mpr
    ⟨(mem_inter.mp hx).1,T.L_outer_R1 (mem_inter.mp hx).2⟩
  have hcard : (T.nO_R1 z).card≤(T.nL_R1 z).card := by
    have h := T.degLZ_R1 z
    change T.dR1 z≤T.dL1 z
    omega
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hO : T.nO_R1 z={w,u,v} := heq.symm.trans hL
  have hM' := T.massL_R1 z
  change T.massR1 z = ∑ y∈T.nL_R1 z,T.lR1 y at hM'
  rw [hL,sum_insert (by simp [huw.symm,hvw.symm]),sum_pair huv,hw2] at hM'
  have hupos := T.L_lpos_R1 (mem_inter.mp hu).2
  have hvpos := T.L_lpos_R1 (mem_inter.mp hv).2
  have hu1 : T.lR1 u=1 := by omega
  have hv1 : T.lR1 v=1 := by omega
  by_contra! hn
  have hlocal : ∀ t∈T.nL_R1 z,T.lR1 t=1→
      ∃ x : V,T.directLabels9 x=∅ ∧ T.thirdNeighbors9 t z={x} := by
    intro t ht hl
    have htL := (mem_inter.mp ht).2
    have he := (G.mem_neighborFinset _ _).mp (mem_inter.mp ht).1
    obtain ⟨x,hx,hex,_,hxN,_⟩ := F.single_other_R1 htL hl hzZ he.symm
    have hxl : T.lR1 x=0 := by
      by_contra! hl'
      have hxL : x∈T.L9s := by
        apply mem_filter.mpr
        refine ⟨hx,?_⟩
        change 0<T.qR1 x
        by_contra! h
        have h0' := T.raw_label_zero_of_no_spoke9 (by change T.qR1 x=0; omega)
        change T.lR1 x=0 at h0'
        omega
      have hLpos : 0<T.dL1 t := card_pos.mpr ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hex,hxL⟩⟩
      have hZpos : 0<T.dZ1 t := card_pos.mpr ⟨z,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he.symm,hzZ⟩⟩
      have hm := F.marked_of_neighbors htL hl hLpos hZpos
      have hpos : 0<degIn G T.markedR1 z := card_pos.mpr ⟨t,mem_inter.mpr ⟨(mem_inter.mp ht).1,hm⟩⟩
      omega
    exact ⟨x,card_eq_zero.mp hxl,hxN⟩
  obtain ⟨x,hx,huN⟩ := hlocal u hu hu1
  obtain ⟨y,hy,hvN⟩ := hlocal v hv hv1
  obtain ⟨a,ha⟩ := card_eq_one.mp hu1
  obtain ⟨b,hb⟩ := card_eq_one.mp hv1
  obtain ⟨c,d,hcd,hcdset⟩ := card_eq_two.mp hw2
  have hwH : w∈T.highR1 := mem_filter.mpr ⟨(mem_inter.mp hw).2,hw2⟩
  have hsep := F.high_sep hwH hcd hcdset
  have hsets : ({w,u,v} : Finset V)={u,v,w} := by
    ext k
    simp only [mem_insert,mem_singleton]
    constructor
    · rintro (h|h|h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rintro (h|h|h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
  have hO' : T.nO_R1 z={u,v,w} := hO.trans hsets
  obtain ⟨hzu,hzv,_⟩ := F.nO_third_from_three huv huw hvw hO'
  exact T.no_two_unmarked_four9 F.noFar F.noDirect
    (T.L_outer_R1 (mem_inter.mp hu).2) (T.L_outer_R1 (mem_inter.mp hv).2) (T.Z_outer_R1 hzZ)
    ((G.mem_neighborFinset _ _).mp (mem_inter.mp hu).1).symm
    ((G.mem_neighborFinset _ _).mp (mem_inter.mp hv).1).symm
    ha hb (card_eq_zero.mp (T.Z_l0_R1 hzZ)) hcdset hx hy huN hvN hzu hzv hsep

end R1Context9
#print axioms R1Context9.blank_degree_le_two
#print axioms R1Context9.degree2_blank_high
#print axioms R1Context9.h2_budget
#print axioms R1Context9.single_other_R1
#print axioms R1Context9.lowA_marked
#print axioms R1Context9.lowB_strong
#print axioms R1Context9.lowA_strong
#print axioms R1Context9.deg1_baseline_marked
#print axioms R1Context9.ordC_marked

end Cycle9Frame
end Erdos934Subcubic
