/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CycleNineR2LossFive
import CycleNineDegreeSum
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace Cycle9Frame
variable (T : Cycle9Frame G)
structure R2EdgeContext where
  cubic : CubicOnSupport G
  girth : GirthSix G
  edges : G.edgeFinset.card=48
  noFar : ¬HasFarEdges G 4
  spokes : T.X9s.card=7
namespace R2EdgeContext
variable {T} (F : T.R2EdgeContext)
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
    (∑ z∈T.highR2,T.dR1 z)≤6 := by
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
  have hloss := T.seven_spoke_r2_loss_exact_four F.cubic F.girth F.edges F.noFar F.spokes
  rw [hH,hloss,F.q_total,F.raw_total,F.q_loss_total] at hsum
  omega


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


theorem high_blank_budget :
    (∑ z∈T.Z9s,degIn G T.highR2 z)≤6 := by
  rw [degIn_symm G T.Z9s T.highR2]
  have hlo : ∀ z∈T.highR2, T.dZ1 z≤T.dR1 z := by
    intro z hz
    have h := T.degLZ_R1 z
    omega
  exact (sum_le_sum hlo).trans F.high_degree_budget


theorem positive_blank_internal_eq :
    (∑ z∈T.Z9s,T.dZ1 z)=(∑ z∈T.L9s,T.dL1 z) := by
  have hL : (∑ z∈T.L9s,T.dL1 z)+(∑ z∈T.L9s,T.dZ1 z)=18 := by
    rw [←sum_add_distrib,sum_congr rfl (fun z _=>T.degLZ_R1 z)]
    exact F.positive_total_degree
  have hZ : (∑ z∈T.Z9s,T.dL1 z)+(∑ z∈T.Z9s,T.dZ1 z)=18 := by
    rw [←sum_add_distrib,sum_congr rfl (fun z _=>T.degLZ_R1 z)]
    exact F.blank_total_degree
  have hc := degIn_symm G T.L9s T.Z9s
  change (∑ z∈T.L9s,T.dZ1 z)=∑ z∈T.Z9s,T.dL1 z at hc
  omega

theorem zero_positive_local (hPP : (∑ z∈T.L9s,T.dL1 z)=0)
    {z : V} (hz : z∈T.L9s) : T.dL1 z=0 := by
  have h := single_le_sum (f:=T.dL1) (fun _ _=>Nat.zero_le _) hz
  omega

theorem zero_blank_local (hPP : (∑ z∈T.L9s,T.dL1 z)=0)
    {z : V} (hz : z∈T.Z9s) : T.dZ1 z=0 := by
  have h := single_le_sum (f:=T.dZ1) (fun _ _=>Nat.zero_le _) hz
  rw [F.positive_blank_internal_eq,hPP] at h
  omega

theorem positive_neighbors_blank (hPP : (∑ z∈T.L9s,T.dL1 z)=0)
    {x y : V} (hx : x∈T.L9s) (hy : y∈T.O9s) (he : G.Adj x y) : y∈T.Z9s := by
  rw [←T.outer_partition_R1] at hy
  rcases mem_union.mp hy with hyL|hyZ
  · have hp : 0<T.dL1 x := card_pos.mpr ⟨y,mem_inter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr he,hyL⟩⟩
    rw [F.zero_positive_local hPP hx] at hp
    omega
  · exact hyZ

theorem blank_neighbors_positive (hPP : (∑ z∈T.L9s,T.dL1 z)=0)
    {x y : V} (hx : x∈T.Z9s) (hy : y∈T.O9s) (he : G.Adj x y) : y∈T.L9s := by
  rw [←T.outer_partition_R1] at hy
  rcases mem_union.mp hy with hyL|hyZ
  · exact hyL
  · have hp : 0<T.dZ1 x := card_pos.mpr ⟨y,mem_inter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr he,hyZ⟩⟩
    rw [F.zero_blank_local hPP hx] at hp
    omega

theorem zero_PP_blank_has_high (hPP : (∑ z∈T.L9s,T.dL1 z)=0)
    {z : V} (hz : z∈T.Z9s) :
    0<degIn G T.highR2 z := by
  by_contra! hh
  have hz0 : degIn G T.highR2 z=0 := by omega
  have hd := F.qd3 (T.Z_outer_R1 hz)
  rw [T.Z_q0_R1 hz,zero_add] at hd
  have hsplit := T.degLZ_R1 z
  have hzero := F.zero_blank_local hPP hz
  have hp : 0<T.dL1 z := by omega
  obtain ⟨x,hx⟩ := card_pos.mp hp
  have hm := F.noHigh_neighbor_marked hz hz0 hx
  have h1 : T.dL1 x=1 := (mem_filter.mp hm).2.2.1
  have h0 := F.zero_positive_local hPP (mem_inter.mp hx).2
  omega

/-- Six available high-neighbor incidences are all consumed, with
exactly one high neighbor at each blank, under zero PP incidence. -/
theorem zero_PP_blank_high_one (hPP : (∑ z∈T.L9s,T.dL1 z)=0)
    {z : V} (hz : z∈T.Z9s) :
    degIn G T.highR2 z=1 := by
  have hlo : ∀ z∈T.Z9s,1≤degIn G T.highR2 z := by
    intro z hz
    have h := F.zero_PP_blank_has_high hPP hz
    omega
  by_contra hh
  have hgt : 1<degIn G T.highR2 z := by have h := hlo z hz; omega
  have hs := sum_lt_sum hlo ⟨z,hz,hgt⟩
  rw [sum_const,nsmul_eq_mul,mul_one,F.cards.1] at hs
  have hcap := F.high_blank_budget
  omega

/-- Some one-parent child comes from a double-labelled spoke,
and hence has two raw labels at cyclic separation four. -/
theorem exists_double_raw_child :
    ∃ x∈T.L9s,T.qR1 x=1 ∧
      ∃ c d : Fin 9,T.directLabels9 x={c,d} ∧ min (c-d).val (d-c).val=4 := by
  classical
  have hex : ∃ p∈T.X9s,degIn G T.C9s p=2 := by
    by_contra! hh
    have hlo : ∀ p∈T.X9s,degIn G T.C9s p=1 := by
      intro p hp
      have hx := T.spoke_cycle_positive9 hp
      have hy := T.spoke_cycle_card_le_two9 F.cubic F.girth hp
      have hk := hh p hp
      omega
    have hs := T.cycle9_spoke_incidence F.cubic F.girth
    rw [sum_congr rfl hlo,sum_const,nsmul_eq_mul,mul_one,F.spokes] at hs
    omega
  obtain ⟨p,hp,hpC⟩ := hex
  have hdirect : degIn G T.X9s p=0 := by
    have h := single_le_sum (f:=degIn G T.X9s) (fun _ _=>Nat.zero_le _) hp
    rw [F.case_data.1] at h
    omega
  have hd := T.spoke_degree_partition9 F.cubic F.girth hp
  have hout : degIn G T.O9s p=1 := by omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<degIn G T.O9s p by omega)
  obtain ⟨hxe,hxO⟩ := mem_inter.mp hx
  have he := (G.mem_neighborFinset _ _).mp hxe
  have hpB : p∈G.neighborFinset x∩T.X9s := mem_inter.mpr
    ⟨(G.mem_neighborFinset _ _).mpr he.symm,hp⟩
  have hqpos : 0<T.qR1 x := card_pos.mpr ⟨p,hpB⟩
  have hqcap := F.qcap hxO
  have hq1 : T.qR1 x=1 := by
    by_contra hh
    have hq2 : T.qR1 x=2 := by omega
    obtain ⟨i,_,hip⟩ := mem_image.mp hp
    let r := spokeRep9 T.DoubleSet i
    have hr : r∈spokeReps9 T.DoubleSet := mem_filter.mpr ⟨mem_univ _,
      spokeRep9_idem _ (T.doubleSet_sparse F.cubic F.girth) i⟩
    have hrp : T.X r=p := (T.actual_spoke_rep F.cubic F.girth i).trans hip
    have hrc : r∈T.childLabels9 x := mem_filter.mpr ⟨hr,hrp.symm ▸ he⟩
    have hsingle := T.seven_spoke_r2_shared_parent_singleton F.cubic F.girth
      F.edges F.noFar F.spokes hxO hq2 hrc
    rw [hrp] at hsingle
    omega
  have hB : G.neighborFinset x∩T.X9s={p} := by
    apply (eq_of_subset_of_card_le (singleton_subset_iff.mpr hpB) ?_).symm
    rw [card_singleton]
    exact le_of_eq hq1
  have hw := T.q1_raw_weight9 F.cubic F.girth hB
  change T.lR1 x=degIn G T.C9s p at hw
  rw [hpC] at hw
  obtain ⟨c,d,hcd,hraw⟩ := card_eq_two.mp hw
  exact ⟨x,mem_filter.mpr ⟨hxO,hqpos⟩,hq1,c,d,hraw,
    T.raw_double_single_parent_four9 F.cubic F.girth hcd hq1 hraw⟩

/-- No positive-positive outer edges are impossible: an
actual cyclic-distance-four double-spoke label would have to
serve as a distance-two exact paired arc cover. -/
theorem no_zero_PP (hPP : (∑ z∈T.L9s,T.dL1 z)=0) : False := by
  classical
  obtain ⟨x,hxL,hxq,c,d,hrawX,hgap⟩ := F.exists_double_raw_child
  have hxH : x∈T.highR2 := by
    refine mem_filter.mpr ⟨hxL,?_⟩
    change 2≤(T.directLabels9 x).card
    -- The separation-four pair is distinct.
    have hcd : c≠d := by intro h; subst d; simp at hgap
    rw [hrawX,card_pair hcd]
  have hxO := T.L_outer_R1 hxL
  have hxdeg := F.qd3 hxO
  have hp : 0<T.dR1 x := by omega
  obtain ⟨z,hz⟩ := card_pos.mp hp
  obtain ⟨hxz,hzO⟩ := mem_inter.mp hz
  have he := (G.mem_neighborFinset _ _).mp hxz
  have hzZ := F.positive_neighbors_blank hPP hxL hzO he
  let B := G.neighborFinset z∩T.L9s
  have hxB : x∈B := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he.symm,hxL⟩
  have hzdeg := F.qd3 hzO
  rw [T.Z_q0_R1 hzZ,zero_add] at hzdeg
  have hB : B.card=3 := by
    have hsplit := T.degLZ_R1 z
    have hzero := F.zero_blank_local hPP hzZ
    change T.dL1 z=3
    omega
  have hB2 : (B.erase x).card=2 := by rw [card_erase_of_mem hxB,hB]
  obtain ⟨u,v,huv,hpair⟩ := card_eq_two.mp hB2
  have hum : u∈B.erase x := by rw [hpair]; simp
  have hvm : v∈B.erase x := by rw [hpair]; simp
  obtain ⟨hux,huB⟩ := mem_erase.mp hum
  obtain ⟨hvx,hvB⟩ := mem_erase.mp hvm
  have huL : u∈T.L9s := (mem_inter.mp huB).2
  have hvL : v∈T.L9s := (mem_inter.mp hvB).2
  have hzu := (G.mem_neighborFinset _ _).mp (mem_inter.mp huB).1
  have hzv := (G.mem_neighborFinset _ _).mp (mem_inter.mp hvB).1
  have hxHigh : x∈G.neighborFinset z∩T.highR2 :=
    mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he.symm,hxH⟩
  have hHigh : G.neighborFinset z∩T.highR2={x} := by
    apply (eq_of_subset_of_card_le (singleton_subset_iff.mpr hxHigh) ?_).symm
    rw [card_singleton]
    exact le_of_eq (F.zero_PP_blank_high_one hPP hzZ)
  have huNH : u∉T.highR2 := by
    intro hh
    have hmem : u∈G.neighborFinset z∩T.highR2 := mem_inter.mpr ⟨(mem_inter.mp huB).1,hh⟩
    rw [hHigh,mem_singleton] at hmem
    exact hux hmem
  have hvNH : v∉T.highR2 := by
    intro hh
    have hmem : v∈G.neighborFinset z∩T.highR2 := mem_inter.mpr ⟨(mem_inter.mp hvB).1,hh⟩
    rw [hHigh,mem_singleton] at hmem
    exact hvx hmem
  have hu1 : T.lR1 u=1 := by
    have hp' := T.L_lpos_R1 huL
    by_contra hh
    exact huNH (mem_filter.mpr ⟨huL,by omega⟩)
  have hv1 : T.lR1 v=1 := by
    have hp' := T.L_lpos_R1 hvL
    by_contra hh
    exact hvNH (mem_filter.mpr ⟨hvL,by omega⟩)
  obtain ⟨a,hrawU⟩ := card_eq_one.mp hu1
  obtain ⟨b,hrawV⟩ := card_eq_one.mp hv1
  have hrawZ : T.directLabels9 z=∅ := card_eq_zero.mp (T.Z_l0_R1 hzZ)
  have hblank : ∀ y∈G.neighborFinset z∩T.O9s,y∈B := by
    intro y hy
    exact mem_inter.mpr ⟨(mem_inter.mp hy).1,F.blank_neighbors_positive hPP hzZ
      (mem_inter.mp hy).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)⟩
  have hBshape : B={x,u,v} := by
    rw [←insert_erase hxB,hpair]
  have hn := T.zero_direct_no_adj9 F.case_data.1
  have hcoverU : TightArc9 a b c d := by
    apply T.tightArc9_of_outer_edge F.noFar hn (T.L_outer_R1 huL) hzO hzu.symm hrawU hrawZ
    · intro y hy
      have hy' := (mem_erase.mp hy).2
      have hyZ := F.positive_neighbors_blank hPP huL (mem_inter.mp hy').2
        ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy').1)
      rw [card_eq_zero.mp (T.Z_l0_R1 hyZ)]
      exact empty_subset _
    · intro y hy
      have hy' := (mem_erase.mp hy).2
      have hyB := hblank y hy'
      rw [hBshape,mem_insert,mem_insert,mem_singleton] at hyB
      rcases hyB with rfl|rfl|rfl
      · rw [hrawX]
        intro k hk
        simp only [mem_insert,mem_singleton] at hk ⊢
        exact Or.inr hk
      · exact ((mem_erase.mp hy).1 rfl).elim
      · rw [hrawV]
        intro k hk
        simp only [mem_singleton] at hk
        simp [hk]
  have hcoverV : TightArc9 b a c d := by
    apply T.tightArc9_of_outer_edge F.noFar hn (T.L_outer_R1 hvL) hzO hzv.symm hrawV hrawZ
    · intro y hy
      have hy' := (mem_erase.mp hy).2
      have hyZ := F.positive_neighbors_blank hPP hvL (mem_inter.mp hy').2
        ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy').1)
      rw [card_eq_zero.mp (T.Z_l0_R1 hyZ)]
      exact empty_subset _
    · intro y hy
      have hy' := (mem_erase.mp hy).2
      have hyB := hblank y hy'
      rw [hBshape,mem_insert,mem_insert,mem_singleton] at hyB
      rcases hyB with rfl|rfl|rfl
      · rw [hrawX]
        intro k hk
        simp only [mem_insert,mem_singleton] at hk ⊢
        exact Or.inr hk
      · rw [hrawU]
        intro k hk
        simp only [mem_singleton] at hk
        simp [hk]
      · exact ((mem_erase.mp hy).1 rfl).elim
  have h2 := paired_tight9 hcoverU hcoverV
  omega

/-- Every positive raw label is at most two in the residual loss-four
case (the q2 case uses the new singleton-parent/weight-two result). -/
theorem raw_cap {z : V} (hz : z∈T.O9s) : T.lR1 z≤2 := by
  have hq := F.qcap hz
  by_cases h0 : T.qR1 z=0
  · change (T.directLabels9 z).card≤2
    rw [T.raw_label_zero_of_no_spoke9 h0]
    decide
  · by_cases h1 : T.qR1 z=1
    · rcases T.q1_raw_weight_cases9 F.cubic F.girth h1 with h|h <;>
        change T.lR1 z=_ at h <;> omega
    · have h2 : T.qR1 z=2 := by omega
      rw [T.seven_spoke_r2_each_shared_weight_two F.cubic F.girth F.edges F.noFar F.spokes hz h2]

theorem mass_cap (z : V) : T.massR1 z≤2*T.dL1 z := by
  have h := sum_le_sum (fun y (hy : y∈G.neighborFinset z∩T.L9s)=>
    F.raw_cap (T.L_outer_R1 (mem_inter.mp hy).2))
  rw [T.massL_R1]
  simpa [Nat.mul_comm,degIn] using h

theorem cost_budget :
    (∑ z∈T.O9s,T.qR1 z*T.massR1 z)≤6 :=
  (T.seven_spoke_r2_weighted_slack F.cubic F.girth F.edges F.noFar F.spokes).1

theorem local_cost_ge {z : V} (hz : z∈T.L9s) : T.dL1 z≤T.qR1 z*T.massR1 z := by
  have h := T.mass_ge_dL_R1 z
  have hq := T.L_qpos_R1 hz
  have h' := Nat.mul_le_mul_right (T.massR1 z) (show 1≤T.qR1 z by omega)
  exact h.trans (by simpa using h')

theorem positive_internal_le_six : (∑ z∈T.L9s,T.dL1 z)≤6 := by
  have hsum := sum_le_sum (fun z hz=>F.local_cost_ge hz)
  have hle : (∑ z∈T.L9s,T.qR1 z*T.massR1 z)≤
      ∑ z∈T.O9s,T.qR1 z*T.massR1 z :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>Nat.zero_le _)
  exact hsum.trans (hle.trans F.cost_budget)

/-- The three-edge PP boundary saturates all directed cost. -/
theorem cost_exact_of_PP3 (hPP : (∑ z∈T.L9s,T.dL1 z)=6)
    {z : V} (hz : z∈T.L9s) : T.qR1 z*T.massR1 z=T.dL1 z := by
  have hlo := F.local_cost_ge hz
  by_contra hh
  have hlt : T.dL1 z<T.qR1 z*T.massR1 z := by omega
  have hsum := sum_lt_sum (fun z hz=>F.local_cost_ge hz) ⟨z,hz,hlt⟩
  have hle : (∑ z∈T.L9s,T.qR1 z*T.massR1 z)≤
      ∑ z∈T.O9s,T.qR1 z*T.massR1 z :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>Nat.zero_le _)
  have hcap := F.cost_budget
  omega

theorem PP3_no_high_neighbor (hPP : (∑ z∈T.L9s,T.dL1 z)=6)
    {u v : V} (hu : u∈T.highR2) (hv : v∈T.L9s) : ¬G.Adj u v := by
  intro he
  have huL := (mem_filter.mp hu).1
  have hmem : u∈G.neighborFinset v∩T.L9s := mem_inter.mpr
    ⟨(G.mem_neighborFinset _ _).mpr he.symm,huL⟩
  have hlo : ∀ y∈G.neighborFinset v∩T.L9s,1≤T.lR1 y :=
    fun y hy=>T.L_lpos_R1 (mem_inter.mp hy).2
  have hstrict : 1<T.lR1 u := (mem_filter.mp hu).2
  have hsum := sum_lt_sum hlo ⟨u,hmem,hstrict⟩
  rw [sum_const,nsmul_eq_mul,mul_one,←T.massL_R1 v] at hsum
  change T.dL1 v<T.massR1 v at hsum
  have hq := T.L_qpos_R1 hv
  have hcost := F.cost_exact_of_PP3 hPP hv
  have hle := Nat.mul_le_mul_right (T.massR1 v) (show 1≤T.qR1 v by omega)
  simp only [one_mul] at hle
  omega

theorem PP3_high_mass_zero (hPP : (∑ z∈T.L9s,T.dL1 z)=6)
    {u : V} (hu : u∈T.highR2) : T.massR1 u=0 := by
  have hset : G.neighborFinset u∩T.L9s=∅ := by
    ext y
    constructor
    · intro hy
      exact (F.PP3_no_high_neighbor hPP hu (mem_inter.mp hy).2
        ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)).elim
    · intro hy
      simp at hy
  rw [T.massL_R1,hset]
  simp

theorem PP3_cross_price_le_two (hPP : (∑ z∈T.L9s,T.dL1 z)=6)
    {x : V} (hx : x∈T.L9s) (hcross : 0<T.dZ1 x) :
    T.lR1 x+T.massR1 x≤2 := by
  by_cases hH : x∈T.highR2
  · rw [F.PP3_high_mass_zero hPP hH,add_zero]
    exact F.raw_cap (T.L_outer_R1 hx)
  · have hl : T.lR1 x=1 := by
      have hlo := T.L_lpos_R1 hx
      by_contra hh
      exact hH (mem_filter.mpr ⟨hx,by omega⟩)
    have hqPos := T.L_qpos_R1 hx
    have hqLe := T.raw_label_ge_spokes9 x
    change T.qR1 x≤T.lR1 x at hqLe
    have hq : T.qR1 x=1 := by omega
    have hd := F.qd3 (T.L_outer_R1 hx)
    have hsplit := T.degLZ_R1 x
    have hcost := F.cost_exact_of_PP3 hPP hx
    rw [hq,one_mul] at hcost
    omega

theorem PP3_blank_internal_le_one (hPP : (∑ z∈T.L9s,T.dL1 z)=6)
    {z : V} (hz : z∈T.Z9s) : T.dZ1 z≤1 := by
  have hd := F.qd3 (T.Z_outer_R1 hz)
  rw [T.Z_q0_R1 hz,zero_add] at hd
  have hsplit := T.degLZ_R1 z
  have hm := F.mass_cap z
  by_contra! hh
  have hcase : T.dZ1 z=2 ∨ T.dZ1 z=3 := by omega
  rcases hcase with h2|h3
  · have hpos : 0<T.dL1 z := by omega
    obtain ⟨x,hx⟩ := card_pos.mp hpos
    obtain ⟨hxe,hxL⟩ := mem_inter.mp hx
    have he := (G.mem_neighborFinset _ _).mp hxe
    have hcross : 0<T.dZ1 x := card_pos.mpr ⟨z,mem_inter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr he.symm,hz⟩⟩
    have hxprice := F.PP3_cross_price_le_two hPP hxL hcross
    have hprice := F.price (T.Z_outer_R1 hz) (T.L_outer_R1 hxL) he
    rw [T.Z_l0_R1 hz,zero_add] at hprice
    omega
  · have hpos : 0<T.dZ1 z := by omega
    obtain ⟨x,hx⟩ := card_pos.mp hpos
    obtain ⟨hxe,hxZ⟩ := mem_inter.mp hx
    have he := (G.mem_neighborFinset _ _).mp hxe
    have hcross : 0<T.dZ1 x := card_pos.mpr ⟨z,mem_inter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr he.symm,hz⟩⟩
    have hxd := F.qd3 (T.Z_outer_R1 hxZ)
    rw [T.Z_q0_R1 hxZ,zero_add] at hxd
    have hxsplit := T.degLZ_R1 x
    have hxm := F.mass_cap x
    have hprice := F.price (T.Z_outer_R1 hz) (T.Z_outer_R1 hxZ) he
    rw [T.Z_l0_R1 hz,T.Z_l0_R1 hxZ] at hprice
    omega

theorem PP3_blank_internal_one (hPP : (∑ z∈T.L9s,T.dL1 z)=6)
    {z : V} (hz : z∈T.Z9s) : T.dZ1 z=1 := by
  have hloc : ∀ z∈T.Z9s,T.dZ1 z≤1 := fun z hz=>F.PP3_blank_internal_le_one hPP hz
  by_contra h
  have hlt : T.dZ1 z<1 := by have h' := hloc z hz; omega
  have hs := sum_lt_sum hloc ⟨z,hz,hlt⟩
  rw [sum_const,nsmul_eq_mul,mul_one,F.cards.1,F.positive_blank_internal_eq,hPP] at hs
  omega

theorem PP3_blank_cross_two (hPP : (∑ z∈T.L9s,T.dL1 z)=6)
    {z : V} (hz : z∈T.Z9s) : T.dL1 z=2 := by
  have hd := F.qd3 (T.Z_outer_R1 hz)
  rw [T.Z_q0_R1 hz,zero_add] at hd
  have hs := T.degLZ_R1 z
  rw [F.PP3_blank_internal_one hPP hz] at hs
  omega

theorem PP3_blank_has_high (hPP : (∑ z∈T.L9s,T.dL1 z)=6)
    {z : V} (hz : z∈T.Z9s) : 0<degIn G T.highR2 z := by
  by_contra! hh
  have hz0 : degIn G T.highR2 z=0 := by omega
  have hloc : ∀ x∈G.neighborFinset z∩T.L9s,T.lR1 x≤1 := by
    intro x hx
    by_contra! h
    have xH : x∈T.highR2 := mem_filter.mpr ⟨(mem_inter.mp hx).2,by omega⟩
    have hp : 0<degIn G T.highR2 z := card_pos.mpr ⟨x,mem_inter.mpr ⟨(mem_inter.mp hx).1,xH⟩⟩
    omega
  have hmass : T.massR1 z≤T.dL1 z := by
    rw [T.massL_R1]
    simpa [degIn] using sum_le_sum hloc
  have hTwo := F.PP3_blank_cross_two hPP hz
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<T.dL1 z by omega)
  obtain ⟨hxe,hxL⟩ := mem_inter.mp hx
  have he := (G.mem_neighborFinset _ _).mp hxe
  have hcross : 0<T.dZ1 x := card_pos.mpr ⟨z,mem_inter.mpr
    ⟨(G.mem_neighborFinset _ _).mpr he.symm,hz⟩⟩
  have hxprice := F.PP3_cross_price_le_two hPP hxL hcross
  have hprice := F.price (T.Z_outer_R1 hz) (T.L_outer_R1 hxL) he
  rw [T.Z_l0_R1 hz,zero_add] at hprice
  omega

theorem PP3_blank_high_one (hPP : (∑ z∈T.L9s,T.dL1 z)=6)
    {z : V} (hz : z∈T.Z9s) : degIn G T.highR2 z=1 := by
  have hlo : ∀ z∈T.Z9s,1≤degIn G T.highR2 z := by
    intro z hz
    have h := F.PP3_blank_has_high hPP hz
    omega
  by_contra hh
  have hgt : 1<degIn G T.highR2 z := by have h := hlo z hz; omega
  have hs := sum_lt_sum hlo ⟨z,hz,hgt⟩
  rw [sum_const,nsmul_eq_mul,mul_one,F.cards.1] at hs
  have hcap := F.high_blank_budget
  omega

theorem PP3_blank_mass_le_three (hPP : (∑ z∈T.L9s,T.dL1 z)=6)
    {z : V} (hz : z∈T.Z9s) : T.massR1 z≤3 := by
  have hloc : ∀ y∈G.neighborFinset z∩T.L9s,T.lR1 y≤1+(if y∈T.highR2 then 1 else 0) := by
    intro y hy
    have hyL := (mem_inter.mp hy).2
    by_cases hh : y∈T.highR2
    · rw [ite_eq_left hh]
      exact F.raw_cap (T.L_outer_R1 hyL)
    · rw [ite_eq_right hh]
      by_contra! h
      exact hh (mem_filter.mpr ⟨hyL,by omega⟩)
  have hsum := sum_le_sum hloc
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,←sum_filter,sum_const,nsmul_eq_mul,mul_one] at hsum
  have hset : (G.neighborFinset z∩T.L9s).filter (fun y=>y∈T.highR2)=G.neighborFinset z∩T.highR2 := by
    ext y
    constructor
    · rintro h
      exact mem_inter.mpr ⟨(mem_inter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
    · rintro h
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp h).1,
        (mem_filter.mp (mem_inter.mp h).2).1⟩,(mem_inter.mp h).2⟩
  rw [hset] at hsum
  change (∑ y∈G.neighborFinset z∩T.L9s,T.lR1 y)≤T.dL1 z+degIn G T.highR2 z at hsum
  rw [←T.massL_R1,F.PP3_blank_cross_two hPP hz,F.PP3_blank_high_one hPP hz] at hsum
  exact hsum

theorem PP3_blank_marked (hPP : (∑ z∈T.L9s,T.dL1 z)=6)
    {z : V} (hz : z∈T.Z9s) : 0<degIn G T.markedR1 z := by
  have h := F.PP3_blank_cross_two hPP hz
  have hH := F.PP3_blank_high_one hPP hz
  obtain ⟨x,hx,hxH⟩ : ∃ x∈G.neighborFinset z∩T.L9s,x∉T.highR2 := by
    by_contra! hh
    have hsub : G.neighborFinset z∩T.L9s⊆G.neighborFinset z∩T.highR2 :=
      fun x hx=>mem_inter.mpr ⟨(mem_inter.mp hx).1,hh x hx⟩
    have hle := card_le_card hsub
    change T.dL1 z≤degIn G T.highR2 z at hle
    omega
  obtain ⟨hxe,hxL⟩ := mem_inter.mp hx
  have he := (G.mem_neighborFinset _ _).mp hxe
  have hx1 : T.lR1 x=1 := by
    have hp := T.L_lpos_R1 hxL
    by_contra hh
    exact hxH (mem_filter.mpr ⟨hxL,by omega⟩)
  have hxqPos := T.L_qpos_R1 hxL
  have hxqLe := T.raw_label_ge_spokes9 x
  change T.qR1 x≤T.lR1 x at hxqLe
  have hxq : T.qR1 x=1 := by omega
  have hd := F.qd3 (T.L_outer_R1 hxL)
  have hsplit := T.degLZ_R1 x
  have hxDpos : 0<T.dZ1 x := card_pos.mpr ⟨z,mem_inter.mpr
    ⟨(G.mem_neighborFinset _ _).mpr he.symm,hz⟩⟩
  have hprice := F.price (T.Z_outer_R1 hz) (T.L_outer_R1 hxL) he
  rw [T.Z_l0_R1 hz,hx1] at hprice
  have hzM := F.PP3_blank_mass_le_three hPP hz
  have hcost := F.cost_exact_of_PP3 hPP hxL
  rw [hxq,one_mul] at hcost
  have hxmark : x∈T.markedR1 := mem_filter.mpr ⟨hxL,hx1,by omega,by omega⟩
  exact card_pos.mpr ⟨x,mem_inter.mpr ⟨hxe,hxmark⟩⟩

theorem low_count :
    (T.L9s.filter fun x=>T.lR1 x=1).card=6 := by
  classical
  let A := T.L9s.filter fun x=>T.lR1 x=1
  let H := T.highR2
  have hpart : A∪H=T.L9s := by
    ext x
    simp only [A,H,highR2,mem_union,mem_filter]
    constructor
    · rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h
    · intro h
      have hlo := T.L_lpos_R1 h
      by_cases hh : T.lR1 x=1
      · exact Or.inl ⟨h,hh⟩
      · exact Or.inr ⟨h,by omega⟩
  have hdis : Disjoint A H := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have h1 := (mem_filter.mp hx).2
    have h2 := (mem_filter.mp hy).2
    omega
  have hcards : A.card+H.card=10 := by rw [←card_union_of_disjoint hdis,hpart,F.cards.2]
  have hraw := sum_filter_le_of_zero T.O9s T.lR1 (fun x=>0<T.qR1 x)
    (fun x _ hh=>T.raw_label_zero_of_no_spoke9 (by omega : T.qR1 x=0))
  change (∑ x∈T.O9s,T.lR1 x)=∑ x∈T.L9s,T.lR1 x at hraw
  rw [F.raw_total,←hpart,sum_union hdis] at hraw
  have ha : (∑ x∈A,T.lR1 x)=A.card := by
    have hloc : ∀ x∈A,T.lR1 x=1 := fun x hx=>(mem_filter.mp hx).2
    rw [sum_congr rfl hloc,sum_const,nsmul_eq_mul,mul_one]
    rfl
  have hb : (∑ x∈H,T.lR1 x)=2*H.card := by
    have hloc : ∀ x∈H,T.lR1 x=2 := by
      intro x hx
      have hlo := (mem_filter.mp hx).2
      have hhi := F.raw_cap (T.L_outer_R1 (mem_filter.mp hx).1)
      omega
    rw [sum_congr rfl hloc]
    simp [Nat.mul_comm]
  rw [ha,hb] at hraw
  change A.card=6
  omega

theorem PP3_low_marked (hPP : (∑ z∈T.L9s,T.dL1 z)=6) :
    T.markedR1=T.L9s.filter fun z=>T.lR1 z=1 := by
  have hlo : ∀ z∈T.Z9s,1≤degIn G T.markedR1 z := fun z hz=>F.PP3_blank_marked hPP hz
  have hsum := sum_le_sum hlo
  rw [sum_const,nsmul_eq_mul,mul_one,F.cards.1,degIn_symm G T.Z9s T.markedR1] at hsum
  have hEq : (∑ z∈T.markedR1,T.dZ1 z)=T.markedR1.card := by
    rw [sum_congr rfl (fun z hz=>(mem_filter.mp hz).2.2.2)]
    simp
  change 6≤∑ z∈T.markedR1,T.dZ1 z at hsum
  rw [hEq] at hsum
  have hsub : T.markedR1⊆T.L9s.filter (fun z=>T.lR1 z=1) :=
    fun z hz=>mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.1⟩
  apply eq_of_subset_of_card_le hsub
  rw [F.low_count]
  exact hsum

/-- Three undirected PP edges are impossible at exact loss four:
the cost saturation and blank matching force two marked lows joined
by an edge whose price is four. -/
theorem no_three_PP (hPP : (∑ z∈T.L9s,T.dL1 z)=6) : False := by
  have hex : ∃ x∈T.L9s,0<T.dL1 x := by
    by_contra! hh
    have hz : ∀ x∈T.L9s,T.dL1 x=0 := fun x hx=>by have h:=hh x hx; omega
    rw [sum_congr rfl hz,sum_const_zero] at hPP
    omega
  obtain ⟨u,hu,hup⟩ := hex
  obtain ⟨v,hv⟩ := card_pos.mp hup
  obtain ⟨he0,hvL⟩ := mem_inter.mp hv
  have he := (G.mem_neighborFinset _ _).mp he0
  have huNH : u∉T.highR2 := fun h=>F.PP3_no_high_neighbor hPP h hvL he
  have hvNH : v∉T.highR2 := fun h=>F.PP3_no_high_neighbor hPP h hu he.symm
  have hu1 : T.lR1 u=1 := by
    have hp := T.L_lpos_R1 hu
    by_contra h
    exact huNH (mem_filter.mpr ⟨hu,by omega⟩)
  have hv1 : T.lR1 v=1 := by
    have hp := T.L_lpos_R1 hvL
    by_contra h
    exact hvNH (mem_filter.mpr ⟨hvL,by omega⟩)
  have huM : u∈T.markedR1 := by rw [F.PP3_low_marked hPP]; exact mem_filter.mpr ⟨hu,hu1⟩
  have hvM : v∈T.markedR1 := by rw [F.PP3_low_marked hPP]; exact mem_filter.mpr ⟨hvL,hv1⟩
  have huD : T.dL1 u=1 := (mem_filter.mp huM).2.2.1
  have hvD : T.dL1 v=1 := (mem_filter.mp hvM).2.2.1
  have huQ := T.raw_label_ge_spokes9 u
  have hvQ := T.raw_label_ge_spokes9 v
  have huP := T.L_qpos_R1 hu
  have hvP := T.L_qpos_R1 hvL
  change T.qR1 u≤T.lR1 u at huQ
  change T.qR1 v≤T.lR1 v at hvQ
  have huq : T.qR1 u=1 := by omega
  have hvq : T.qR1 v=1 := by omega
  have huC := F.cost_exact_of_PP3 hPP hu
  have hvC := F.cost_exact_of_PP3 hPP hvL
  rw [huq,one_mul,huD] at huC
  rw [hvq,one_mul,hvD] at hvC
  have hprice := F.price (T.L_outer_R1 hu) (T.L_outer_R1 hvL) he
  rw [hu1,hv1,huC,hvC] at hprice
  omega

/-- Marked low children cannot share an edge: their unique positive
neighbors would then be each other, and the total price would be four. -/
theorem no_marked_edge {u v : V} (hu : u∈T.markedR1) (hv : v∈T.markedR1) : ¬G.Adj u v := by
  intro he
  have huL := T.marked_subset_R1 hu
  have hvL := T.marked_subset_R1 hv
  have hdu := (mem_filter.mp hu).2.2.1
  have hdv := (mem_filter.mp hv).2.2.1
  change (G.neighborFinset u∩T.L9s).card=1 at hdu
  change (G.neighborFinset v∩T.L9s).card=1 at hdv
  obtain ⟨a,ha⟩ := card_eq_one.mp hdu
  obtain ⟨b,hb⟩ := card_eq_one.mp hdv
  have hvm : v∈G.neighborFinset u∩T.L9s := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he,hvL⟩
  have hum : u∈G.neighborFinset v∩T.L9s := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he.symm,huL⟩
  rw [ha,mem_singleton] at hvm
  rw [hb,mem_singleton] at hum
  have hMu : T.massR1 u=1 := by rw [T.massL_R1,ha,←hvm,sum_singleton,(mem_filter.mp hv).2.1]
  have hMv : T.massR1 v=1 := by rw [T.massL_R1,hb,←hum,sum_singleton,(mem_filter.mp hu).2.1]
  have hp := F.price (T.L_outer_R1 huL) (T.L_outer_R1 hvL) he
  rw [hMu,hMv,(mem_filter.mp hu).2.1,(mem_filter.mp hv).2.1] at hp
  omega

/-- A two-incidence induced graph consists of exactly one edge. -/
theorem pair_degree_exact (S : Finset V)
    (ht : (∑ z∈S,degIn G S z)=2) {a b : V} (ha : a∈S) (hb : b∈S)
    (he : G.Adj a b) :
    ∀ z∈S,degIn G S z=(if z∈({a,b}:Finset V) then 1 else 0) := by
  classical
  have hne := he.ne
  have hsub : ({a,b}:Finset V)⊆S := by intro z hz; simp only [mem_insert,mem_singleton] at hz; rcases hz with rfl|rfl <;> assumption
  have hlo : ∀ z∈S,(if z∈({a,b}:Finset V) then 1 else 0)≤degIn G S z := by
    intro z hz
    by_cases hm : z∈({a,b}:Finset V)
    · rw [ite_eq_left hm]
      rcases mem_insert.mp hm with h|h
      · subst z
        exact card_pos.mpr ⟨b,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he,hb⟩⟩
      · have h' : z=b := mem_singleton.mp h
        subst z
        exact card_pos.mpr ⟨a,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he.symm,ha⟩⟩
    · simp [hm]
  have hsum : (∑ z∈S,if z∈({a,b}:Finset V) then (1:ℕ) else 0)=2 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have hset : S.filter (fun z=>z∈({a,b}:Finset V))={a,b} := by
      ext z
      exact ⟨fun h=>(mem_filter.mp h).2,fun h=>mem_filter.mpr ⟨hsub h,h⟩⟩
    rw [hset,card_pair hne]
    rfl
  intro z hz
  by_contra hh
  have hlt : (if z∈({a,b}:Finset V) then 1 else 0)<degIn G S z := by
    have h := hlo z hz
    omega
  have hs := sum_lt_sum hlo ⟨z,hz,hlt⟩
  rw [hsum,ht] at hs
  omega

theorem exists_internal_edge (S : Finset V) (ht : (∑ z∈S,degIn G S z)=2) :
    ∃ a∈S,∃ b∈S,G.Adj a b := by
  have hex : ∃ a∈S,0<degIn G S a := by
    by_contra! hh
    have hz : ∀ z∈S,degIn G S z=0 := fun z hz=>by have h:=hh z hz; omega
    rw [sum_congr rfl hz,sum_const_zero] at ht
    omega
  obtain ⟨a,ha,hd⟩ := hex
  obtain ⟨b,hb⟩ := card_pos.mp hd
  exact ⟨a,ha,b,(mem_inter.mp hb).2,(G.mem_neighborFinset _ _).mp (mem_inter.mp hb).1⟩

theorem pair_degree_le_one (S : Finset V)
    (ht : (∑ z∈S,degIn G S z)=2) {z : V} (hz : z∈S) :
    degIn G S z≤1 := by
  obtain ⟨a,ha,b,hb,he⟩ := F.exists_internal_edge S ht
  rw [F.pair_degree_exact S ht ha hb he z hz]
  split <;> omega

theorem positive_two_adj (hPP : (∑ z∈T.L9s,T.dL1 z)=2)
    {x y : V} (hx : x∈T.L9s) (hy : y∈T.L9s) (hne : x≠y)
    (hxD : 0<T.dL1 x) (hyD : 0<T.dL1 y) : G.Adj x y := by
  obtain ⟨a,ha,b,hb,he⟩ := F.exists_internal_edge T.L9s hPP
  have hxM := F.pair_degree_exact T.L9s hPP ha hb he x hx
  have hyM := F.pair_degree_exact T.L9s hPP ha hb he y hy
  change T.dL1 x=_ at hxM
  change T.dL1 y=_ at hyM
  have hxPair : x∈({a,b}:Finset V) := by
    by_contra h
    rw [ite_eq_right h] at hxM
    omega
  have hyPair : y∈({a,b}:Finset V) := by
    by_contra h
    rw [ite_eq_right h] at hyM
    omega
  simp only [mem_insert,mem_singleton] at hxPair hyPair
  rcases hxPair with rfl|rfl <;> rcases hyPair with rfl|rfl
  · exact False.elim (hne rfl)
  · exact he
  · exact he.symm
  · exact False.elim (hne rfl)

/-- One PP edge implies every blank meets a high child. Otherwise
two marked low neighbors share the unique PP edge, violating its price. -/
theorem PP1_blank_has_high (hPP : (∑ z∈T.L9s,T.dL1 z)=2)
    {z : V} (hz : z∈T.Z9s) :
    0<degIn G T.highR2 z := by
  by_contra! hh
  have hzero : degIn G T.highR2 z=0 := by omega
  have ht : (∑ z∈T.Z9s,degIn G T.Z9s z)=2 := F.positive_blank_internal_eq.trans hPP
  have hZ := F.pair_degree_le_one T.Z9s ht hz
  change T.dZ1 z≤1 at hZ
  have hd := F.qd3 (T.Z_outer_R1 hz)
  rw [T.Z_q0_R1 hz,zero_add] at hd
  have hs := T.degLZ_R1 z
  have hcard : 1<(G.neighborFinset z∩T.L9s).card := by
    change 1<T.dL1 z
    omega
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp hcard
  have hxM := F.noHigh_neighbor_marked hz hzero hx
  have hyM := F.noHigh_neighbor_marked hz hzero hy
  have hxD := (mem_filter.mp hxM).2.2.1
  have hyD := (mem_filter.mp hyM).2.2.1
  have he := F.positive_two_adj hPP (mem_inter.mp hx).2 (mem_inter.mp hy).2 hne (by omega) (by omega)
  exact F.no_marked_edge hxM hyM he

theorem PP1_blank_high_one (hPP : (∑ z∈T.L9s,T.dL1 z)=2)
    {z : V} (hz : z∈T.Z9s) :
    degIn G T.highR2 z=1 := by
  have hlo : ∀ z∈T.Z9s,1≤degIn G T.highR2 z := fun z hz=>F.PP1_blank_has_high hPP hz
  by_contra hh
  have hgt : 1<degIn G T.highR2 z := by have h := hlo z hz; omega
  have hs := sum_lt_sum hlo ⟨z,hz,hgt⟩
  rw [sum_const,nsmul_eq_mul,mul_one,F.cards.1] at hs
  have hcap := F.high_blank_budget
  omega

theorem blank_mass_of_one_high {z : V}
    (hh : degIn G T.highR2 z=1) (hc : T.dL1 z=2) :
    T.massR1 z≤3 := by
  have hloc : ∀ y∈G.neighborFinset z∩T.L9s,T.lR1 y≤1+(if y∈T.highR2 then 1 else 0) := by
    intro y hy
    have hyL := (mem_inter.mp hy).2
    by_cases hh : y∈T.highR2
    · rw [ite_eq_left hh]
      exact F.raw_cap (T.L_outer_R1 hyL)
    · rw [ite_eq_right hh]
      by_contra! h
      exact hh (mem_filter.mpr ⟨hyL,by omega⟩)
  have hsum := sum_le_sum hloc
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,←sum_filter,sum_const,nsmul_eq_mul,mul_one] at hsum
  have hset : (G.neighborFinset z∩T.L9s).filter (fun y=>y∈T.highR2)=G.neighborFinset z∩T.highR2 := by
    ext y
    constructor
    · rintro h
      exact mem_inter.mpr ⟨(mem_inter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
    · rintro h
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp h).1,
        (mem_filter.mp (mem_inter.mp h).2).1⟩,(mem_inter.mp h).2⟩
  rw [hset] at hsum
  change (∑ y∈G.neighborFinset z∩T.L9s,T.lR1 y)≤T.dL1 z+degIn G T.highR2 z at hsum
  rw [←T.massL_R1,hc,hh] at hsum
  exact hsum

/-- A blank endpoint of the unique BB edge has a marked low. -/
theorem PP1_blank_endpoint_marked (hPP : (∑ z∈T.L9s,T.dL1 z)=2)
    {z : V} (hz : z∈T.Z9s) (hZ : T.dZ1 z=1) :
    ∃ x∈T.markedR1,G.Adj z x := by
  have hd := F.qd3 (T.Z_outer_R1 hz)
  rw [T.Z_q0_R1 hz,zero_add] at hd
  have hs := T.degLZ_R1 z
  have hc : T.dL1 z=2 := by omega
  have hH := F.PP1_blank_high_one hPP hz
  obtain ⟨x,hx,hxH⟩ : ∃ x∈G.neighborFinset z∩T.L9s,x∉T.highR2 := by
    by_contra! hh
    have hsub : G.neighborFinset z∩T.L9s⊆G.neighborFinset z∩T.highR2 :=
      fun x hx=>mem_inter.mpr ⟨(mem_inter.mp hx).1,hh x hx⟩
    have hle := card_le_card hsub
    change T.dL1 z≤degIn G T.highR2 z at hle
    omega
  obtain ⟨hxe,hxL⟩ := mem_inter.mp hx
  have he := (G.mem_neighborFinset _ _).mp hxe
  have hx1 : T.lR1 x=1 := by
    have hp := T.L_lpos_R1 hxL
    by_contra hh
    exact hxH (mem_filter.mpr ⟨hxL,by omega⟩)
  have hxqPos := T.L_qpos_R1 hxL
  have hxqLe := T.raw_label_ge_spokes9 x
  change T.qR1 x≤T.lR1 x at hxqLe
  have hxq : T.qR1 x=1 := by omega
  have hxd := F.qd3 (T.L_outer_R1 hxL)
  have hsplit := T.degLZ_R1 x
  have hxDpos : 0<T.dZ1 x := card_pos.mpr ⟨z,mem_inter.mpr
    ⟨(G.mem_neighborFinset _ _).mpr he.symm,hz⟩⟩
  have hprice := F.price (T.Z_outer_R1 hz) (T.L_outer_R1 hxL) he
  rw [T.Z_l0_R1 hz,hx1] at hprice
  have hzM := F.blank_mass_of_one_high hH hc
  have hxM := F.mass_cap x
  exact ⟨x,mem_filter.mpr ⟨hxL,hx1,by omega,by omega⟩,he⟩

/-- One PP edge is impossible: the endpoints of the unique BB edge
must see the two distinct marked PP endpoints, violating their edge price. -/
theorem no_one_PP (hPP : (∑ z∈T.L9s,T.dL1 z)=2) : False := by
  have ht : (∑ z∈T.Z9s,degIn G T.Z9s z)=2 := F.positive_blank_internal_eq.trans hPP
  obtain ⟨z,hz,w,hw,hzw⟩ := F.exists_internal_edge T.Z9s ht
  have hzD := F.pair_degree_exact T.Z9s ht hz hw hzw z hz
  have hwD := F.pair_degree_exact T.Z9s ht hz hw hzw w hw
  change T.dZ1 z=_ at hzD
  change T.dZ1 w=_ at hwD
  simp at hzD hwD
  obtain ⟨x,hx,hzx⟩ := F.PP1_blank_endpoint_marked hPP hz hzD
  obtain ⟨y,hy,hwy⟩ := F.PP1_blank_endpoint_marked hPP hw hwD
  have hxL := (mem_filter.mp hx).1
  have hyL := (mem_filter.mp hy).1
  have hxZ := (mem_filter.mp hx).2.2.2
  have hxne : x≠y := by
    intro heq
    subst y
    have hs : ({z,w}:Finset V)⊆G.neighborFinset x∩T.Z9s := by
      intro u hu
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl
      · exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hzx.symm,hz⟩
      · exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hwy.symm,hw⟩
    have hle := card_le_card hs
    rw [card_pair hzw.ne] at hle
    change 2≤T.dZ1 x at hle
    omega
  have hxy := F.positive_two_adj hPP hxL hyL hxne
    (by have h := (mem_filter.mp hx).2.2.1; omega)
    (by have h := (mem_filter.mp hy).2.2.1; omega)
  exact F.no_marked_edge hx hy hxy

/-- Degree sum of the positive induced graph is twice its edge count,
with actual native vertices (not a numeric external encoding). -/
theorem positive_internal_even :
    ∃ k : ℕ,(∑ z∈T.L9s,T.dL1 z)=2*k := by
  classical
  let S : Set V := (↑T.L9s : Set V)
  let H := G.induce S
  let _ : Fintype S := Subtype.fintype (Membership.mem S)
  have hloc : ∀ v : S,H.degree v=T.dL1 v := by
    intro v
    have hm := congrArg Finset.card (G.map_neighborFinset_induce (s:=S) v)
    rw [card_map,card_neighborFinset_eq_degree] at hm
    change H.degree v=(G.neighborFinset (v:V)∩T.L9s).card
    simp [S,H] at hm ⊢
    convert hm using 1 <;> congr!
  refine ⟨H.edgeFinset.card,?_⟩
  have hsum := H.sum_degrees_eq_twice_card_edges
  rw [sum_congr rfl (fun v _=>hloc v)] at hsum
  have hbridge : (∑ v : S,T.dL1 v)=∑ z∈T.L9s,T.dL1 z := by
    exact (Finset.sum_subtype T.L9s (fun _=>Iff.rfl) T.dL1).symm
  rw [hbridge] at hsum
  exact hsum

/-- The actual loss-four seven-spoke obstruction must have exactly
two induced positive-positive edges and two blank-blank edges. -/
theorem two_PP_BB :
    (∑ z∈T.L9s,T.dL1 z)=4 ∧ (∑ z∈T.Z9s,T.dZ1 z)=4 := by
  obtain ⟨k,hk⟩ := F.positive_internal_even
  have hcap := F.positive_internal_le_six
  have h4 : (∑ z∈T.L9s,T.dL1 z)=4 := by
    by_contra! hh
    have hcases : k=0 ∨ k=1 ∨ k=3 := by omega
    rcases hcases with h|h|h
    · exact F.no_zero_PP (by omega)
    · exact F.no_one_PP (by omega)
    · exact F.no_three_PP (by omega)
  exact ⟨h4,F.positive_blank_internal_eq.trans h4⟩

end R2EdgeContext
#print axioms R2EdgeContext.zero_PP_blank_high_one
#print axioms R2EdgeContext.exists_double_raw_child
#print axioms R2EdgeContext.no_zero_PP
#print axioms R2EdgeContext.no_three_PP
#print axioms R2EdgeContext.pair_degree_exact
#print axioms R2EdgeContext.no_one_PP
#print axioms R2EdgeContext.two_PP_BB
end Cycle9Frame
end Erdos934Subcubic
