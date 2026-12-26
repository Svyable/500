/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CycleNineT1Ledger
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace Cycle9Frame
variable (T : Cycle9Frame G)

/-- Marks are singleton labels which can pay through another outer
label or through the unique direct-spoke endpoint. -/
def t1Marked : Finset V := T.outerSingle9.filter (fun z=>0<degIn G T.L9s z ∨ z∈T.outerSpecial9)
def t1NoHigh : Finset V := T.Z9s.filter (fun z=>degIn G T.outerHigh9 z=0)

variable (K : T.T1Context)
include K

theorem t1_single_price {x : V} (hx : x∈T.outerSingle9) :
    T.vertexPrice9 x=1+degIn G T.L9s x+degIn G T.outerHigh9 x+T.outerP9 x := by
  rw [T.t1_price_formula K,(mem_filter.mp hx).2]

theorem t1_noHigh_price {z : V} (hz : z∈T.t1NoHigh) :
    T.vertexPrice9 z=degIn G T.L9s z := by
  obtain ⟨hZ,hH⟩:=mem_filter.mp hz
  rw [T.t1_price_formula K,T.t1_Z_weight K hZ,T.t1_Z_path K hZ,hH]
  omega

theorem t1_noHigh_neighbor {z x : V} (hz : z∈T.t1NoHigh) (hx : x∈T.L9s)
    (he : G.Adj z x) : x∈T.t1Marked := by
  have hz0 := (mem_filter.mp hz).1
  have hzH := (mem_filter.mp hz).2
  have hnotH : x∉T.outerHigh9 := by
    intro hh
    have hpos : 0<degIn G T.outerHigh9 z := card_pos.mpr ⟨x,mem_inter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr he,hh⟩⟩
    omega
  have hxS : x∈T.outerSingle9 := by
    rw [←T.t1_L_partition K] at hx
    exact (mem_union.mp hx).resolve_right hnotH
  have hb := T.outer9_edge_price K.hf (mem_sdiff.mp hz0).1 (mem_filter.mp hxS).1 he
  rw [T.t1_noHigh_price K hz,T.t1_single_price K hxS] at hb
  have hd := T.t1_outer_degree_Z K hz0
  have hHle : degIn G T.outerHigh9 x≤degIn G T.L9s x := by
    exact card_le_card (fun y hy=>mem_inter.mpr ⟨(mem_inter.mp hy).1,T.t1_H_subset_L K (mem_inter.mp hy).2⟩)
  refine mem_filter.mpr ⟨hxS,?_⟩
  by_contra! hh
  have hP := T.t1_p_cap K (mem_filter.mp hxS).1
  have hzero : T.outerP9 x=0 := by
    by_contra! hp
    exact hh.2 (mem_filter.mpr ⟨(mem_filter.mp hxS).1,by omega⟩)
  omega

/-- All no-high blank demands must be paid by marked singleton
incidences. The bound retains the missing high adjacency exactly. -/
theorem t1_marked_demand :
    (∑ z∈T.t1NoHigh,degIn G T.L9s z)≤
      ∑ x∈T.t1Marked,degIn G T.Z9s x := by
  have he : ∀ z∈T.t1NoHigh, degIn G T.L9s z=degIn G T.t1Marked z := by
    intro z hz
    unfold degIn
    congr 1
    ext x
    constructor
    · intro hx
      exact mem_inter.mpr ⟨(mem_inter.mp hx).1,T.t1_noHigh_neighbor K hz
        (mem_inter.mp hx).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hx).1)⟩
    · intro hx
      exact mem_inter.mpr ⟨(mem_inter.mp hx).1,T.t1_S_subset_L K (mem_filter.mp (mem_inter.mp hx).2).1⟩
  rw [sum_congr rfl he,degIn_symm G T.t1NoHigh T.t1Marked]
  exact sum_le_sum (fun x _=>card_le_card (fun y hy=>mem_inter.mpr ⟨(mem_inter.mp hy).1,(mem_filter.mp (mem_inter.mp hy).2).1⟩))

/-- At least two blanks see no double raw label. Every high
incidence spent inside L increases that number. -/
theorem t1_noHigh_count : 2+T.t1HighInc≤T.t1NoHigh.card := by
  classical
  let A:=T.Z9s.filter (fun z=>0<degIn G T.outerHigh9 z)
  have hp : Disjoint A T.t1NoHigh := by
    rw [Finset.disjoint_left]
    intro z hz hn
    have h1:0<degIn G T.outerHigh9 z := (mem_filter.mp hz).2
    have h0:degIn G T.outerHigh9 z=0 := (mem_filter.mp hn).2
    omega
  have he : A∪T.t1NoHigh=T.Z9s := by
    ext z
    simp only [A,t1NoHigh,mem_union,mem_filter]
    constructor
    · rintro (⟨hz,_⟩|⟨hz,_⟩) <;> exact hz
    · intro hz
      by_cases h:0<degIn G T.outerHigh9 z
      · exact Or.inl ⟨hz,h⟩
      · exact Or.inr ⟨hz,by omega⟩
  have hcard : A.card+T.t1NoHigh.card=6 := by
    rw [←card_union_of_disjoint hp,he,T.t1_Z_card K]
  have hA : A.card≤∑ z∈A,degIn G T.outerHigh9 z := by
    simpa using (sum_le_sum (fun z (hz:z∈A)=>(mem_filter.mp hz).2):
      (∑ z∈A,1)≤∑ z∈A,degIn G T.outerHigh9 z)
  have hB : (∑ z∈A,degIn G T.outerHigh9 z)≤
      ∑ z∈T.Z9s,degIn G T.outerHigh9 z :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>Nat.zero_le _)
  have htot : (∑ x∈T.outerHigh9,(degIn G T.L9s x+degIn G T.Z9s x))=4 := by
    rw [sum_congr rfl (fun x hx=>T.t1_outer_degree_L K (T.t1_H_subset_L K hx))]
    simp [T.t1_high_card K]
  rw [sum_add_distrib,degIn_symm G T.outerHigh9 T.Z9s] at htot
  change T.t1HighInc+_=4 at htot
  omega

theorem t1_marked_total_lower :
    3*(2+T.t1HighInc)≤T.t1ZZ+∑ x∈T.t1Marked,degIn G T.Z9s x := by
  have hD : (∑ z∈T.t1NoHigh,(degIn G T.L9s z+degIn G T.Z9s z))=
      3*T.t1NoHigh.card := by
    have hloc : ∀ z∈T.t1NoHigh,degIn G T.L9s z+degIn G T.Z9s z=3:=fun z hz=>T.t1_outer_degree_Z K (mem_filter.mp hz).1
    rw [sum_congr rfl hloc]
    simp [Nat.mul_comm]
  rw [sum_add_distrib] at hD
  have hZ : (∑ z∈T.t1NoHigh,degIn G T.Z9s z)≤T.t1ZZ :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>Nat.zero_le _)
  have hM := T.t1_marked_demand K
  have hN := T.t1_noHigh_count K
  omega


/-- Price of a mark can never exceed its internal incidence plus twice
the special price. Strict equality forces an isolated singleton or a
special with no internal label incidence. -/
theorem t1_mark_point (x : V) (hx : x∈T.outerSingle9) :
    (if x∈T.t1Marked then degIn G T.Z9s x else 0)≤
      degIn G T.L9s x+2*T.outerP9 x := by
  have hd := T.t1_outer_degree_L K (T.t1_S_subset_L K hx)
  have hp := T.t1_p_cap K (mem_filter.mp hx).1
  split
  · rename_i h
    obtain ⟨_,hmark⟩ := mem_filter.mp h
    rcases hmark with h1|h2
    · omega
    · have h1 := (mem_filter.mp h2).2
      omega
  · omega

theorem t1_single_budget : (∑ x∈T.outerSingle9,degIn G T.L9s x)
    +T.t1HighInc=T.t1LL := by
  have hd : Disjoint T.outerSingle9 T.outerHigh9 := by
    rw [Finset.disjoint_left]
    intro x hx hh
    have h1: T.outerW9 x=1 := (mem_filter.mp hx).2
    have h2: T.outerW9 x=2 := (mem_filter.mp hh).2
    omega
  unfold t1HighInc t1LL
  rw [←T.t1_L_partition K,sum_union hd]

theorem t1_special_budget : (∑ x∈T.outerSingle9,T.outerP9 x)=2 := by
  have he : T.outerSingle9.filter (fun x=>T.outerP9 x=1)=T.outerSpecial9 := by
    ext x
    constructor
    · intro hx
      obtain ⟨hs,hp⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(mem_filter.mp hs).1,hp⟩
    · intro hx
      exact mem_filter.mpr ⟨T.t1_P_subset_S K hx,(mem_filter.mp hx).2⟩
  have hval : ∀ x∈T.outerSingle9,T.outerP9 x=(if T.outerP9 x=1 then 1 else 0) := by
    intro x hx
    have hp := T.t1_p_cap K (mem_filter.mp hx).1
    split <;> omega
  rw [sum_congr rfl hval,←sum_filter,he]
  simp [T.t1_special_card K]

theorem t1_mark_capacity :
    (∑ x∈T.t1Marked,degIn G T.Z9s x)+T.t1HighInc≤T.t1LL+4 := by
  have h:=sum_le_sum (T.t1_mark_point K)
  have he : (∑ x∈T.outerSingle9,(if x∈T.t1Marked then degIn G T.Z9s x else 0))=
      ∑ x∈T.t1Marked,degIn G T.Z9s x := by
    rw [←sum_filter]
    congr 1
    ext x
    simp only [t1Marked,mem_filter]
    tauto
  rw [he,sum_add_distrib,←mul_sum,T.t1_special_budget K] at h
  have hB:=T.t1_single_budget K
  omega

/-- A singleton-singleton edge forbids equality in the weak mark
capacity. Either endpoint spends a genuine excess unit. -/
theorem t1_mark_strict_of_single_edge {u v : V}
    (hu : u∈T.outerSingle9) (hv : v∈T.outerSingle9) (he : G.Adj u v) :
    (∑ x∈T.t1Marked,degIn G T.Z9s x)+T.t1HighInc<T.t1LL+4 := by
  classical
  let a := fun x : V=>if x∈T.t1Marked then degIn G T.Z9s x else 0
  let b := fun x : V=>degIn G T.L9s x+2*T.outerP9 x
  have hle : ∀ x∈T.outerSingle9,a x≤b x := T.t1_mark_point K
  have huL:=T.t1_S_subset_L K hu
  have hvL:=T.t1_S_subset_L K hv
  have hu1:0<degIn G T.L9s u := card_pos.mpr ⟨v,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he,hvL⟩⟩
  have hv1:0<degIn G T.L9s v := card_pos.mpr ⟨u,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he.symm,huL⟩⟩
  have hmu:u∈T.t1Marked:=mem_filter.mpr ⟨hu,Or.inl hu1⟩
  have hmv:v∈T.t1Marked:=mem_filter.mpr ⟨hv,Or.inl hv1⟩
  have hsome : ∃ x∈T.outerSingle9,a x<b x := by
    by_contra! h
    have h1:=h u hu
    have h2:=h v hv
    simp only [a,b,ite_eq_left hmu,ite_eq_left hmv] at h1 h2
    have hdu:=T.t1_outer_degree_L K huL
    have hdv:=T.t1_outer_degree_L K hvL
    have he1 : degIn G T.L9s u=1 ∧ T.outerP9 u=0 := by omega
    have he2 : degIn G T.L9s v=1 ∧ T.outerP9 v=0 := by omega
    have hnu : G.neighborFinset u∩T.L9s={v} := by
      apply (eq_of_subset_of_card_le (singleton_subset_iff.mpr
        (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he,hvL⟩)) ?_).symm
      rw [card_singleton]
      exact he1.1.le
    have hnv : G.neighborFinset v∩T.L9s={u} := by
      apply (eq_of_subset_of_card_le (singleton_subset_iff.mpr
        (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he.symm,huL⟩)) ?_).symm
      rw [card_singleton]
      exact he2.1.le
    have hH0 : ∀ x y : V, y∈T.outerSingle9 →
        G.neighborFinset x∩T.L9s={y} → degIn G T.outerHigh9 x=0 := by
      intro x y hy hxy
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      have hsub : G.neighborFinset x∩T.outerHigh9⊆G.neighborFinset x∩T.L9s:=fun z hz=>mem_inter.mpr ⟨(mem_inter.mp hz).1,T.t1_H_subset_L K (mem_inter.mp hz).2⟩
      have hz' := hsub hz
      rw [hxy,mem_singleton] at hz'
      subst z
      have hW1:T.outerW9 y=1:=(mem_filter.mp hy).2
      have hW2:T.outerW9 y=2:=(mem_filter.mp (mem_inter.mp hz).2).2
      omega
    have hpu:=hH0 u v hv hnu
    have hpv:=hH0 v u hu hnv
    have H:=T.outer9_edge_price K.hf (mem_filter.mp hu).1 (mem_filter.mp hv).1 he
    rw [T.t1_single_price K hu,T.t1_single_price K hv,he1.1,he1.2,he2.1,he2.2,hpu,hpv] at H
    omega
  obtain ⟨x,hx,hxlt⟩:=hsome
  have hlt : (∑ y∈T.outerSingle9,a y)<∑ y∈T.outerSingle9,b y :=
    sum_lt_sum hle ⟨x,hx,hxlt⟩
  have he' : (∑ x∈T.outerSingle9,a x)=∑ x∈T.t1Marked,degIn G T.Z9s x := by
    unfold a
    rw [←sum_filter]
    congr 1
    ext x
    simp only [t1Marked,mem_filter]
    tauto
  have hb : (∑ x∈T.outerSingle9,b x)=(∑ x∈T.outerSingle9,degIn G T.L9s x)+4 := by
    unfold b
    rw [sum_add_distrib,←mul_sum,T.t1_special_budget K]
    omega
  rw [he',hb] at hlt
  have hB:=T.t1_single_budget K
  omega

/-- Every internal label graph in the t1 case has a singleton-singleton
edge: at most one ordered high incidence is affordable. -/
theorem t1_has_single_edge (h4:T.t1LL=4) : ∃ u∈T.outerSingle9,∃ v∈T.outerSingle9,G.Adj u v := by
  by_contra! h
  have hb:=T.t1_LL_bound K
  have hH : ∀ x∈T.outerSingle9,degIn G T.L9s x=degIn G T.outerHigh9 x := by
    intro x hx
    unfold degIn
    congr 1
    ext y
    constructor
    · intro hy
      obtain ⟨he,hyL⟩:=mem_inter.mp hy
      rw [←T.t1_L_partition K] at hyL
      rcases mem_union.mp hyL with hyS|hyH
      · exact False.elim (h x hx y hyS ((G.mem_neighborFinset _ _).mp he))
      · exact mem_inter.mpr ⟨he,hyH⟩
    · intro hy
      exact mem_inter.mpr ⟨(mem_inter.mp hy).1,T.t1_H_subset_L K (mem_inter.mp hy).2⟩
  have hs := T.t1_single_budget K
  rw [sum_congr rfl hH,degIn_symm G T.outerSingle9 T.outerHigh9] at hs
  have hle : (∑ x∈T.outerHigh9,degIn G T.outerSingle9 x)≤T.t1HighInc :=
    sum_le_sum (fun x _=>card_le_card (fun y hy=>mem_inter.mpr ⟨(mem_inter.mp hy).1,T.t1_S_subset_L K (mem_inter.mp hy).2⟩))
  omega

/-- Actual t1 pruning: the label graph has exactly two internal
edges and neither touches a high raw label. -/
theorem t1_internal_shape : T.t1LL=4 ∧ T.t1HighInc=0 := by
  have hM:=T.t1_marked_total_lower K
  have hB:=T.t1_mark_capacity K
  have hC:=T.t1_LL_cases K
  have hZ:=T.t1_LL_ZZ K
  rcases hC with h2|h4
  · have hzero : T.t1HighInc=0 := by omega
    have hpos : 0<(∑ x∈T.outerSingle9,degIn G T.L9s x) := by
      have he:=T.t1_single_budget K
      omega
    obtain ⟨u,hu,hu1⟩ : ∃ u∈T.outerSingle9,0<degIn G T.L9s u := by
      by_contra! hh
      have he : (∑ x∈T.outerSingle9,degIn G T.L9s x)=0 := by
        apply sum_eq_zero
        intro x hx
        have := hh x hx
        omega
      omega
    obtain ⟨v,hv⟩:=card_pos.mp hu1
    have hvL := (mem_inter.mp hv).2
    have he := (G.mem_neighborFinset _ _).mp (mem_inter.mp hv).1
    have hvH : v∉T.outerHigh9 := by
      intro hh
      have hvd:0<degIn G T.L9s v:=card_pos.mpr
        ⟨u,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he.symm,T.t1_S_subset_L K hu⟩⟩
      have hl := single_le_sum (f:=degIn G T.L9s) (fun _ _=>Nat.zero_le _) hh
      change degIn G T.L9s v≤T.t1HighInc at hl
      omega
    have hvS:v∈T.outerSingle9 := by
      rw [←T.t1_L_partition K] at hvL
      exact (mem_union.mp hvL).resolve_right hvH
    have hstrict:=T.t1_mark_strict_of_single_edge K hu hvS he
    omega
  · obtain ⟨u,hu,v,hv,he⟩:=T.t1_has_single_edge K h4
    have hstrict:=T.t1_mark_strict_of_single_edge K hu hv he
    exact ⟨h4,by omega⟩

#print axioms t1_mark_capacity
#print axioms t1_mark_strict_of_single_edge
#print axioms t1_internal_shape
#print axioms t1_noHigh_neighbor
#print axioms t1_marked_demand
#print axioms t1_noHigh_count
#print axioms t1_marked_total_lower
end Cycle9Frame
end Erdos934Subcubic
