/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CycleNineM7Counts
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace Cycle9Frame
variable (T : Cycle9Frame G)

def outerQ9 (z : V) : ℕ := degIn G T.X9s z
def outerW9 (z : V) : ℕ := (T.directLabels9 z).card
def outerP9 (z : V) : ℕ := (T.spokePathLabels9 z).card
def outerSingle9 : Finset V := T.O9s.filter fun z=>T.outerW9 z=1
def outerHigh9 : Finset V := T.O9s.filter fun z=>T.outerW9 z=2
def outerSpecial9 : Finset V := T.O9s.filter fun z=>T.outerP9 z=1

theorem q1_raw_weight9 (hc : CubicOnSupport G) (hg : GirthSix G)
    {z x : V} (h : G.neighborFinset z∩T.X9s={x}) :
    T.outerW9 z=degIn G T.C9s x := by
  unfold outerW9
  rw [T.raw_spoke_label_total9 hc hg,h,sum_singleton]

theorem q1_path_labels9 {z x : V} (h : G.neighborFinset z∩T.X9s={x}) :
    T.spokePathLabels9 z=T.directLabels9 x := by
  ext i
  constructor
  · intro hi
    obtain ⟨r,hr,he⟩ := T.mem_spokePathLabels9.mp hi
    have hxr : T.X r∈G.neighborFinset z∩T.X9s :=
      mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he.symm,T.X9s_mem r⟩
    rw [h,mem_singleton] at hxr
    exact T.mem_directLabels9.mpr (hxr ▸ hr)
  · intro hi
    have hx : x∈G.neighborFinset z∩T.X9s := by rw [h]; simp
    obtain ⟨h1,h2⟩ := mem_inter.mp hx
    obtain ⟨r,_,rfl⟩ := mem_image.mp h2
    exact T.mem_spokePathLabels9.mpr ⟨r,T.mem_directLabels9.mp hi,
      ((G.mem_neighborFinset _ _).mp h1).symm⟩

theorem q1_raw_weight_cases9 (hc : CubicOnSupport G) (hg : GirthSix G)
    {z : V} (hq : T.outerQ9 z=1) : T.outerW9 z=1 ∨ T.outerW9 z=2 := by
  obtain ⟨x,hx⟩ := card_eq_one.mp hq
  have hx0 : x∈G.neighborFinset z∩T.X9s := by rw [hx]; simp
  have hx1 := (mem_inter.mp hx0).2
  have hw := T.q1_raw_weight9 hc hg hx
  have hp := T.spoke_cycle_positive9 hx1
  have hl := T.spoke_cycle_card_le_two9 hc hg hx1
  omega

theorem q0_path_zero9 {z : V} (hq : T.outerQ9 z=0) : T.outerP9 z=0 := by
  by_contra h
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0<T.outerP9 z)
  obtain ⟨r,hr,he⟩ := T.mem_spokePathLabels9.mp hi
  have hp : 0<T.outerQ9 z := card_pos.mpr ⟨T.X r,
    mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he.symm,T.X9s_mem r⟩⟩
  omega

theorem no_direct_path_zero9 (hT : (∑ x∈T.X9s,degIn G T.X9s x)=0) (z : V) :
    T.outerP9 z=0 := by
  by_contra h
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0<T.outerP9 z)
  obtain ⟨r,hr,he⟩ := T.mem_spokePathLabels9.mp hi
  have hp : 0<degIn G T.X9s (T.X i) := card_pos.mpr ⟨T.X r,
    mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hr,T.X9s_mem r⟩⟩
  have hl := single_le_sum (f:=degIn G T.X9s) (fun _ _=>Nat.zero_le _) (T.X9s_mem i)
  omega

/-- If the ordered direct-spoke degree sum is two, there is
exactly one actual spoke edge, and these are its only two
positive-degree endpoints within the spoke graph. -/
theorem one_direct_spoke9
    (hT : (∑ x∈T.X9s,degIn G T.X9s x)=2) :
    ∃ x∈T.X9s,∃ y∈T.X9s,G.Adj x y ∧
      (G.neighborFinset x∩T.X9s={y}) ∧
      (G.neighborFinset y∩T.X9s={x}) ∧
      (∀ r ∈ T.X9s, r ≠ x → r ≠ y → degIn G T.X9s r=0) := by
  classical
  have hex : ∃ x∈T.X9s,0<degIn G T.X9s x := by
    by_contra! hn
    have hz : ∀ x∈T.X9s,degIn G T.X9s x=0 := by intro x hx; have h := hn x hx; omega
    rw [sum_congr rfl hz] at hT
    simp at hT
  obtain ⟨x,hx,hp⟩ := hex
  obtain ⟨y,hy⟩ := card_pos.mp hp
  obtain ⟨he,hy0⟩ := mem_inter.mp hy
  have hxy := (G.mem_neighborFinset _ _).mp he
  have hp' : 0<degIn G T.X9s y := card_pos.mpr ⟨x,mem_inter.mpr
    ⟨(G.mem_neighborFinset _ _).mpr hxy.symm,hx⟩⟩
  have hsub : ({x,y}:Finset V)⊆T.X9s := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact hx
    · exact hy0
  have hle : (∑ z∈({x,y}:Finset V),degIn G T.X9s z)≤∑ z∈T.X9s,degIn G T.X9s z :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>Nat.zero_le _)
  rw [sum_pair hxy.ne,hT] at hle
  have h1 : degIn G T.X9s x=1 := by omega
  have h2 : degIn G T.X9s y=1 := by omega
  have hNx : G.neighborFinset x∩T.X9s={y} := by
    apply (eq_of_subset_of_card_le (singleton_subset_iff.mpr hy) ?_).symm
    change degIn G T.X9s x≤1
    omega
  have hNy : G.neighborFinset y∩T.X9s={x} := by
    apply (eq_of_subset_of_card_le (singleton_subset_iff.mpr
      (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hxy.symm,hx⟩)) ?_).symm
    change degIn G T.X9s y≤1
    omega
  refine ⟨x,hx,y,hy0,hxy,hNx,hNy,?_⟩
  intro r hr hrx hry
  have hsub' : ({r,x,y}:Finset V)⊆T.X9s := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact hr
    · exact hx
    · exact hy0
  have hl : (∑ z∈({r,x,y}:Finset V),degIn G T.X9s z)≤∑ z∈T.X9s,degIn G T.X9s z :=
    sum_le_sum_of_subset_of_nonneg hsub' (fun _ _ _=>Nat.zero_le _)
  rw [sum_insert (by simp [hrx,hry]),sum_pair hxy.ne,h1,h2,hT] at hl
  omega

/-- On t=1, the two direct spoke endpoints have exactly one
outside neighbor each. The special path price at any outside
vertex is Boolean and occurs only on raw singleton children. -/
theorem one_direct_outer_prices9 (hc : CubicOnSupport G) (hg : GirthSix G)
    (hT : (∑ x∈T.X9s,degIn G T.X9s x)=2)
    (hq : ∀ z∈T.O9s,T.outerQ9 z≤1) :
    ∃ u∈T.O9s,∃ v∈T.O9s,u≠v ∧
      (∀ z∈T.O9s,T.outerP9 z=if z=u ∨ z=v then 1 else 0) ∧
      T.outerW9 u=1 ∧ T.outerW9 v=1 := by
  classical
  obtain ⟨x,hx,y,hy,hxy,hNx,hNy,hr0⟩ := T.one_direct_spoke9 hT
  have hx1 := T.direct_spoke_single9 hc hg hx hy hxy
  have hy1 := T.direct_spoke_single9 hc hg hy hx hxy.symm
  have hxd := T.spoke_degree_partition9 hc hg hx
  have hyd := T.spoke_degree_partition9 hc hg hy
  have hx2 : degIn G T.X9s x=1 := by unfold degIn; rw [hNx,card_singleton]
  have hy2 : degIn G T.X9s y=1 := by unfold degIn; rw [hNy,card_singleton]
  have hxo : degIn G T.O9s x=1 := by omega
  have hyo : degIn G T.O9s y=1 := by omega
  obtain ⟨u,hu⟩ := card_eq_one.mp hxo
  obtain ⟨v,hv⟩ := card_eq_one.mp hyo
  have hu0 : u∈G.neighborFinset x∩T.O9s := by rw [hu]; simp
  have hv0 : v∈G.neighborFinset y∩T.O9s := by rw [hv]; simp
  obtain ⟨hxu,hu1⟩ := mem_inter.mp hu0
  obtain ⟨hyv,hv1⟩ := mem_inter.mp hv0
  have huX : G.neighborFinset u∩T.X9s={x} := by
    have hsub : ({x}:Finset V)⊆G.neighborFinset u∩T.X9s :=
      singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
        ((G.mem_neighborFinset _ _).mp hxu).symm,hx⟩)
    apply (eq_of_subset_of_card_le hsub ?_).symm
    rw [card_singleton]
    exact hq u hu1
  have hvX : G.neighborFinset v∩T.X9s={y} := by
    have hsub : ({y}:Finset V)⊆G.neighborFinset v∩T.X9s :=
      singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
        ((G.mem_neighborFinset _ _).mp hyv).symm,hy⟩)
    apply (eq_of_subset_of_card_le hsub ?_).symm
    rw [card_singleton]
    exact hq v hv1
  have huv : u≠v := by
    intro he
    rw [he,hvX] at huX
    exact hxy.ne (singleton_inj.mp huX.symm)
  have hWu := T.q1_raw_weight9 hc hg huX
  have hWv := T.q1_raw_weight9 hc hg hvX
  rw [hx1] at hWu
  rw [hy1] at hWv
  have hPu : T.outerP9 u=1 := by
    unfold outerP9
    rw [T.q1_path_labels9 huX,T.raw_spoke_label_total9 hc hg,hNx,sum_singleton,hy1]
  have hPv : T.outerP9 v=1 := by
    unfold outerP9
    rw [T.q1_path_labels9 hvX,T.raw_spoke_label_total9 hc hg,hNy,sum_singleton,hx1]
  refine ⟨u,hu1,v,hv1,huv,?_,hWu,hWv⟩
  intro z hz
  by_cases h : z=u ∨ z=v
  · rw [ite_eq_left h]
    rcases h with rfl|rfl
    · exact hPu
    · exact hPv
  · rw [ite_eq_right h]
    by_contra! hp
    obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0<T.outerP9 z)
    obtain ⟨r,hr,he⟩ := T.mem_spokePathLabels9.mp hi
    have hrX := T.X9s_mem r
    have hrD : 0<degIn G T.X9s (T.X r) := card_pos.mpr ⟨T.X i,
      mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hr.symm,T.X9s_mem i⟩⟩
    have hrxy : T.X r=x ∨ T.X r=y := by
      by_contra! hh
      have hzero := hr0 _ hrX hh.1 hh.2
      omega
    rcases hrxy with hrx|hry
    · have hz0 : z∈G.neighborFinset x∩T.O9s := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hrx ▸ he),hz⟩
      rw [hu,mem_singleton] at hz0
      exact h (Or.inl hz0)
    · have hz0 : z∈G.neighborFinset y∩T.O9s := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hry ▸ he),hz⟩
      rw [hv,mem_singleton] at hz0
      exact h (Or.inr hz0)


/-- Exact actual t=1 seven-spoke census used by the local
marked-incidence contradiction. All ten nonblank children
have one parent, two carry double raw labels, and exactly two
raw singleton children have the special direct-spoke price. -/
theorem m7_t1_census (hc : CubicOnSupport G) (hg : GirthSix G)
    (hm : G.edgeFinset.card=48) (hf : ¬HasFarEdges G 4) (hs : T.X9s.card=7)
    (hT : (∑ x∈T.X9s,degIn G T.X9s x)=2) :
    T.Z9s.card=6 ∧ T.L9s.card=10 ∧
    T.outerSingle9.card=8 ∧ T.outerHigh9.card=2 ∧ T.outerSpecial9.card=2 ∧
    (∀ z∈T.O9s,T.outerQ9 z≤1) ∧
    (∀ z∈T.outerSpecial9,T.outerW9 z=1) := by
  classical
  have H := T.seven_spoke_multiplicity9 hc hg hm hf hs
  have hC := T.seven_spoke_counts9 hc hg hm hf hs
  have hslack := H.2.2
  rw [hT] at hslack
  have hnone : (T.O9s.filter fun z=>degIn G T.X9s z=2).card=0 := by omega
  have hq : ∀ z∈T.O9s,T.outerQ9 z≤1 := by
    intro z hz
    have h2 := H.2.1 z hz
    by_contra! h
    have he : degIn G T.X9s z=2 := by change 1<degIn G T.X9s z at h; omega
    have hmem : z∈T.O9s.filter (fun z=>degIn G T.X9s z=2) := mem_filter.mpr ⟨hz,he⟩
    have hp := card_pos.mpr ⟨z,hmem⟩
    omega
  have hZ : T.Z9s.card=6 := by
    have h := hC.2.2
    rw [hT,hnone] at h
    omega
  have hL : T.L9s.card=10 := by
    have h := T.Z9L9_card
    have ho := hC.1
    omega
  have hS : T.outerSingle9∪T.outerHigh9=T.L9s := by
    ext z
    simp only [outerSingle9,outerHigh9,L9s,mem_union,mem_filter]
    constructor
    · rintro (⟨ho,hw⟩|⟨ho,hw⟩)
      all_goals
        refine ⟨ho,?_⟩
        by_contra! h
        have hz : degIn G T.X9s z=0 := by omega
        have hzero := T.raw_label_zero_of_no_spoke9 hz
        change T.outerW9 z=0 at hzero
        omega
    · rintro ⟨ho,hpos⟩
      have hq1 : T.outerQ9 z=1 := by
        have hle := hq z ho
        change degIn G T.X9s z≤1 at hle
        change degIn G T.X9s z=1
        omega
      rcases T.q1_raw_weight_cases9 hc hg hq1 with h|h
      · exact Or.inl ⟨ho,h⟩
      · exact Or.inr ⟨ho,h⟩
  have hd : Disjoint T.outerSingle9 T.outerHigh9 := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    have h1 := (mem_filter.mp hz).2
    have h2 := (mem_filter.mp hz').2
    omega
  have hsumcard : T.outerSingle9.card+T.outerHigh9.card=10 := by
    rw [←card_union_of_disjoint hd,hS,hL]
  have hRaw := T.raw_budget_exact9 hc hg
  rw [hs,hT] at hRaw
  change (∑ z∈T.O9s,T.outerW9 z)+2=2*7 at hRaw
  have hsum := sum_filter_le_of_zero T.O9s T.outerW9 (fun z=>0<degIn G T.X9s z)
    (fun z hz h=>T.raw_label_zero_of_no_spoke9 (by omega))
  change (∑ z∈T.O9s,T.outerW9 z)=∑ z∈T.L9s,T.outerW9 z at hsum
  rw [←hS,sum_union hd] at hsum
  have hS' : (∑ z∈T.outerSingle9,T.outerW9 z)=T.outerSingle9.card := by
    have h1 : ∀ z∈T.outerSingle9,T.outerW9 z=1 := fun z hz=>(mem_filter.mp hz).2
    rw [sum_congr rfl h1]
    simp
  have hH' : (∑ z∈T.outerHigh9,T.outerW9 z)=2*T.outerHigh9.card := by
    have h2 : ∀ z∈T.outerHigh9,T.outerW9 z=2 := fun z hz=>(mem_filter.mp hz).2
    rw [sum_congr rfl h2]
    simp [Nat.mul_comm]
  rw [hS',hH'] at hsum
  obtain ⟨u,hu,v,hv,huv,hp,hWu,hWv⟩ := T.one_direct_outer_prices9 hc hg hT hq
  have he : T.outerSpecial9={u,v} := by
    ext z
    constructor
    · intro hz
      obtain ⟨ho,h1⟩ := mem_filter.mp hz
      rw [hp z ho] at h1
      by_cases h : z=u ∨ z=v
      · simpa using h
      · rw [ite_eq_right h] at h1; omega
    · intro hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact mem_filter.mpr ⟨hu,by rw [hp _ hu]; simp⟩
      · exact mem_filter.mpr ⟨hv,by rw [hp _ hv]; simp⟩
  have hP : T.outerSpecial9.card=2 := by rw [he,card_pair huv]
  have hPW : ∀ z∈T.outerSpecial9,T.outerW9 z=1 := by
    intro z hz
    rw [he] at hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact hWu
    · exact hWv
  refine ⟨hZ,hL,by omega,by omega,hP,hq,hPW⟩

#print axioms q1_raw_weight9
#print axioms q1_path_labels9
#print axioms q1_raw_weight_cases9
#print axioms q0_path_zero9
#print axioms no_direct_path_zero9
#print axioms one_direct_spoke9
#print axioms one_direct_outer_prices9
#print axioms m7_t1_census
end Cycle9Frame
end Erdos934Subcubic
