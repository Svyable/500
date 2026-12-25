/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TubeCoverage

namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

namespace TubeFrame
variable (T : TubeFrame G)

def Cs : Finset V := univ.image T.C.emb
def Xs : Finset V := univ.image T.X
def Ys : Finset V := univ.image (fun p : Fin 6×Fin 2=>T.Y p.1 p.2)
def Zs : Finset V := active G \ (T.Cs∪T.Xs∪T.Ys)
def Ms : Finset V := T.Ys.filter fun y=>0<degIn G T.Ys y

theorem mem_Cs {x : V} : x∈T.Cs ↔ ∃ i,x=T.C.emb i := by
  simp [Cs,eq_comm]
theorem mem_Xs {x : V} : x∈T.Xs ↔ ∃ i,x=T.X i := by
  simp [Xs,eq_comm]
theorem mem_Ys {x : V} : x∈T.Ys ↔ T.child x := by
  simp [Ys,child,eq_comm]
theorem mem_Zs {x : V} : x∈T.Zs ↔ T.outside x := by
  simp only [Zs,mem_sdiff,mem_union,mem_Cs,mem_Xs,mem_Ys,outside,core]
  tauto

theorem Cs_active : T.Cs⊆active G := by
  intro x hx
  obtain ⟨i,rfl⟩ := T.mem_Cs.mp hx
  exact adj_active G (T.CX i).symm
theorem Xs_active : T.Xs⊆active G := by
  intro x hx
  obtain ⟨i,rfl⟩ := T.mem_Xs.mp hx
  exact adj_active G (T.CX i)
theorem Ys_active : T.Ys⊆active G := by
  intro x hx
  obtain ⟨i,a,rfl⟩ := T.mem_Ys.mp hx
  exact adj_active G (T.XY i a)

theorem CX_disjoint : Disjoint T.Cs T.Xs := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  obtain ⟨i,rfl⟩ := T.mem_Cs.mp hz
  obtain ⟨j,h⟩ := T.mem_Xs.mp hz'
  exact T.XCne j i h.symm

theorem CXY_disjoint : Disjoint (T.Cs∪T.Xs) T.Ys := by
  rw [Finset.disjoint_left]
  intro z hz hy
  obtain ⟨i,a,rfl⟩ := T.mem_Ys.mp hy
  rcases mem_union.mp hz with h|h
  · obtain ⟨j,he⟩ := T.mem_Cs.mp h
    exact T.YCne i a j he
  · obtain ⟨j,he⟩ := T.mem_Xs.mp h
    exact T.YXne i a j he

theorem card_Zs (hc : CubicOnSupport G) (hm : G.edgeFinset.card=51) : T.Zs.card=10 := by
  have hC : T.Cs.card=6 := by
    rw [Cs,card_image_of_injective _ T.C.emb.injective]
    decide
  have hX : T.Xs.card=6 := by
    rw [Xs,card_image_of_injective _ T.Xinj]
    decide
  have hY : T.Ys.card=12 := by
    rw [Ys,card_image_of_injective _ T.Yinj]
    decide
  have hsum := active_degree_sum G hc
  have hactive : (active G).card=34 := by omega
  have hsub : T.Cs∪T.Xs∪T.Ys⊆active G := union_subset (union_subset T.Cs_active T.Xs_active) T.Ys_active
  rw [Zs,card_sdiff_of_subset hsub,card_union_of_disjoint T.CXY_disjoint,
    card_union_of_disjoint T.CX_disjoint,hactive,hC,hX,hY]

theorem outside_no_core {z x : V} (hz : z∈T.Zs) (hx : T.core x) : ¬G.Adj z x := by
  intro h
  have hz' := T.mem_Zs.mp hz
  rcases hx with ⟨i,rfl⟩|⟨i,rfl⟩
  · rcases T.C_next h.symm with h|h|h
    · exact hz'.2.1 (Or.inl ⟨_,h⟩)
    · exact hz'.2.1 (Or.inl ⟨_,h⟩)
    · exact hz'.2.1 (Or.inr ⟨_,h⟩)
  · rcases T.X_next h.symm with h|h|h
    · exact hz'.2.1 (Or.inl ⟨_,h⟩)
    · exact hz'.2.2 ⟨i,0,h⟩
    · exact hz'.2.2 ⟨i,1,h⟩

theorem child_core_only_parent {i : Fin 6} {a : Fin 2} {x : V}
    (hx : T.core x) (h : G.Adj (T.Y i a) x) : x=T.X i := by
  rcases hx with ⟨j,rfl⟩|⟨j,rfl⟩
  · rcases T.C_next h.symm with h|h|h
    · exact (T.YCne i a _ h).elim
    · exact (T.YCne i a _ h).elim
    · exact (T.YXne i a _ h).elim
  · rcases T.X_next h.symm with h|h|h
    · exact (T.YCne i a _ h).elim
    · have hh : (i,a)=(j,0) := T.Yinj h
      have he : i=j := congrArg Prod.fst hh
      exact congrArg T.X he.symm
    · have hh : (i,a)=(j,1) := T.Yinj h
      have he : i=j := congrArg Prod.fst hh
      exact congrArg T.X he.symm

theorem YZ_disjoint : Disjoint T.Ys T.Zs := by
  rw [Finset.disjoint_left]
  intro z h1 h2
  exact (T.mem_Zs.mp h2).2.2 (T.mem_Ys.mp h1)

theorem child_neighbor_partition {i : Fin 6} {a : Fin 2} :
    G.neighborFinset (T.Y i a)={T.X i}∪(G.neighborFinset (T.Y i a)∩T.Ys)∪
      (G.neighborFinset (T.Y i a)∩T.Zs) := by
  ext x
  simp only [mem_union,mem_singleton,mem_inter,G.mem_neighborFinset]
  constructor
  · intro h
    by_cases hcore : T.core x
    · exact Or.inl (Or.inl (T.child_core_only_parent hcore h))
    · by_cases hy : T.child x
      · exact Or.inl (Or.inr ⟨h,T.mem_Ys.mpr hy⟩)
      · exact Or.inr ⟨h,T.mem_Zs.mpr ⟨adj_active G h,hcore,hy⟩⟩
  · rintro ((rfl|⟨h,_⟩)|⟨h,_⟩)
    · exact (T.XY i a).symm
    · exact h
    · exact h

theorem child_degree_budget (hc : CubicOnSupport G) {i : Fin 6} {a : Fin 2} :
    degIn G T.Ys (T.Y i a)+degIn G T.Zs (T.Y i a)=2 := by
  have hd := hc _ _ (T.XY i a)
  rw [T.child_neighbor_partition] at hd
  have hdis1 : Disjoint ({T.X i}:Finset V) (G.neighborFinset (T.Y i a)∩T.Ys) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rw [mem_singleton] at hx
    subst x
    obtain ⟨j,b,hj⟩ := T.mem_Ys.mp (mem_inter.mp hy).2
    exact T.YXne j b i hj.symm
  have hdis2 : Disjoint (({T.X i}:Finset V)∪(G.neighborFinset (T.Y i a)∩T.Ys))
      (G.neighborFinset (T.Y i a)∩T.Zs) := by
    rw [Finset.disjoint_left]
    intro x hx hz
    rcases mem_union.mp hx with hx|hy
    · rw [mem_singleton] at hx
      subst x
      exact (T.mem_Zs.mp (mem_inter.mp hz).2).2.1 (Or.inr ⟨i,rfl⟩)
    · exact (Finset.disjoint_left.mp T.YZ_disjoint) (mem_inter.mp hy).2 (mem_inter.mp hz).2
  rw [card_union_of_disjoint hdis2,card_union_of_disjoint hdis1,card_singleton] at hd
  change 1+degIn G T.Ys (T.Y i a)+degIn G T.Zs (T.Y i a)=3 at hd
  omega

theorem children_two_distinct (i : Fin 6) : T.Y i 0≠T.Y i 1 := by
  intro h
  have he : (i,(0:Fin 2))=(i,1) := T.Yinj h
  exact (by decide : (0:Fin 2)≠1) (congrArg Prod.snd he)

theorem child_degree_le_one (hg : GirthSix G) {i : Fin 6} {a : Fin 2} :
    degIn G T.Ys (T.Y i a)≤1 := by
  unfold degIn
  rw [card_le_one]
  intro x hx y hy
  obtain ⟨j,b,rfl⟩ := T.mem_Ys.mp (mem_inter.mp hx).2
  obtain ⟨k,c,rfl⟩ := T.mem_Ys.mp (mem_inter.mp hy).2
  have h1 := (G.mem_neighborFinset _ _).mp (mem_inter.mp hx).1
  have h2 := (G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1
  obtain ⟨he,hb⟩ := Cycle6.children_matching (G:=G) hg T.X T.Y T.XY T.YXne T.children_two_distinct T.Opp h1 h2
  rw [he,hb]

theorem outside_neighbor_partition {z : V} (hz : z∈T.Zs) :
    G.neighborFinset z=(G.neighborFinset z∩T.Ys)∪(G.neighborFinset z∩T.Zs) := by
  ext x
  simp only [mem_union,mem_inter,G.mem_neighborFinset]
  constructor
  · intro h
    by_cases hy : T.child x
    · exact Or.inl ⟨h,T.mem_Ys.mpr hy⟩
    · have hcore : ¬T.core x := fun hh=>T.outside_no_core hz hh h
      exact Or.inr ⟨h,T.mem_Zs.mpr ⟨adj_active G h,hcore,hy⟩⟩
  · rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h

theorem outside_degree_budget (hc : CubicOnSupport G) {z : V} (hz : z∈T.Zs) :
    degIn G T.Ys z+degIn G T.Zs z=3 := by
  have hd := active_degree G hc (T.mem_Zs.mp hz).1
  rw [T.outside_neighbor_partition hz] at hd
  have hdis : Disjoint (G.neighborFinset z∩T.Ys) (G.neighborFinset z∩T.Zs) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact (Finset.disjoint_left.mp T.YZ_disjoint) (mem_inter.mp hx).2 (mem_inter.mp hx').2
  rw [card_union_of_disjoint hdis] at hd
  exact hd

/-- One branch label corresponds to exactly one actual Y-neighbor. -/
theorem label_card_eq (hg : GirthSix G) {z : V} (hz : z∈T.Zs) :
    (T.labels z).card=degIn G T.Ys z := by
  classical
  let P := (univ : Finset (Fin 6×Fin 2)).filter fun p=>G.Adj (T.Y p.1 p.2) z
  have hP : P.image Prod.fst=T.labels z := by
    ext i
    rw [T.mem_labels,mem_image]
    constructor
    · rintro ⟨⟨j,a⟩,hj,hji⟩
      have hh := (mem_filter.mp hj).2
      change j=i at hji
      subst j
      exact ⟨a,hh⟩
    · rintro ⟨a,ha⟩
      exact ⟨(i,a),mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩
  have hi : Set.InjOn (Prod.fst : Fin 6×Fin 2→Fin 6) (P:Set (Fin 6×Fin 2)) := by
    intro p hp q hq he
    rcases p with ⟨i,a⟩
    rcases q with ⟨j,b⟩
    change i=j at he
    subst j
    have hzX : ∀ i,z≠T.X i := fun _ h=>(T.mem_Zs.mp hz).2.1 (Or.inr ⟨_,h⟩)
    have hh := Cycle6.outside_single_child (G:=G) hg T.X T.Y T.XY T.YXne T.children_two_distinct hzX
      (mem_filter.mp hp).2.symm (mem_filter.mp hq).2.symm
    exact Prod.ext rfl hh
  have hQ : P.image (fun p : Fin 6×Fin 2=>T.Y p.1 p.2)=G.neighborFinset z∩T.Ys := by
    ext x
    simp only [mem_image,mem_inter,G.mem_neighborFinset,T.mem_Ys,child]
    constructor
    · rintro ⟨⟨i,a⟩,hp,rfl⟩
      exact ⟨(mem_filter.mp hp).2.symm,i,a,rfl⟩
    · rintro ⟨h,i,a,rfl⟩
      exact ⟨(i,a),mem_filter.mpr ⟨mem_univ _,h.symm⟩,rfl⟩
  rw [←hP,card_image_iff.mpr hi]
  change P.card=(G.neighborFinset z∩T.Ys).card
  rw [←hQ,card_image_of_injective _ T.Yinj]

/-- Pure six-coordinate facts, kernel-decided on the 64 label sets. -/
abbrev SameParity (s : Finset (Fin 6)) : Prop :=
  ∃ p : Fin 2,∀ i∈s,branchParity i=p

abbrev IndependentLabels (s : Finset (Fin 6)) : Prop :=
  ∀ i∈s,∀ j∈s,i≠j → 2≤Cycle6.cyclicDist i j
abbrev CoversCycle (s : Finset (Fin 6)) : Prop :=
  ∀ i : Fin 6,i∈s ∨ i+1∈s

theorem independent_card : ∀ s : Finset (Fin 6),IndependentLabels s → s.card≤3 := by
  decide +kernel
theorem cover_card : ∀ s : Finset (Fin 6),CoversCycle s → 3≤s.card := by
  decide +kernel
theorem cover_three_parity : ∀ s : Finset (Fin 6), CoversCycle s → s.card=3 → SameParity s := by
  decide +kernel
theorem small_parity_no_demand : ∀ s : Finset (Fin 6),∀ i∈s,
    (s.card=1 ∨ s.card=2 ∧ SameParity s) →
    ¬(i+3∈s ∨ (i+2∈s ∧ i+4∈s)) := by decide +kernel

theorem outside_labels_independent (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hg : GirthSix G) (hm : G.edgeFinset.card=51) {z : V} (hz : z∈T.Zs) :
    IndependentLabels (T.labels z) := by
  intro i hi j hj hij
  obtain ⟨a,ha⟩ := T.mem_labels.mp hi
  obtain ⟨b,hb⟩ := T.mem_labels.mp hj
  have hz' := T.mem_Zs.mp hz
  exact T.C.outside_nonadjacent_labels hc hfar hg hm T.X T.CX T.XCne T.Y T.XY T.YCne T.YXne T.Yinj
    (fun k h=>hz'.2.1 (Or.inl ⟨k,h⟩)) (fun k h=>hz'.2.1 (Or.inr ⟨k,h⟩))
    (fun k a h=>hz'.2.2 ⟨k,a,h⟩) hij ha.symm hb.symm

theorem outside_labels_nonempty (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hg : GirthSix G) {z : V} (hz : z∈T.Zs) :
    0<(T.labels z).card := by
  by_contra! h
  have hdeg := T.outside_degree_budget hc hz
  rw [←T.label_card_eq hg hz] at hdeg
  have hpos : 0<degIn G T.Zs z := by omega
  obtain ⟨z',hz'⟩ := card_pos.mp hpos
  obtain ⟨hzz',hz'⟩ := mem_inter.mp hz'
  have he := (G.mem_neighborFinset _ _).mp hzz'
  have hdeg' := T.outside_degree_budget hc hz'
  rw [←T.label_card_eq hg hz'] at hdeg'
  have hpos' : 0<degIn G T.Zs z' := card_pos.mpr ⟨z,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he.symm,hz⟩⟩
  have hcover := cover_card (T.labels z∪T.labels z')
    (T.outside_edge_cover hfar (T.mem_Zs.mp hz) (T.mem_Zs.mp hz') he)
  have hcu := card_union_le (T.labels z) (T.labels z')
  omega

def Ones : Finset V := T.Zs.filter fun z=>(T.labels z).card=1
def Twos : Finset V := T.Zs.filter fun z=>(T.labels z).card=2
def Threes : Finset V := T.Zs.filter fun z=>(T.labels z).card=3
noncomputable def SameTwos : Finset V := by
  classical
  exact T.Twos.filter fun z=>SameParity (T.labels z)

theorem outside_label_count_total (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hg : GirthSix G) (hm : G.edgeFinset.card=51) :
    T.Ones.card+T.Twos.card+T.Threes.card=10 ∧
      (∑ z∈T.Zs,(T.labels z).card)=T.Ones.card+2*T.Twos.card+3*T.Threes.card := by
  classical
  have hval : ∀ z∈T.Zs,1≤(T.labels z).card ∧ (T.labels z).card≤3 := fun z hz=>
    ⟨T.outside_labels_nonempty hc hfar hg hz,
      independent_card _ (T.outside_labels_independent hc hfar hg hm hz)⟩
  have hu : T.Ones∪T.Twos∪T.Threes=T.Zs := by
    ext z
    simp only [Ones,Twos,Threes,mem_union,mem_filter]
    constructor
    · tauto
    · intro hz
      have hh := hval z hz
      have he : (T.labels z).card=1 ∨ (T.labels z).card=2 ∨ (T.labels z).card=3 := by omega
      tauto
  have hdis1 : Disjoint T.Ones T.Twos := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    have h1 := (mem_filter.mp hz).2
    have h2 := (mem_filter.mp hz').2
    omega
  have hdis2 : Disjoint (T.Ones∪T.Twos) T.Threes := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    have h3 := (mem_filter.mp hz').2
    rcases mem_union.mp hz with h|h
    · have h1 := (mem_filter.mp h).2; omega
    · have h2 := (mem_filter.mp h).2; omega
  have hh := congrArg Finset.card hu
  rw [card_union_of_disjoint hdis2,card_union_of_disjoint hdis1,T.card_Zs hc hm] at hh
  refine ⟨hh,?_⟩
  rw [←hu,sum_union hdis2,sum_union hdis1]
  have h1 : ∀ z∈T.Ones,(T.labels z).card=1 := fun z hz=>(mem_filter.mp hz).2
  have h2 : ∀ z∈T.Twos,(T.labels z).card=2 := fun z hz=>(mem_filter.mp hz).2
  have h3 : ∀ z∈T.Threes,(T.labels z).card=3 := fun z hz=>(mem_filter.mp hz).2
  rw [sum_congr rfl h1,sum_congr rfl h2,sum_congr rfl h3,sum_const,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul,mul_one]
  change T.Ones.card+T.Twos.card*2+T.Threes.card*3=_
  omega

theorem total_child_slots (hc : CubicOnSupport G) (hg : GirthSix G) :
    (∑ z∈T.Zs,(T.labels z).card)+T.Ms.card=24 := by
  have hY : T.Ys.card=12 := by
    rw [Ys,card_image_of_injective _ T.Yinj]
    decide
  have h0 : ∀ y∈T.Ys,degIn G T.Ys y≤1 := by
    intro y hy
    obtain ⟨i,a,rfl⟩ := T.mem_Ys.mp hy
    exact T.child_degree_le_one hg
  have hd : ∀ y∈T.Ys,degIn G T.Ys y+degIn G T.Zs y=2 := by
    intro y hy
    obtain ⟨i,a,rfl⟩ := T.mem_Ys.mp hy
    exact T.child_degree_budget hc
  have hs := sum_congr rfl hd
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,hY,degIn_symm G T.Ys T.Zs] at hs
  have hlabel : ∀ z∈T.Zs,degIn G T.Ys z=(T.labels z).card :=
    fun z hz=>(T.label_card_eq hg hz).symm
  rw [sum_congr rfl hlabel] at hs
  have hm : ∑ y∈T.Ys,degIn G T.Ys y=T.Ms.card := by
    have he : ∀ y∈T.Ys,degIn G T.Ys y=(if 0<degIn G T.Ys y then 1 else 0) := by
      intro y hy
      have hh := h0 y hy
      split <;> omega
    rw [sum_congr rfl he,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  rw [hm] at hs
  omega

/-- Every neighbor of a one-label outside vertex is a same-parity
two-label outside vertex. -/
theorem one_neighbor_same_two (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hg : GirthSix G) {z z' : V} (hz : z∈T.Ones) (hz' : z'∈T.Zs)
    (hzz' : G.Adj z z') : z'∈T.SameTwos := by
  classical
  obtain ⟨hz0,hz1⟩ := mem_filter.mp hz
  have hd := T.outside_degree_budget hc hz'
  rw [←T.label_card_eq hg hz'] at hd
  have hpos : 0<degIn G T.Zs z' := card_pos.mpr ⟨z,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hzz'.symm,hz0⟩⟩
  have hcover : CoversCycle (T.labels z∪T.labels z') :=
    T.outside_edge_cover hfar (T.mem_Zs.mp hz0) (T.mem_Zs.mp hz') hzz'
  have hmin := cover_card _ hcover
  have hmax := card_union_le (T.labels z) (T.labels z')
  have h2 : (T.labels z').card=2 := by omega
  have h3 : (T.labels z∪T.labels z').card=3 := by omega
  obtain ⟨p,hp⟩ := cover_three_parity _ hcover h3
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hz',h2⟩,⟨p,fun i hi=>hp i (mem_union.mpr (Or.inr hi))⟩⟩

theorem one_center_charge (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hg : GirthSix G) : 2*T.Ones.card≤T.SameTwos.card := by
  classical
  have h1 : ∀ z∈T.Ones,degIn G T.SameTwos z=2 := by
    intro z hz
    obtain ⟨hz0,hz1⟩ := mem_filter.mp hz
    have hd := T.outside_degree_budget hc hz0
    rw [←T.label_card_eq hg hz0,hz1] at hd
    have he : G.neighborFinset z∩T.SameTwos=G.neighborFinset z∩T.Zs := by
      ext w
      simp only [mem_inter,G.mem_neighborFinset]
      constructor
      · intro h
        exact ⟨h.1,(mem_filter.mp (mem_filter.mp h.2).1).1⟩
      · intro h
        exact ⟨h.1,T.one_neighbor_same_two hc hfar hg hz h.2 h.1⟩
    unfold degIn
    rw [he]
    change degIn G T.Zs z=2
    omega
  have h2 : ∀ z∈T.SameTwos,degIn G T.Ones z≤1 := by
    intro z hz
    obtain ⟨hz0,hz2⟩ := mem_filter.mp (mem_filter.mp hz).1
    have hd := T.outside_degree_budget hc hz0
    rw [←T.label_card_eq hg hz0,hz2] at hd
    have hsub : T.Ones⊆T.Zs := filter_subset _ _
    exact (degIn_le G _ _ _ hsub).trans (by omega)
  have he := degIn_symm G T.Ones T.SameTwos
  rw [sum_congr rfl h1,sum_const,nsmul_eq_mul] at he
  have hh := sum_le_sum h2
  rw [sum_const,nsmul_eq_mul,mul_one] at hh
  change T.Ones.card*2=(∑ x∈T.SameTwos,degIn G T.Ones x) at he
  change (∑ x∈T.SameTwos,degIn G T.Ones x)≤T.SameTwos.card at hh
  omega

/-- All labels on a one-label center or a same-parity two-label
vertex must be paid by a matched Y slot. -/
theorem exceptional_charge (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hg : GirthSix G) : T.Ones.card+2*T.SameTwos.card≤T.Ms.card := by
  classical
  let E := T.Ones∪T.SameTwos
  have hEsub : E⊆T.Zs := by
    intro z hz
    rcases mem_union.mp hz with h|h
    · exact (mem_filter.mp h).1
    · exact (mem_filter.mp (mem_filter.mp h).1).1
  have hEdis : Disjoint T.Ones T.SameTwos := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    have h1' := (mem_filter.mp h1).2
    have h2' := (mem_filter.mp (mem_filter.mp h2).1).2
    omega
  have hcharge : ∀ y∈T.Ys,degIn G E y ≤ (if 0<degIn G T.Ys y then 1 else 0) := by
    intro y hy
    obtain ⟨i,a,rfl⟩ := T.mem_Ys.mp hy
    have hd := T.child_degree_budget hc (i:=i) (a:=a)
    by_cases hM : 0<degIn G T.Ys (T.Y i a)
    · have h := degIn_le G E T.Zs (T.Y i a) hEsub
      simp [hM]
      omega
    · have he : degIn G E (T.Y i a)=0 := by
        by_contra! h
        obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0<degIn G E (T.Y i a))
        obtain ⟨hyz,hz⟩ := mem_inter.mp hz
        have hyz' := (G.mem_neighborFinset _ _).mp hyz
        have hz0 := hEsub hz
        have hu : T.unmatched i a := by
          intro j b h
          have hy' : T.Y j b∈T.Ys := T.mem_Ys.mpr ⟨j,b,rfl⟩
          have hm : T.Y j b∈G.neighborFinset (T.Y i a)∩T.Ys :=
            mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h,hy'⟩
          exact hM (card_pos.mpr ⟨_,hm⟩)
        have hdem := T.unmatched_neighbor_demand hfar (T.mem_Zs.mp hz0) hu hyz'
        have hi : i∈T.labels z := T.mem_labels.mpr ⟨a,hyz'⟩
        have hs : (T.labels z).card=1 ∨
            (T.labels z).card=2 ∧ SameParity (T.labels z) := by
          rcases mem_union.mp hz with h|h
          · exact Or.inl (mem_filter.mp h).2
          · exact Or.inr ⟨(mem_filter.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩
        exact small_parity_no_demand _ _ hi hs hdem
      simp [hM,he]
  have hh := sum_le_sum hcharge
  rw [degIn_symm G T.Ys E,←sum_filter,sum_const,nsmul_eq_mul,mul_one] at hh
  have hl : ∀ z∈E,degIn G T.Ys z=(T.labels z).card :=
    fun z hz=>(T.label_card_eq hg (hEsub hz)).symm
  rw [sum_congr rfl hl] at hh
  change (∑ z∈T.Ones∪T.SameTwos,(T.labels z).card)≤T.Ms.card at hh
  have h1 : ∀ z∈T.Ones,(T.labels z).card=1 := fun z hz=>(mem_filter.mp hz).2
  have h2 : ∀ z∈T.SameTwos,(T.labels z).card=2 := fun z hz=>(mem_filter.mp (mem_filter.mp hz).1).2
  rw [sum_union hEdis,sum_congr rfl h1,sum_congr rfl h2,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one] at hh
  change T.Ones.card+T.SameTwos.card*2≤T.Ms.card at hh
  omega

/-- The matched set has even cardinality by the actual unique
neighbor involution. This parity is load-bearing in the next
integer cut: without it, five matched slots and one center are not
excluded by the aggregate inequalities. -/
theorem matched_card_even (hg : GirthSix G) : 2∣T.Ms.card := by
  classical
  have hex : ∀ y : V,∃ z,y∈T.Ms →
      z∈T.Ms ∧ G.Adj y z ∧ ∀ x∈T.Ys,G.Adj y x→x=z := by
    intro y
    by_cases hy : y∈T.Ms
    · obtain ⟨hy0,hypos⟩ := mem_filter.mp hy
      obtain ⟨z,hz⟩ := card_pos.mp hypos
      obtain ⟨hyz,hz0⟩ := mem_inter.mp hz
      have he := (G.mem_neighborFinset _ _).mp hyz
      have hzpos : 0<degIn G T.Ys z := card_pos.mpr ⟨y,mem_inter.mpr
        ⟨(G.mem_neighborFinset _ _).mpr he.symm,hy0⟩⟩
      refine ⟨z,fun _=>⟨mem_filter.mpr ⟨hz0,hzpos⟩,he,?_⟩⟩
      intro x hx h
      have hxm : x∈G.neighborFinset y∩T.Ys := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h,hx⟩
      obtain ⟨i,a,hy'⟩ := T.mem_Ys.mp hy0
      have hh : degIn G T.Ys y≤1 := by rw [hy']; exact T.child_degree_le_one hg
      exact card_le_one.mp hh x hxm z (mem_inter.mpr ⟨hyz,hz0⟩)
    · exact ⟨y,fun h=>(hy h).elim⟩
  choose f hf using hex
  have hinv : ∀ y∈T.Ms,f (f y)=y := by
    intro y hy
    have h := hf y hy
    exact ((hf (f y) h.1).2.2 y (mem_filter.mp hy).1 h.2.1.symm).symm
  let R := Fintype.equivFin V
  let A := T.Ms.filter fun y=>R y<R (f y)
  have hu : A∪A.image f=T.Ms := by
    ext y
    constructor
    · intro hy
      rcases mem_union.mp hy with h|h
      · exact (mem_filter.mp h).1
      · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
        exact (hf x (mem_filter.mp hx).1).1
    · intro hy
      have hn : R y≠R (f y) := fun h=>(hf y hy).2.1.ne (R.injective h)
      rcases lt_or_gt_of_ne hn with h|h
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hy,h⟩))
      · have hh : f y∈A := mem_filter.mpr ⟨(hf y hy).1,by rw [hinv y hy]; exact h⟩
        exact mem_union.mpr (Or.inr (mem_image.mpr ⟨f y,hh,hinv y hy⟩))
  have hd : Disjoint A (A.image f) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy'
    have h1 := (mem_filter.mp hx).2
    have h2 := (mem_filter.mp hy).2
    rw [hinv x (mem_filter.mp hx).1] at h2
    exact lt_asymm h1 h2
  have hi : Set.InjOn f (A:Set V) := by
    intro y hy z hz he
    have h1 := hinv y (mem_filter.mp hy).1
    have h2 := hinv z (mem_filter.mp hz).1
    rw [he] at h1
    exact h1.symm.trans h2
  have hh := congrArg Finset.card hu
  rw [card_union_of_disjoint hd,card_image_iff.mpr hi] at hh
  exact ⟨A.card,by omega⟩

/-- The actual graph's complement consists exclusively of two- and
three-label vertices, and the matched-child set has at most four slots. -/
theorem actual_outer_profile (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hg : GirthSix G) (hm : G.edgeFinset.card=51) :
    T.Ms.card≤4 ∧ T.Ones=∅ ∧ T.Twos.card=6+T.Ms.card ∧ T.Threes.card+T.Ms.card=4 := by
  obtain ⟨hN,hlabels⟩ := T.outside_label_count_total hc hfar hg hm
  have hslots := T.total_child_slots hc hg
  have h1 := T.one_center_charge hc hfar hg
  have h2 := T.exceptional_charge hc hfar hg
  obtain ⟨e,he⟩ := T.matched_card_even hg
  have hz : T.Ones.card=0 := by omega
  exact ⟨by omega,card_eq_zero.mp hz,by omega,by omega⟩

end TubeFrame

#print axioms TubeFrame.card_Zs
#print axioms TubeFrame.label_card_eq
#print axioms TubeFrame.outside_labels_nonempty
#print axioms TubeFrame.matched_card_even
#print axioms TubeFrame.actual_outer_profile
end Erdos934Subcubic
