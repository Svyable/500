/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CycleFiveChildren
import TubeCounts

namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

namespace Cycle5Frame
variable (T : Cycle5Frame G)

def C5s : Finset V := (univ : Finset (Fin 5)).image T.C
def X5s : Finset V := (univ : Finset (Fin 5)).image T.X
def Y5s : Finset V := (univ : Finset (Fin 5)).biUnion T.children
def CX5s : Finset V := T.C5s∪T.X5s
def core5s : Finset V := T.CX5s∪T.Y5s
def O5s : Finset V := active G \ T.core5s

theorem mem_C5s {z : V} : z∈T.C5s ↔ ∃ i : Fin 5,z=T.C i := by
  simp [C5s,eq_comm]
theorem mem_X5s {z : V} : z∈T.X5s ↔ ∃ i : Fin 5,z=T.X i := by
  simp [X5s,eq_comm]
theorem mem_Y5s {z : V} : z∈T.Y5s ↔ ∃ i : Fin 5,z∈T.children i := by
  simp [Y5s]
theorem mem_CX5s {z : V} : z∈T.CX5s ↔ (∃ i : Fin 5,z=T.C i) ∨ (∃ i : Fin 5,z=T.X i) := by
  simp only [CX5s,mem_union,T.mem_C5s,T.mem_X5s]
theorem mem_core5s {z : V} : z∈T.core5s ↔ z∈T.CX5s ∨ z∈T.Y5s := by
  simp [core5s]
theorem mem_O5s {z : V} : z∈T.O5s ↔ z∈active G ∧ z∉T.CX5s ∧ z∉T.Y5s := by
  simp [O5s,core5s,not_or]

theorem C5X5_disjoint (hc : CubicOnSupport G) (hg : GirthFive G) :
    Disjoint T.C5s T.X5s := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  obtain ⟨i,rfl⟩ := T.mem_C5s.mp hz
  obtain ⟨j,h⟩ := T.mem_X5s.mp hz'
  exact T.spoke_not_cycle hc hg j i h.symm

theorem CX5Y5_disjoint (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=48) (hg : GirthFive G) :
    Disjoint T.CX5s T.Y5s := by
  rw [Finset.disjoint_left]
  intro z hz hy
  obtain ⟨i,hi⟩ := T.mem_Y5s.mp hy
  rcases T.mem_CX5s.mp hz with ⟨j,hj⟩|⟨j,hj⟩
  · exact T.child_off_cycle hc hg hi j hj
  · exact T.child_off_spoke hc hf hm hg hi j hj

theorem Y5O5_disjoint : Disjoint T.Y5s T.O5s := by
  rw [Finset.disjoint_left]
  intro z hy ho
  exact (T.mem_O5s.mp ho).2.2 hy

theorem children_pairwise (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=48) (hg : GirthFive G) :
    ((univ : Finset (Fin 5)):Set (Fin 5)).PairwiseDisjoint T.children := by
  intro i _ j _ hij
  exact T.no_shared_children_48 hc hf hm hg hij

theorem card_Y5s (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=48) (hg : GirthFive G) : T.Y5s.card=10 := by
  rw [Y5s,card_biUnion (T.children_pairwise hc hf hm hg)]
  have h : ∀ i∈(univ : Finset (Fin 5)),(T.children i).card=2 := fun i _=>T.children_card hc i
  rw [sum_congr rfl h]
  decide

theorem core5_active : T.core5s⊆active G := by
  intro z hz
  rcases T.mem_core5s.mp hz with hz|hy
  · rcases T.mem_CX5s.mp hz with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact adj_active G (T.CX i).symm
    · exact adj_active G (T.CX i)
  · obtain ⟨i,hi⟩ := T.mem_Y5s.mp hy
    exact adj_active G (T.mem_children.mp hi).2

theorem card_O5s (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=48) (hg : GirthFive G) : T.O5s.card=12 := by
  have hC : T.C5s.card=5 := by
    rw [C5s,card_image_of_injective _ T.C.injective]
    decide
  have hX : T.X5s.card=5 := by
    rw [X5s,card_image_of_injective _ (T.spokes_inj5 hc hg)]
    decide
  have hK : T.core5s.card=20 := by
    rw [core5s,card_union_of_disjoint (T.CX5Y5_disjoint hc hf hm hg),CX5s,
      card_union_of_disjoint (T.C5X5_disjoint hc hg),hC,hX,T.card_Y5s hc hf hm hg]
  have hact := active_degree_sum G hc
  rw [O5s,card_sdiff_of_subset T.core5_active,hK]
  omega

theorem C5_next {i : Fin 5} {x : V} (h : G.Adj (T.C i) x) :
    x=T.C (i-1) ∨ x=T.C (i+1) ∨ x=T.X i := by
  have hh := (G.mem_neighborFinset _ _).mpr h
  rw [T.nbr,mem_insert,mem_insert,mem_singleton] at hh
  exact hh

theorem X5_next {i : Fin 5} {x : V} (h : G.Adj (T.X i) x) :
    x=T.C i ∨ x∈T.children i := by
  by_cases he : x=T.C i
  · exact Or.inl he
  · exact Or.inr (T.mem_children.mpr ⟨he,h⟩)

theorem C5_mem_CX (i : Fin 5) : T.C i∈T.CX5s :=
  T.mem_CX5s.mpr (Or.inl ⟨i,rfl⟩)
theorem X5_mem_CX (i : Fin 5) : T.X i∈T.CX5s :=
  T.mem_CX5s.mpr (Or.inr ⟨i,rfl⟩)

theorem C5_step_core {i : Fin 5} {x : V} (h : G.Adj (T.C i) x) : x∈T.CX5s := by
  rcases T.C5_next h with rfl|rfl|rfl
  · exact T.C5_mem_CX _
  · exact T.C5_mem_CX _
  · exact T.X5_mem_CX _

theorem X5_step_core {i : Fin 5} {x : V} (h : G.Adj (T.X i) x) : x∈T.core5s := by
  rcases T.X5_next h with rfl|hy
  · exact T.mem_core5s.mpr (Or.inl (T.C5_mem_CX i))
  · exact T.mem_core5s.mpr (Or.inr (T.mem_Y5s.mpr ⟨i,hy⟩))

theorem CX5_walk_one {x z : V} (hx : x∈T.CX5s) (w : G.Walk x z) (hw : w.length<2) :
    z∈T.core5s := by
  cases w with
  | nil => exact T.mem_core5s.mpr (Or.inl hx)
  | @cons _ y z h w =>
    cases w with
    | nil =>
      rcases T.mem_CX5s.mp hx with ⟨i,rfl⟩|⟨i,rfl⟩
      · exact T.mem_core5s.mpr (Or.inl (T.C5_step_core h))
      · exact T.X5_step_core h
    | cons h' w => simp only [Walk.length_cons] at hw; omega

theorem C5_walk_two {i : Fin 5} {z : V} (w : G.Walk (T.C i) z) (hw : w.length<3) :
    z∈T.core5s := by
  cases w with
  | nil => exact T.mem_core5s.mpr (Or.inl (T.C5_mem_CX i))
  | cons h w =>
    simp only [Walk.length_cons] at hw
    exact T.CX5_walk_one (T.C5_step_core h) w (by omega)

theorem C5_walk_three {i : Fin 5} {z : V} (w : G.Walk (T.C i) z) (hw : w.length<4) :
    z∈T.core5s ∨ ∃ y∈T.children i,G.Adj y z := by
  cases w with
  | nil => exact Or.inl (T.mem_core5s.mpr (Or.inl (T.C5_mem_CX i)))
  | @cons _ x z h w =>
    simp only [Walk.length_cons] at hw
    rcases T.C5_next h with rfl|rfl|rfl
    · exact Or.inl (T.C5_walk_two w (by omega))
    · exact Or.inl (T.C5_walk_two w (by omega))
    · cases w with
      | nil => exact Or.inl (T.mem_core5s.mpr (Or.inl (T.X5_mem_CX i)))
      | @cons _ y z h' w =>
        simp only [Walk.length_cons] at hw
        rcases T.X5_next h' with rfl|hy
        · exact Or.inl (T.CX5_walk_one (T.C5_mem_CX i) w (by omega))
        · cases w with
          | nil => exact Or.inl (T.mem_core5s.mpr (Or.inr (T.mem_Y5s.mpr ⟨i,hy⟩)))
          | cons e w =>
            cases w with
            | nil => exact Or.inr ⟨_,hy,e⟩
            | cons e' w => simp only [Walk.length_cons] at hw; omega

def labels5 (z : V) : Finset (Fin 5) :=
  univ.filter fun i=>0<(G.neighborFinset z∩T.children i).card

theorem mem_labels5 {z : V} {i : Fin 5} :
    i∈T.labels5 z ↔ ∃ y∈T.children i,G.Adj y z := by
  rw [labels5,mem_filter]
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨y,hy⟩ := card_pos.mp h
    exact ⟨y,(mem_inter.mp hy).2,((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1).symm⟩
  · rintro ⟨y,hy,he⟩
    exact ⟨mem_univ _,card_pos.mpr ⟨y,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he.symm,hy⟩⟩⟩

theorem C5_walk_outer {i : Fin 5} {z : V} (hz : z∈T.O5s) (w : G.Walk (T.C i) z)
    (hw : w.length<4) : i∈T.labels5 z := by
  rcases T.C5_walk_three w hw with he|he
  · exact ((mem_sdiff.mp hz).2 he).elim
  · exact T.mem_labels5.mpr he

theorem outside5_cover (hf : ¬HasFarEdges G 4) {u v : V} (hu : u∈T.O5s) (hv : v∈T.O5s)
    (he : G.Adj u v) : ∀ i : Fin 5,i∈T.labels5 u∪T.labels5 v ∨ i+1∈T.labels5 u∪T.labels5 v := by
  intro i
  obtain ⟨a,ha,b,hb,w,hw⟩ := near_edges G hf (T.adj i) he
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
  rcases ha with ha|ha <;> subst a <;> rcases hb with hb|hb <;> subst b
  · exact Or.inl (mem_union.mpr (Or.inl (T.C5_walk_outer hu w hw)))
  · exact Or.inl (mem_union.mpr (Or.inr (T.C5_walk_outer hv w hw)))
  · exact Or.inr (mem_union.mpr (Or.inl (T.C5_walk_outer hu w hw)))
  · exact Or.inr (mem_union.mpr (Or.inr (T.C5_walk_outer hv w hw)))

theorem cover5_card : ∀ s : Finset (Fin 5),(∀ i : Fin 5,i∈s ∨ i+1∈s)→3≤s.card := by
  decide +kernel

theorem outer5_no_CX {z x : V} (hz : z∈T.O5s) (hx : x∈T.CX5s) :
    ¬G.Adj z x := by
  intro h
  rcases T.mem_CX5s.mp hx with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact (T.mem_O5s.mp hz).2.1 (T.C5_step_core h.symm)
  · exact (mem_sdiff.mp hz).2 (T.X5_step_core h.symm)

theorem outer5_neighbor_partition {z : V} (hz : z∈T.O5s) :
    G.neighborFinset z=(G.neighborFinset z∩T.Y5s)∪(G.neighborFinset z∩T.O5s) := by
  ext x
  simp only [mem_union,mem_inter,G.mem_neighborFinset]
  constructor
  · intro h
    by_cases hy : x∈T.Y5s
    · exact Or.inl ⟨h,hy⟩
    · exact Or.inr ⟨h,T.mem_O5s.mpr ⟨adj_active G h,fun hx=>T.outer5_no_CX hz hx h,hy⟩⟩
  · rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h

theorem outer5_degree_budget (hc : CubicOnSupport G) {z : V} (hz : z∈T.O5s) :
    degIn G T.Y5s z+degIn G T.O5s z=3 := by
  have hd := active_degree G hc (T.mem_O5s.mp hz).1
  rw [T.outer5_neighbor_partition hz] at hd
  have hdis : Disjoint (G.neighborFinset z∩T.Y5s) (G.neighborFinset z∩T.O5s) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (Finset.disjoint_left.mp T.Y5O5_disjoint) (mem_inter.mp hx).2 (mem_inter.mp hy).2
  rw [card_union_of_disjoint hdis] at hd
  exact hd

theorem label5_card_le (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=48) (hg : GirthFive G) (z : V) :
    (T.labels5 z).card≤degIn G T.Y5s z := by
  classical
  let P := fun i : Fin 5=>G.neighborFinset z∩T.children i
  have hdis : ((univ : Finset (Fin 5)):Set (Fin 5)).PairwiseDisjoint P := by
    intro i _ j _ hij
    change Disjoint (P i) (P j)
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (Finset.disjoint_left.mp (T.no_shared_children_48 hc hf hm hg hij))
      (mem_inter.mp hx).2 (mem_inter.mp hy).2
  have hE : (univ : Finset (Fin 5)).biUnion P=G.neighborFinset z∩T.Y5s := by
    ext x
    simp only [P,mem_biUnion,mem_univ,true_and,mem_inter,T.mem_Y5s]
    constructor
    · rintro ⟨i,hx,hy⟩
      exact ⟨hx,i,hy⟩
    · rintro ⟨hx,i,hy⟩
      exact ⟨i,hx,hy⟩
  unfold degIn
  rw [←hE,card_biUnion hdis]
  have h : ∀ i∈(univ : Finset (Fin 5)),(if i∈T.labels5 z then 1 else 0)≤(P i).card := by
    intro i _
    split
    · rename_i hi
      have hp : 0<(P i).card := (mem_filter.mp hi).2
      omega
    · omega
  have hh := sum_le_sum h
  have hsum : (∑ i : Fin 5,if i∈T.labels5 z then 1 else 0)=(T.labels5 z).card := by
    rw [←sum_filter]
    have he : (univ : Finset (Fin 5)).filter (fun i=>i∈T.labels5 z)=T.labels5 z := by ext i; simp
    rw [he,sum_const,nsmul_eq_mul,mul_one]
    rfl
  rw [hsum] at hh
  exact hh

theorem outside5_labels_nonzero (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=48) (hg : GirthFive G) {z : V} (hz : z∈T.O5s) :
    0<degIn G T.Y5s z := by
  by_contra! h
  have hd := T.outer5_degree_budget hc hz
  obtain ⟨w,hw⟩ := card_pos.mp (by omega : 0<degIn G T.O5s z)
  obtain ⟨hzw,hw⟩ := mem_inter.mp hw
  have he := (G.mem_neighborFinset _ _).mp hzw
  have hd' := T.outer5_degree_budget hc hw
  have hpos : 0<degIn G T.O5s w := card_pos.mpr ⟨z,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he.symm,hz⟩⟩
  have hcover := cover5_card (T.labels5 z∪T.labels5 w) (T.outside5_cover hf hz hw he)
  have hcu := card_union_le (T.labels5 z) (T.labels5 w)
  have h1 := T.label5_card_le hc hf hm hg z
  have h2 := T.label5_card_le hc hf hm hg w
  omega

def Ones5 : Finset V := T.O5s.filter fun z=>degIn G T.Y5s z=1
def Twos5 : Finset V := T.O5s.filter fun z=>degIn G T.Y5s z=2
def Threes5 : Finset V := T.O5s.filter fun z=>degIn G T.Y5s z=3

theorem outside5_count_total (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=48) (hg : GirthFive G) :
    T.Ones5.card+T.Twos5.card+T.Threes5.card=12 ∧
    (∑ z∈T.O5s,degIn G T.Y5s z)=T.Ones5.card+2*T.Twos5.card+3*T.Threes5.card := by
  classical
  have hval : ∀ z∈T.O5s,1≤degIn G T.Y5s z ∧ degIn G T.Y5s z≤3 := by
    intro z hz
    have h := T.outside5_labels_nonzero hc hf hm hg hz
    have hd := T.outer5_degree_budget hc hz
    omega
  have hu : T.Ones5∪T.Twos5∪T.Threes5=T.O5s := by
    ext z
    simp only [Ones5,Twos5,Threes5,mem_union,mem_filter]
    constructor
    · tauto
    · intro hz
      have hh := hval z hz
      have he : degIn G T.Y5s z=1 ∨ degIn G T.Y5s z=2 ∨ degIn G T.Y5s z=3 := by omega
      tauto
  have hdis1 : Disjoint T.Ones5 T.Twos5 := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    have h1 := (mem_filter.mp hz).2
    have h2 := (mem_filter.mp hz').2
    omega
  have hdis2 : Disjoint (T.Ones5∪T.Twos5) T.Threes5 := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    have h3 := (mem_filter.mp hz').2
    rcases mem_union.mp hz with h|h
    · have h1 := (mem_filter.mp h).2; omega
    · have h2 := (mem_filter.mp h).2; omega
  have hh := congrArg Finset.card hu
  rw [card_union_of_disjoint hdis2,card_union_of_disjoint hdis1,T.card_O5s hc hf hm hg] at hh
  refine ⟨hh,?_⟩
  rw [←hu,sum_union hdis2,sum_union hdis1]
  have h1 : ∀ z∈T.Ones5,degIn G T.Y5s z=1 := fun z hz=>(mem_filter.mp hz).2
  have h2 : ∀ z∈T.Twos5,degIn G T.Y5s z=2 := fun z hz=>(mem_filter.mp hz).2
  have h3 : ∀ z∈T.Threes5,degIn G T.Y5s z=3 := fun z hz=>(mem_filter.mp hz).2
  rw [sum_congr rfl h1,sum_congr rfl h2,sum_congr rfl h3,sum_const,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul,mul_one]
  change T.Ones5.card+T.Twos5.card*2+T.Threes5.card*3=_
  omega

theorem one5_neighbor_two (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=48) (hg : GirthFive G) {u v : V} (hu : u∈T.Ones5)
    (hv : v∈T.O5s) (he : G.Adj u v) : v∈T.Twos5 := by
  obtain ⟨hu0,hu1⟩ := mem_filter.mp hu
  have hd := T.outer5_degree_budget hc hv
  have hpos : 0<degIn G T.O5s v := card_pos.mpr ⟨u,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he.symm,hu0⟩⟩
  have hcover := cover5_card (T.labels5 u∪T.labels5 v) (T.outside5_cover hf hu0 hv he)
  have hmax := card_union_le (T.labels5 u) (T.labels5 v)
  have h1 := T.label5_card_le hc hf hm hg u
  have h2 := T.label5_card_le hc hf hm hg v
  exact mem_filter.mpr ⟨hv,by omega⟩

theorem one5_center_charge (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=48) (hg : GirthFive G) : 2*T.Ones5.card≤T.Twos5.card := by
  classical
  have h1 : ∀ z∈T.Ones5,degIn G T.Twos5 z=2 := by
    intro z hz
    obtain ⟨hz0,hz1⟩ := mem_filter.mp hz
    have hd := T.outer5_degree_budget hc hz0
    have he : G.neighborFinset z∩T.Twos5=G.neighborFinset z∩T.O5s := by
      ext w
      simp only [mem_inter,G.mem_neighborFinset]
      constructor
      · intro h
        exact ⟨h.1,(mem_filter.mp h.2).1⟩
      · intro h
        exact ⟨h.1,T.one5_neighbor_two hc hf hm hg hz h.2 h.1⟩
    unfold degIn
    rw [he]
    change degIn G T.O5s z=2
    omega
  have h2 : ∀ z∈T.Twos5,degIn G T.Ones5 z≤1 := by
    intro z hz
    obtain ⟨hz0,hz2⟩ := mem_filter.mp hz
    have hd := T.outer5_degree_budget hc hz0
    have hsub : T.Ones5⊆T.O5s := filter_subset _ _
    exact (degIn_le G _ _ _ hsub).trans (by omega)
  have he := degIn_symm G T.Ones5 T.Twos5
  rw [sum_congr rfl h1,sum_const,nsmul_eq_mul] at he
  have hh := sum_le_sum h2
  rw [sum_const,nsmul_eq_mul,mul_one] at hh
  change T.Ones5.card*2=(∑ x∈T.Twos5,degIn G T.Ones5 x) at he
  change (∑ x∈T.Twos5,degIn G T.Ones5 x)≤T.Twos5.card at hh
  omega

theorem child5_slot_cap (hc : CubicOnSupport G) {y : V} (hy : y∈T.Y5s) :
    degIn G T.O5s y≤2 := by
  obtain ⟨i,hi⟩ := T.mem_Y5s.mp hy
  have he := (T.mem_children.mp hi).2
  have hd := hc _ _ he
  have hsub : G.neighborFinset y∩T.O5s⊆(G.neighborFinset y).erase (T.X i) := by
    intro x hx
    obtain ⟨hn,ho⟩ := mem_inter.mp hx
    refine mem_erase.mpr ⟨?_,hn⟩
    intro h
    subst x
    exact (T.mem_O5s.mp ho).2.1 (T.X5_mem_CX i)
  have hcard := card_le_card hsub
  rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr he.symm),hd] at hcard
  exact hcard

theorem total5_child_cap (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=48) (hg : GirthFive G) :
    (∑ z∈T.O5s,degIn G T.Y5s z)≤20 := by
  have hh := sum_le_sum (fun y hy=>T.child5_slot_cap hc hy)
  rw [degIn_symm G T.Y5s T.O5s,sum_const,nsmul_eq_mul,T.card_Y5s hc hf hm hg] at hh
  exact hh

/-- The twelve actual outside vertices have four one-parent centers
and eight two-parent leaves. All twenty available child slots meet
the outside; no three-parent node survives. -/
theorem actual_five_star_counts (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=48) (hg : GirthFive G) :
    T.Ones5.card=4 ∧ T.Twos5.card=8 ∧ T.Threes5.card=0 ∧
    (∑ z∈T.O5s,degIn G T.Y5s z)=20 := by
  obtain ⟨h1,h2⟩ := T.outside5_count_total hc hf hm hg
  have h3 := T.one5_center_charge hc hf hm hg
  have h4 := T.total5_child_cap hc hf hm hg
  omega

theorem child5_slots_exact (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=48) (hg : GirthFive G) {y : V} (hy : y∈T.Y5s) :
    degIn G T.O5s y=2 := by
  have h := (T.actual_five_star_counts hc hf hm hg).2.2.2
  have he := degIn_symm G T.Y5s T.O5s
  change (∑ z∈T.Y5s,degIn G T.O5s z)=(∑ z∈T.O5s,degIn G T.Y5s z) at he
  rw [h] at he
  have hcap : ∀ z∈T.Y5s,degIn G T.O5s z≤2 := fun z hz=>T.child5_slot_cap hc hz
  by_contra hne
  have hlt : degIn G T.O5s y<2 := by have h' := hcap y hy; omega
  have hs : (∑ z∈T.Y5s,degIn G T.O5s z)<∑ z∈T.Y5s,(2:ℕ) :=
    sum_lt_sum hcap ⟨y,hy,hlt⟩
  rw [he,sum_const,nsmul_eq_mul,T.card_Y5s hc hf hm hg] at hs
  omega

theorem no_Y5_edge (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=48) (hg : GirthFive G) {y z : V} (hy : y∈T.Y5s)
    (hz : z∈T.Y5s) : ¬G.Adj y z := by
  intro he
  obtain ⟨i,hi⟩ := T.mem_Y5s.mp hy
  have hxy := (T.mem_children.mp hi).2
  obtain ⟨j,hzj⟩ := T.mem_Y5s.mp hz
  have hn : T.X i≠z := (T.child_off_spoke hc hf hm hg hzj i).symm
  let P := ({T.X i,z}:Finset V)
  let Q := G.neighborFinset y∩T.O5s
  have hp : P.card=2 := by simp [P,hn]
  have hq : Q.card=2 := T.child5_slots_exact hc hf hm hg hy
  have hdis : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro x hx hq'
    simp only [P,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact (T.mem_O5s.mp (mem_inter.mp hq').2).2.1 (T.X5_mem_CX i)
    · exact (T.mem_O5s.mp (mem_inter.mp hq').2).2.2 hz
  have hsub : P∪Q⊆G.neighborFinset y := by
    intro x hx
    rcases mem_union.mp hx with hp'|hq'
    · simp only [P,mem_insert,mem_singleton] at hp'
      rcases hp' with rfl|rfl
      · exact (G.mem_neighborFinset _ _).mpr hxy.symm
      · exact (G.mem_neighborFinset _ _).mpr he
    · exact (mem_inter.mp hq').1
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hdis,hp,hq,hc _ _ hxy] at hcard
  omega

theorem one5_two_neighbors (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=48) (hg : GirthFive G) {z : V} (hz : z∈T.Ones5) :
    degIn G T.Twos5 z=2 := by
  obtain ⟨hz0,hz1⟩ := mem_filter.mp hz
  have hd := T.outer5_degree_budget hc hz0
  have he : G.neighborFinset z∩T.Twos5=G.neighborFinset z∩T.O5s := by
    ext w
    simp only [mem_inter,G.mem_neighborFinset]
    constructor
    · intro h
      exact ⟨h.1,(mem_filter.mp h.2).1⟩
    · intro h
      exact ⟨h.1,T.one5_neighbor_two hc hf hm hg hz h.2 h.1⟩
  unfold degIn
  rw [he]
  change degIn G T.O5s z=2
  omega

theorem two5_one_neighbor (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=48) (hg : GirthFive G) {z : V} (hz : z∈T.Twos5) :
    degIn G T.Ones5 z=1 := by
  have hle : ∀ x∈T.Twos5,degIn G T.Ones5 x≤1 := by
    intro x hx
    obtain ⟨hx0,hx2⟩ := mem_filter.mp hx
    have hd := T.outer5_degree_budget hc hx0
    exact (degIn_le G _ _ _ (filter_subset _ _ : T.Ones5⊆T.O5s)).trans (by omega)
  obtain ⟨h1,h2,_,_⟩ := T.actual_five_star_counts hc hf hm hg
  have hs := degIn_symm G T.Ones5 T.Twos5
  have hval : ∀ x∈T.Ones5,degIn G T.Twos5 x=2 := fun x hx=>T.one5_two_neighbors hc hf hm hg hx
  rw [sum_congr rfl hval,sum_const,nsmul_eq_mul,h1] at hs
  by_contra hn
  have hlt : degIn G T.Ones5 z<1 := by have h := hle z hz; omega
  have hh : (∑ x∈T.Twos5,degIn G T.Ones5 x)<∑ x∈T.Twos5,(1:ℕ) :=
    sum_lt_sum hle ⟨z,hz,hlt⟩
  rw [←hs,sum_const,nsmul_eq_mul,mul_one,h2] at hh
  omega

/-- Exact actual outside graph: four centers each with two
two-parent leaves, every leaf with exactly one center; every
child has exactly two outside ports and there are no Y-Y links. -/
theorem actual_star_graph (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=48) (hg : GirthFive G) :
    T.Ones5.card=4 ∧ T.Twos5.card=8 ∧ T.O5s=T.Ones5∪T.Twos5 ∧
    (∀ x∈T.Ones5,degIn G T.Twos5 x=2) ∧
    (∀ x∈T.Twos5,degIn G T.Ones5 x=1) ∧
    (∀ y∈T.Y5s,degIn G T.O5s y=2) ∧
    (∀ y∈T.Y5s,∀ z∈T.Y5s,¬G.Adj y z) := by
  obtain ⟨h1,h2,h3,_⟩ := T.actual_five_star_counts hc hf hm hg
  have hu : T.O5s=T.Ones5∪T.Twos5 := by
    ext x
    simp only [Ones5,Twos5,mem_union,mem_filter]
    constructor
    · intro hx
      have hp := T.outside5_labels_nonzero hc hf hm hg hx
      have hd := T.outer5_degree_budget hc hx
      by_cases h : degIn G T.Y5s x=3
      · have hm' : x∈T.Threes5 := mem_filter.mpr ⟨hx,h⟩
        have hh := card_pos.mpr ⟨x,hm'⟩
        omega
      · have he : degIn G T.Y5s x=1 ∨ degIn G T.Y5s x=2 := by omega
        tauto
    · tauto
  exact ⟨h1,h2,hu,fun x hx=>T.one5_two_neighbors hc hf hm hg hx,
    fun x hx=>T.two5_one_neighbor hc hf hm hg hx,
    fun y hy=>T.child5_slots_exact hc hf hm hg hy,
    fun y hy z hz=>T.no_Y5_edge hc hf hm hg hy hz⟩

end Cycle5Frame

#print axioms Cycle5Frame.card_O5s
#print axioms Cycle5Frame.C5_walk_outer
#print axioms Cycle5Frame.outside5_cover
#print axioms Cycle5Frame.label5_card_le
#print axioms Cycle5Frame.one5_center_charge
#print axioms Cycle5Frame.actual_five_star_counts
#print axioms Cycle5Frame.child5_slots_exact
#print axioms Cycle5Frame.no_Y5_edge
#print axioms Cycle5Frame.actual_star_graph
end Erdos934Subcubic
