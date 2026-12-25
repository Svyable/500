/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Blank outside-vertex edge charge for the C9-rooted obstruction.
The five-spoke stratum is eliminated by this counting argument,
not by the outer search.
-/
import CycleNineChildLabels
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace Cycle9Frame
variable (T : Cycle9Frame G)

def C9s : Finset V := univ.image T.C
def X9s : Finset V := univ.image T.X
def O9s : Finset V := active G \ T.CX9
def L9s : Finset V := T.O9s.filter fun y=>0<degIn G T.X9s y
def Z9s : Finset V := T.O9s \ T.L9s

theorem C9s_mem (i : Fin 9) : T.C i∈T.C9s :=
  mem_image.mpr ⟨i,mem_univ _,rfl⟩
theorem X9s_mem (i : Fin 9) : T.X i∈T.X9s :=
  mem_image.mpr ⟨i,mem_univ _,rfl⟩

theorem blank9_active {z : V} (hz : z∈T.Z9s) : z∈active G :=
  (mem_sdiff.mp (mem_sdiff.mp hz).1).1

theorem blank9_no_core {z x : V} (hz : z∈T.Z9s) (hx : x∈T.CX9) :
    ¬G.Adj z x := by
  intro e
  obtain ⟨ho,hn⟩ := mem_sdiff.mp hz
  rcases mem_union.mp hx with h|h
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact (mem_sdiff.mp ho).2 (T.C9_step_core e.symm)
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    apply hn
    exact mem_filter.mpr ⟨ho,card_pos.mpr
      ⟨T.X i,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,T.X9s_mem i⟩⟩⟩

theorem blank9_neighbor_outside {z y : V} (hz : z∈T.Z9s) (he : G.Adj z y) :
    y∈T.O9s :=
  mem_sdiff.mpr ⟨adj_active G he,fun h=>T.blank9_no_core hz h he⟩

/-- Distinct cycle labels accessible via one outside neighbor
and its spoke, in precisely three steps from the blank vertex. -/
def blankLabels9 (z : V) : Finset (Fin 9) :=
  univ.filter fun i=>∃ y∈G.neighborFinset z,G.Adj (T.X i) y

theorem mem_blankLabels9 {z : V} {i : Fin 9} :
    i∈T.blankLabels9 z ↔ ∃ y,G.Adj z y ∧ G.Adj (T.X i) y := by
  simp [blankLabels9,G.mem_neighborFinset]

theorem blank9_walk_label {i : Fin 9} {z : V} (hz : z∈T.Z9s)
    (w : G.Walk (T.C i) z) (hw : w.length<4) : i∈T.blankLabels9 z := by
  cases w with
  | nil => exact ((mem_sdiff.mp (mem_sdiff.mp hz).1).2 (T.C_mem_CX9 i)).elim
  | @cons _ x z e p =>
    have hx := T.C9_step_core e
    simp only [Walk.length_cons] at hw
    cases p with
    | nil => exact ((mem_sdiff.mp (mem_sdiff.mp hz).1).2 hx).elim
    | @cons _ y z f q =>
      simp only [Walk.length_cons] at hw
      cases q with
      | nil => exact (T.blank9_no_core hz hx f.symm).elim
      | @cons _ a z g r =>
        simp only [Walk.length_cons] at hw
        cases r with
        | nil =>
          rcases T.C9_next e with he|he|he
          · exact (T.blank9_no_core hz (T.C9_step_core (he ▸ f)) g.symm).elim
          · exact (T.blank9_no_core hz (T.C9_step_core (he ▸ f)) g.symm).elim
          · exact T.mem_blankLabels9.mpr ⟨y,g.symm,he ▸ f⟩
        | cons h r => simp only [Walk.length_cons] at hw; omega

theorem cover9_card : ∀ A : Finset (Fin 9),
    (∀ i : Fin 9,i∈A ∨ i+1∈A)→5≤A.card := by decide +kernel

theorem blank9_edge_cover (hf : ¬HasFarEdges G 4) {u v : V}
    (hu : u∈T.Z9s) (hv : v∈T.Z9s) (he : G.Adj u v) :
    5≤(T.blankLabels9 u).card+(T.blankLabels9 v).card := by
  have h : ∀ i : Fin 9,i∈T.blankLabels9 u∪T.blankLabels9 v ∨
      i+1∈T.blankLabels9 u∪T.blankLabels9 v := by
    intro i
    obtain ⟨a,ha,b,hb,w,hw⟩ := near_edges G hf (T.adj i) he
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact Or.inl (mem_union.mpr (Or.inl (T.blank9_walk_label hu w hw)))
    · exact Or.inl (mem_union.mpr (Or.inr (T.blank9_walk_label hv w hw)))
    · exact Or.inr (mem_union.mpr (Or.inl (T.blank9_walk_label hu w hw)))
    · exact Or.inr (mem_union.mpr (Or.inr (T.blank9_walk_label hv w hw)))
  exact (cover9_card _ h).trans (card_union_le _ _)

/-- If one neighbor is outside Z, at most two remaining
neighbors can lie in Z. This is the load-bearing incidence cap. -/
theorem blank9_deg_cap (hc : CubicOnSupport G) {y x : V}
    (he : G.Adj y x) (hx : x∉T.Z9s) : degIn G T.Z9s y≤2 := by
  have hsub : G.neighborFinset y∩T.Z9s⊆(G.neighborFinset y).erase x := by
    intro z hz
    obtain ⟨h1,h2⟩ := mem_inter.mp hz
    refine mem_erase.mpr ⟨?_,h1⟩
    intro h
    exact hx (h ▸ h2)
  have hcard := card_le_card hsub
  rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr he),hc _ _ he.symm] at hcard
  exact hcard

theorem blank9_positive_deg_cap (hc : CubicOnSupport G) {z : V}
    (_hz : z∈T.Z9s) (hp : 0<(T.blankLabels9 z).card) : degIn G T.Z9s z≤2 := by
  obtain ⟨i,hi⟩ := card_pos.mp hp
  obtain ⟨y,hzy,hxy⟩ := T.mem_blankLabels9.mp hi
  have hn : y∉T.Z9s := fun hy=>T.blank9_no_core hy (T.X_mem_CX9 i) hxy.symm
  exact T.blank9_deg_cap hc hzy hn

/-- A fixed cycle label can reach at most twice its spoke's
outside degree worth of distinct blank vertices. -/
theorem single_blank_label_bound (hc : CubicOnSupport G) (i : Fin 9) :
    (T.Z9s.filter fun z=>i∈T.blankLabels9 z).card≤2*degIn G T.O9s (T.X i) := by
  classical
  let A := G.neighborFinset (T.X i)∩T.O9s
  let B := fun y=>G.neighborFinset y∩T.Z9s
  have hsub : (T.Z9s.filter fun z=>i∈T.blankLabels9 z)⊆A.biUnion B := by
    intro z hz
    obtain ⟨hz0,hz1⟩ := mem_filter.mp hz
    obtain ⟨y,hzy,hxy⟩ := T.mem_blankLabels9.mp hz1
    exact mem_biUnion.mpr ⟨y,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hxy,
      T.blank9_neighbor_outside hz0 hzy⟩,
      mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hzy.symm,hz0⟩⟩
  have hb : ∀ y∈A,(B y).card≤2 := by
    intro y hy
    have he := (G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1
    have hn : T.X i∉T.Z9s := fun h=>(mem_sdiff.mp (mem_sdiff.mp h).1).2 (T.X_mem_CX9 i)
    exact T.blank9_deg_cap hc he.symm hn
  have h1 := card_le_card hsub
  have h2 : (A.biUnion B).card≤∑ y∈A,(B y).card := card_biUnion_le
  have h3 := sum_le_sum hb
  have h3' : (∑ y∈A,(B y).card)≤2*A.card := by
    simpa [Nat.mul_comm] using h3
  exact h1.trans (h2.trans h3')

/-- Total reachable-label mass, counting each blank-label pair once. -/
theorem blank_label_total_bound (hc : CubicOnSupport G) :
    ∑ z∈T.Z9s,(T.blankLabels9 z).card≤2*∑ i : Fin 9,degIn G T.O9s (T.X i) := by
  classical
  have hcard : ∀ z : V,(T.blankLabels9 z).card=
      ∑ i : Fin 9,if i∈T.blankLabels9 z then 1 else 0 := by
    intro z
    rw [←sum_filter]
    have he : (univ : Finset (Fin 9)).filter (fun i=>i∈T.blankLabels9 z)=T.blankLabels9 z := by ext i; simp
    rw [he,sum_const,nsmul_eq_mul,mul_one]
    rfl
  simp_rw [hcard]
  rw [sum_comm]
  have hsum : ∀ i : Fin 9,
      (∑ z∈T.Z9s,if i∈T.blankLabels9 z then 1 else 0)=
      (T.Z9s.filter fun z=>i∈T.blankLabels9 z).card := by
    intro i
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  simp_rw [hsum]
  have hh := sum_le_sum (fun i (_ : i∈(univ : Finset (Fin 9)))=>T.single_blank_label_bound hc i)
  rw [mul_sum]
  exact hh

#print axioms blank9_no_core
#print axioms blank9_walk_label
#print axioms cover9_card
#print axioms blank9_edge_cover
#print axioms blank9_deg_cap
#print axioms blank9_positive_deg_cap
#print axioms single_blank_label_bound
#print axioms blank_label_total_bound
end Cycle9Frame
end Erdos934Subcubic
