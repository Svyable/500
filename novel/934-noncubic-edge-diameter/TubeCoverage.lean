/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TubeGeometry
import TubeLedger

namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The actual 24-vertex tube extracted from a six-cycle. No label
or degree conclusion about its complement is assumed. -/
structure TubeFrame where
  C : Cycle6 G
  X : Fin 6→V
  Y : Fin 6→Fin 2→V
  CX : ∀ i,G.Adj (C.emb i) (X i)
  XY : ∀ i a,G.Adj (X i) (Y i a)
  XCne : ∀ i j,X i≠C.emb j
  YCne : ∀ i a j,Y i a≠C.emb j
  YXne : ∀ i a j,Y i a≠X j
  Xinj : Function.Injective X
  Yinj : Function.Injective (fun p : Fin 6×Fin 2=>Y p.1 p.2)
  Cneighbors : ∀ i,G.neighborFinset (C.emb i)={C.emb (i-1),C.emb (i+1),X i}
  Xneighbors : ∀ i,G.neighborFinset (X i)={C.emb i,Y i 0,Y i 1}
  Opp : ∀ i a j b,G.Adj (Y i a) (Y j b) → j=i+3

theorem tube_frame_exists (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hg : GirthSix G) (hm : G.edgeFinset.card=51) (C : Cycle6 G) :
    Nonempty (TubeFrame G) := by
  obtain ⟨X,hCX,hXC,hCn⟩ := C.spoke_exists hc hfar hg hm
  obtain ⟨Y,hXY,hOwn,hDiff,hXn⟩ := C.children_exists hc X hCX
  obtain ⟨hYC,hYX⟩ := C.children_outside hc hfar hg hm X hCX hXC Y hXY hOwn
  refine ⟨⟨C,X,Y,hCX,hXY,hXC,hYC,hYX,C.spokes_injective hc hfar hg hm X hCX hXC,
    C.children_injective hc hfar hg hm X hCX hXC Y hXY hDiff hYC hYX,hCn,hXn,?_⟩⟩
  intro i a j b h
  exact C.children_opposite hc hfar hg hm X hCX hXC Y hXY hYC hYX h

namespace TubeFrame
variable {G} (T : TubeFrame G)

def core (z : V) : Prop := (∃ i,z=T.C.emb i) ∨ ∃ i,z=T.X i

def child (z : V) : Prop := ∃ i a,z=T.Y i a

def outside (z : V) : Prop := z∈active G ∧ ¬T.core z ∧ ¬T.child z

def labels (z : V) : Finset (Fin 6) := by
  classical
  exact univ.filter fun i=>∃ a : Fin 2,G.Adj (T.Y i a) z

theorem mem_labels {z : V} {i : Fin 6} : i∈T.labels z ↔ ∃ a : Fin 2,G.Adj (T.Y i a) z := by
  classical
  simp [labels]

theorem C_next {i : Fin 6} {z : V} (h : G.Adj (T.C.emb i) z) :
    z=T.C.emb (i-1) ∨ z=T.C.emb (i+1) ∨ z=T.X i := by
  have h' := (G.mem_neighborFinset _ _).mpr h
  rwa [T.Cneighbors,mem_insert,mem_insert,mem_singleton] at h'

theorem X_next {i : Fin 6} {z : V} (h : G.Adj (T.X i) z) :
    z=T.C.emb i ∨ z=T.Y i 0 ∨ z=T.Y i 1 := by
  have h' := (G.mem_neighborFinset _ _).mpr h
  rwa [T.Xneighbors,mem_insert,mem_insert,mem_singleton] at h'

theorem core_one {i : Fin 6} {z : V} (p : G.Walk (T.C.emb i) z) (hp : p.length≤1) :
    T.core z := by
  cases p with
  | nil => exact Or.inl ⟨i,rfl⟩
  | cons h p =>
    cases p with
    | nil =>
      rcases T.C_next h with h|h|h
      · exact Or.inl ⟨_,h⟩
      · exact Or.inl ⟨_,h⟩
      · exact Or.inr ⟨_,h⟩
    | cons h' p => simp only [Walk.length_cons] at hp; omega

/-- Two steps from a cycle vertex can only reach the core or its own
branch children. -/
theorem cycle_walk_two {i : Fin 6} {z : V} (p : G.Walk (T.C.emb i) z) (hp : p.length≤2) :
    T.core z ∨ ∃ a : Fin 2,z=T.Y i a := by
  cases p with
  | nil => exact Or.inl (Or.inl ⟨i,rfl⟩)
  | @cons _ w z h q =>
    simp only [Walk.length_cons] at hp
    rcases T.C_next h with h|h|h
    · subst w
      exact Or.inl (T.core_one q (by omega))
    · subst w
      exact Or.inl (T.core_one q (by omega))
    · subst w
      cases q with
      | nil => exact Or.inl (Or.inr ⟨i,rfl⟩)
      | cons h' q =>
        cases q with
        | nil =>
          rcases T.X_next h' with h|h|h
          · exact Or.inl (Or.inl ⟨i,h⟩)
          · exact Or.inr ⟨0,h⟩
          · exact Or.inr ⟨1,h⟩
        | cons h'' q => simp only [Walk.length_cons] at hp; omega

/-- The exact radius-three reachable classification, without any
assumed graph automorphism or cardinality coincidence. -/
theorem cycle_walk_three {i : Fin 6} {z : V} (p : G.Walk (T.C.emb i) z) (hp : p.length<4) :
    T.core z ∨ (∃ j a,(j=i ∨ j=i-1 ∨ j=i+1) ∧ z=T.Y j a) ∨
      (∃ a : Fin 2,G.Adj (T.Y i a) z) := by
  cases p with
  | nil => exact Or.inl (Or.inl ⟨i,rfl⟩)
  | @cons _ w z h q =>
    simp only [Walk.length_cons] at hp
    rcases T.C_next h with h|h|h
    · subst w
      rcases T.cycle_walk_two q (by omega) with hh|⟨a,ha⟩
      · exact Or.inl hh
      · exact Or.inr (Or.inl ⟨i-1,a,Or.inr (Or.inl rfl),ha⟩)
    · subst w
      rcases T.cycle_walk_two q (by omega) with hh|⟨a,ha⟩
      · exact Or.inl hh
      · exact Or.inr (Or.inl ⟨i+1,a,Or.inr (Or.inr rfl),ha⟩)
    · subst w
      cases q with
      | nil => exact Or.inl (Or.inr ⟨i,rfl⟩)
      | @cons _ w z h' q =>
        simp only [Walk.length_cons] at hp
        rcases T.X_next h' with h|h|h
        · subst w
          exact Or.inl (T.core_one q (by omega))
        · subst w
          cases q with
          | nil => exact Or.inr (Or.inl ⟨i,0,Or.inl rfl,rfl⟩)
          | cons e q =>
            cases q with
            | nil => exact Or.inr (Or.inr ⟨0,e⟩)
            | cons e' q => simp only [Walk.length_cons] at hp; omega
        · subst w
          cases q with
          | nil => exact Or.inr (Or.inl ⟨i,1,Or.inl rfl,rfl⟩)
          | cons e q =>
            cases q with
            | nil => exact Or.inr (Or.inr ⟨1,e⟩)
            | cons e' q => simp only [Walk.length_cons] at hp; omega

theorem short_walk_to_outside {i : Fin 6} {z : V} (hz : T.outside z)
    (p : G.Walk (T.C.emb i) z) (hp : p.length<4) : i∈T.labels z := by
  rcases T.cycle_walk_three p hp with h|⟨j,a,_,he⟩|h
  · exact (hz.2.1 h).elim
  · exact (hz.2.2 ⟨j,a,he⟩).elim
  · exact T.mem_labels.mpr h

def unmatched (i : Fin 6) (a : Fin 2) : Prop :=
  ∀ j b,¬G.Adj (T.Y i a) (T.Y j b)

/-- A child with no child-to-child edge lies within three steps
only of its own or adjacent cycle vertices. -/
theorem short_walk_to_unmatched {i j : Fin 6} {a : Fin 2}
    (hu : T.unmatched j a) (p : G.Walk (T.C.emb i) (T.Y j a))
    (hp : p.length<4) : j=i ∨ j=i-1 ∨ j=i+1 := by
  rcases T.cycle_walk_three p hp with h|⟨k,b,hk,he⟩|⟨b,hb⟩
  · rcases h with ⟨k,hk⟩|⟨k,hk⟩
    · exact (T.YCne j a k hk).elim
    · exact (T.YXne j a k hk).elim
  · have he' : (j,a)=(k,b) := T.Yinj he
    have he'' : j=k := congrArg Prod.fst he'
    rw [he'']
    exact hk
  · exact (hu i b hb.symm).elim

/-- An edge between two outside vertices covers every cycle root by
its actual branch labels. -/
theorem outside_edge_cover (hfar : ¬HasFarEdges G 4) {z z' : V}
    (hz : T.outside z) (hz' : T.outside z') (hzz' : G.Adj z z') :
    ∀ i : Fin 6,i∈T.labels z∪T.labels z' ∨ i+1∈T.labels z∪T.labels z' := by
  intro i
  obtain ⟨a,ha,b,hb,w,hw⟩ := near_edges G hfar (T.C.adj i) hzz'
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
  rcases ha with ha|ha <;> subst a <;> rcases hb with hb|hb <;> subst b
  · exact Or.inl (mem_union.mpr (Or.inl (T.short_walk_to_outside hz w hw)))
  · exact Or.inl (mem_union.mpr (Or.inr (T.short_walk_to_outside hz' w hw)))
  · exact Or.inr (mem_union.mpr (Or.inl (T.short_walk_to_outside hz w hw)))
  · exact Or.inr (mem_union.mpr (Or.inr (T.short_walk_to_outside hz' w hw)))

/-- The two opposite roots must be covered by a Z neighbor of
an unmatched child. -/
theorem unmatched_neighbor_demand (hfar : ¬HasFarEdges G 4)
    {i : Fin 6} {a : Fin 2} {z : V} (hz : T.outside z)
    (hu : T.unmatched i a) (hyz : G.Adj (T.Y i a) z) :
    i+3∈T.labels z ∨ (i+2∈T.labels z ∧ i+4∈T.labels z) := by
  have hfarIndices : ∀ d : Fin 6,d=2 ∨ d=3 ∨ d=4 →
      ¬(i=i+d ∨ i=i+d-1 ∨ i=i+d+1) :=
    (by decide : ∀ i d : Fin 6,d=2 ∨ d=3 ∨ d=4 →
      ¬(i=i+d ∨ i=i+d-1 ∨ i=i+d+1)) i
  have hdemand : ∀ d : Fin 6,d=2 ∨ d=3 →
      i+d∈T.labels z ∨ i+d+1∈T.labels z := by
    intro d hd
    obtain ⟨x,hx,y,hy,w,hw⟩ := near_edges G hfar (T.C.adj (i+d)) hyz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
    rcases hx with hx|hx <;> subst x <;> rcases hy with hy|hy <;> subst y
    · exact (hfarIndices d (by tauto) (T.short_walk_to_unmatched hu w hw)).elim
    · exact Or.inl (T.short_walk_to_outside hz w hw)
    · have hlarge : d+1=2 ∨ d+1=3 ∨ d+1=4 := by
        rcases hd with rfl|rfl <;> decide
      have hh := T.short_walk_to_unmatched hu w hw
      exact (hfarIndices (d+1) hlarge (by simpa only [add_assoc] using hh)).elim
    · exact Or.inr (T.short_walk_to_outside hz w hw)
  have h1 := hdemand 2 (Or.inl rfl)
  have h2 := hdemand 3 (Or.inr rfl)
  have h23 := (by decide : ∀ i : Fin 6,i+2+1=i+3) i
  have h34 := (by decide : ∀ i : Fin 6,i+3+1=i+4) i
  rw [h23] at h1
  rw [h34] at h2
  tauto

end TubeFrame

#print axioms tube_frame_exists
#print axioms TubeFrame.cycle_walk_three
#print axioms TubeFrame.outside_edge_cover
#print axioms TubeFrame.unmatched_neighbor_demand
end Erdos934Subcubic
