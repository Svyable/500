/-
Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Native soundness of local residual-degree-two cross-domain pruning.
-/
import AdjacentRoot

namespace Erdos934Subcubic
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- In girth at least six, distinct vertices have at most one common
neighbor. No assumption of cubicity or coordinate order is used. -/
theorem common_neighbor_unique_g6 (hg : GirthSix G) {u v a b : V}
    (huv : u≠v) (hua : G.Adj u a) (hav : G.Adj a v)
    (hub : G.Adj u b) (hbv : G.Adj b v) : a=b := by
  let p : G.Walk u v := .cons hua (.cons hav .nil)
  let q : G.Walk u v := .cons hub (.cons hbv .nil)
  have hp : p.IsPath := by simp [p,Walk.isPath_def,hua.ne,hav.ne,huv]
  have hq : q.IsPath := by simp [q,Walk.isPath_def,hub.ne,hbv.ne,huv]
  have heq := short_paths_unique_g6 G hg hp hq (by simp [p,q])
  have hs := congrArg Walk.support heq
  simpa [p,q] using hs

/-- Two distinct blank rows that both serve a fixed positive vertex
cannot overlap at any other positive vertex. This is the local
necessary test used in the finalized-positive PP enumeration. -/
theorem cross_rows_intersection_singleton_g6 (hg : GirthSix G)
    (P : Finset V) {u a b : V} (hab : a≠b)
    (hu : u∈P) (hua : G.Adj u a) (hub : G.Adj u b) :
    (G.neighborFinset a ∩ P) ∩ (G.neighborFinset b ∩ P) = {u} := by
  ext v
  simp only [mem_inter,mem_singleton,mem_neighborFinset]
  constructor
  · rintro ⟨⟨hav,hv⟩,hbv,_⟩
    by_contra h
    exact hab (common_neighbor_unique_g6 G hg h hav.symm hua.symm hbv.symm hub.symm)
  · rintro rfl
    exact ⟨⟨hua.symm,hu⟩,hub.symm,hu⟩

#print axioms common_neighbor_unique_g6
#print axioms cross_rows_intersection_singleton_g6
end Erdos934Subcubic
