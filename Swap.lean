/-
Copyright 2026 Sven Hardy Benson.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Upper

@[expose] public section

/-!
# Exact packings and exchangeable vertices

Each member of a packing may be a clique in either colour. Two vertices
can be exchanged when the same private set tiles exactly after adding
either endpoint. We require this even after a small forbidden set is
specified.
-/

open Finset SimpleGraph

namespace Erdos1015

variable {V : Type} [DecidableEq V]

/-- A partition into monochromatic tiles of order t. -/
def Tiles (G : SimpleGraph V) (t : ℕ) (S : Finset V) : Prop :=
  ∃ P : Finset (Finset V), (P : Set (Finset V)).PairwiseDisjoint id ∧
    (∀ K ∈ P, G.IsNClique t K ∨ Gᶜ.IsNClique t K) ∧ P.biUnion id = S

/-- Every pair from U admits a short exchange in S avoiding any prescribed
set of at most L vertices. -/
def Linked (G : SimpleGraph V) (t L : ℕ) (U S : Finset V) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∀ Z : Finset V, Z.card ≤ L →
    ∃ F ⊆ S, Disjoint F Z ∧ F.card ≤ 2*t-1 ∧
      Tiles G t (insert u F) ∧ Tiles G t (insert v F)

variable {G : SimpleGraph V} {t : ℕ} {A B K : Finset V}

theorem Tiles.empty : Tiles G t ∅ := ⟨∅, by simp, by simp, by simp⟩

theorem Tiles.single (h : G.IsNClique t K ∨ Gᶜ.IsNClique t K) : Tiles G t K := by
  refine ⟨{K}, by simp, ?_, by simp⟩
  intro J hJ
  exact (mem_singleton.mp hJ).symm ▸ h

theorem Tiles.union (h₁ : Tiles G t A) (h₂ : Tiles G t B) (hd : Disjoint A B) :
    Tiles G t (A ∪ B) := by
  obtain ⟨P, hP, hp, rfl⟩ := h₁
  obtain ⟨Q, hQ, hq, rfl⟩ := h₂
  refine ⟨P ∪ Q, ?_, ?_, union_biUnion⟩
  · rw [coe_union]
    refine hP.union hQ fun K hK J hJ _ => ?_
    exact hd.mono (fun x hx => mem_biUnion.mpr ⟨K, hK, hx⟩)
      (fun x hx => mem_biUnion.mpr ⟨J, hJ, hx⟩)
  · intro K hK
    exact (mem_union.mp hK).elim (hp K) (hq K)

end Erdos1015

#print axioms Erdos1015.Tiles.empty
#print axioms Erdos1015.Tiles.single
#print axioms Erdos1015.Tiles.union
