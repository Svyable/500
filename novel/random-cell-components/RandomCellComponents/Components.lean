import RandomCellComponents.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-!
# Clusters are exactly the connected components of the occupied subgraph

`numClusters G O` counts finsets `S` with `IsCluster G O S`.  Here we check this is the usual
count: it equals the number of connected components of the induced subgraph `G[O]`
(`numClusters_eq_card_connectedComponent`).  The bijection sends a component to its vertex set.
-/

open Finset
open scoped Classical

namespace RandomCellComponents

noncomputable section

variable {V : Type*} [Fintype V]

variable (G : SimpleGraph V) (O : Finset V)

/-- The occupied subgraph `G[O]`. -/
abbrev occGraph : SimpleGraph (O : Set V) := G.induce (O : Set V)

/-- Vertex set (in `V`) of a connected component of `G[O]`. -/
def compSupp (c : (occGraph G O).ConnectedComponent) : Finset V :=
  univ.filter fun v => ∃ h : v ∈ O, (occGraph G O).connectedComponentMk ⟨v, h⟩ = c

variable {G O}

lemma mem_compSupp {c : (occGraph G O).ConnectedComponent} {v : V} :
    v ∈ compSupp G O c ↔ ∃ h : v ∈ O, (occGraph G O).connectedComponentMk ⟨v, h⟩ = c := by
  simp [compSupp]

/-- A walk in `G[O]` starting in component `c` lifts to a walk in `G[compSupp c]`. -/
lemma reachable_in_compSupp {c : (occGraph G O).ConnectedComponent} :
    ∀ {x y : (O : Set V)} (_ : (occGraph G O).Walk x y)
      (_ : (occGraph G O).connectedComponentMk x = c),
      ∃ (hx' : (x : V) ∈ compSupp G O c) (hy' : (y : V) ∈ compSupp G O c),
        (G.induce (compSupp G O c : Set V)).Reachable ⟨x, hx'⟩ ⟨y, hy'⟩
  | x, _, .nil, hx => ⟨mem_compSupp.mpr ⟨x.2, hx⟩, mem_compSupp.mpr ⟨x.2, hx⟩, .refl _⟩
  | x, _, .cons (v := z) hadj p, hx => by
      have hz : (occGraph G O).connectedComponentMk z = c := by
        rw [← hx]; exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).symm
      obtain ⟨hz', hy', hr⟩ := reachable_in_compSupp p hz
      have hx' : (x : V) ∈ compSupp G O c := mem_compSupp.mpr ⟨x.2, hx⟩
      refine ⟨hx', hy', SimpleGraph.Reachable.trans ?_ hr⟩
      apply SimpleGraph.Adj.reachable
      simpa using hadj

/-- A walk in `G[O]` from a vertex of a cluster `S` stays in `S`. -/
lemma walk_stays {S : Finset V} (hS : IsCluster G O S) :
    ∀ {x y : (O : Set V)}, (occGraph G O).Walk x y → (x : V) ∈ S → (y : V) ∈ S
  | _, _, .nil, h => h
  | x, _, .cons (v := z) hadj p, h => by
      apply walk_stays hS p
      by_contra hz
      have hzB : (z : V) ∈ boundary G S := by
        simp only [boundary, mem_filter, mem_univ, true_and]
        exact ⟨hz, x, h, by simpa using hadj⟩
      exact Finset.disjoint_left.mp hS.2.2 hzB (Finset.mem_coe.mp z.2)

omit [Fintype V] in
/-- A walk inside `S ⊆ O` maps to a walk in `G[O]`. -/
lemma reachable_occ_of_walk {S : Finset V} (hSO : S ⊆ O) :
    ∀ {x y : (S : Set V)}, (G.induce (S : Set V)).Walk x y →
      (occGraph G O).Reachable ⟨x, hSO (Finset.mem_coe.mp x.2)⟩ ⟨y, hSO (Finset.mem_coe.mp y.2)⟩
  | _, _, .nil => .refl _
  | _, _, .cons hadj p => by
      refine SimpleGraph.Reachable.trans ?_ (reachable_occ_of_walk hSO p)
      apply SimpleGraph.Adj.reachable
      simpa using hadj

lemma isCluster_compSupp (c : (occGraph G O).ConnectedComponent) :
    IsCluster G O (compSupp G O c) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨x, hxc⟩ := c.exists_rep
    have hxc' : (occGraph G O).connectedComponentMk x = c := hxc
    have hx : (x : V) ∈ compSupp G O c := mem_compSupp.mpr ⟨x.2, hxc'⟩
    have : Nonempty (compSupp G O c : Set V) := ⟨⟨x, hx⟩⟩
    refine SimpleGraph.Connected.mk ?_
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    obtain ⟨huO, hu'⟩ := mem_compSupp.mp hu
    obtain ⟨hvO, hv'⟩ := mem_compSupp.mp hv
    have hr : (occGraph G O).Reachable ⟨u, huO⟩ ⟨v, hvO⟩ :=
      SimpleGraph.ConnectedComponent.exact (hu'.trans hv'.symm)
    obtain ⟨p⟩ := hr
    obtain ⟨_, _, h⟩ := reachable_in_compSupp p hu'
    exact h
  · intro v hv
    exact (mem_compSupp.mp hv).1
  · rw [Finset.disjoint_left]
    intro w hwB hwO
    simp only [boundary, mem_filter, mem_univ, true_and] at hwB
    obtain ⟨hwS, v, hvS, hadj⟩ := hwB
    obtain ⟨hvO, hv⟩ := mem_compSupp.mp hvS
    apply hwS
    refine mem_compSupp.mpr ⟨hwO, ?_⟩
    rw [← hv]
    apply SimpleGraph.ConnectedComponent.eq.mpr
    apply SimpleGraph.Adj.reachable
    simpa using hadj.symm

lemma compSupp_injective : Function.Injective (compSupp G O) := by
  intro c d h
  obtain ⟨x, hxc⟩ := c.exists_rep
  have hxc' : (occGraph G O).connectedComponentMk x = c := hxc
  have hx : (x : V) ∈ compSupp G O c := mem_compSupp.mpr ⟨x.2, hxc'⟩
  rw [h] at hx
  obtain ⟨_, hx'⟩ := mem_compSupp.mp hx
  exact hxc'.symm.trans hx'

lemma exists_compSupp_eq {S : Finset V} (hS : IsCluster G O S) :
    ∃ c, compSupp G O c = S := by
  obtain ⟨v, hv⟩ := hS.nonempty
  have hvO : v ∈ O := hS.2.1 hv
  refine ⟨(occGraph G O).connectedComponentMk ⟨v, hvO⟩, ?_⟩
  ext u
  rw [mem_compSupp]
  constructor
  · rintro ⟨huO, hu⟩
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hu.symm
    exact walk_stays hS p hv
  · intro hu
    refine ⟨hS.2.1 hu, ?_⟩
    obtain ⟨p⟩ := hS.1.preconnected ⟨v, by simpa using hv⟩ ⟨u, by simpa using hu⟩
    exact (SimpleGraph.ConnectedComponent.eq.mpr (reachable_occ_of_walk hS.2.1 p)).symm

/-- **Clusters are components.**  The number of occupied clusters equals the number of connected
components of the induced subgraph `G[O]`. -/
theorem numClusters_eq_card_connectedComponent (G : SimpleGraph V) (O : Finset V) :
    numClusters G O = Fintype.card (occGraph G O).ConnectedComponent := by
  have : (univ.filter fun S : Finset V => IsCluster G O S) = univ.image (compSupp G O) := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hS; exact exists_compSupp_eq hS
    · rintro ⟨c, rfl⟩; exact isCluster_compSupp c
  rw [numClusters, this, Finset.card_image_of_injective _ compSupp_injective, card_univ]

end

end RandomCellComponents
