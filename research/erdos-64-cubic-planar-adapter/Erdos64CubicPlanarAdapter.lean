import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Erdős 64 cubic-planar adapter (conditional interface, ours; donor theorem not ours)

Donor: Janis Klaise, Hexagon 2612.03434,
`jklaise/erdos-gyarfas-cubic-planar` pin `1560f08`, Apache-2.0,
Lean/Mathlib v4.36.0. Donor statement (ChallengePlanar.lean, verbatim shape):

  theorem cubic_planar [Fintype V] [Nonempty V] [DecidableRel G.Adj]
      (hreg : G.IsRegularOfDegree 3) (hplanar : IsPlanar G) :
      ∃ (k : ℕ) (v : V) (c : G.Walk v v), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k

where donor `IsPlanar` is their rotation-system/Euler definition
(`Erdos64/Planar/Defs.lean`); topological equivalence is NOT formalized
there or here — scope trap, named exactly.

FC main `64.lean` has the general open Erdős–Gyárfás statement plus
minDegree ≥ 4 / diameter variants only: no cubic-planar variant and no
planarity definition. This file is the adapter composition needs, proved
here, with the donor theorem as an explicit hypothesis (never reproved,
replayed, or claimed):

1. regular-of-degree-3 ⇒ every degree is exactly 3, hence the FC-style
   pointwise min-degree condition `3 ≤ G.degree v` (the minDegree bridge);
2. donor hypothesis + regularity + planarity ⇒ a cycle of length `2^k`,
   `k ≥ 2`, together with that min-degree condition — the exact
   cubic-planar variant shape an FC variant statement would carry;
3. falsifier controls: `Nonempty V` is load-bearing (empty graph is
   vacuously 3-regular with no cycle at all), and regularity is
   load-bearing (single vertex, degree 0, no cycle).

Label: conditional-on-donor-interface transport, donor credit Klaise.
General Erdős–Gyárfás remains open; no novelty ours.
-/

open SimpleGraph

namespace Erdos64CubicPlanarAdapter

variable {V : Type*} {G : SimpleGraph V}

/-- Donor theorem shape, as a hypothesis. `IsPlanar` is a parameter so
this interface is definition-agnostic: instantiating it with the donor's
rotation-system `IsPlanar` at pin `1560f08` is the composition step. -/
def DonorCubicPlanar (IsPlanar : SimpleGraph V → Prop) : Prop :=
  ∀ [Fintype V] [Nonempty V] [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → IsPlanar G →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- Min-degree bridge: 3-regular ⇒ every degree is exactly 3. -/
theorem degree_eq_three_of_regular [Fintype V] [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (v : V) : G.degree v = 3 :=
  hreg v

/-- FC-style pointwise min-degree condition from regularity. -/
theorem three_le_degree_of_regular [Fintype V] [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (v : V) : 3 ≤ G.degree v := by
  rw [degree_eq_three_of_regular hreg v]

/-- Adapter theorem: donor hypothesis + 3-regular + planar ⇒ power-of-two
cycle (`k ≥ 2`) and the min-degree condition, in one package. -/
theorem cubic_planar_variant_of_donor {IsPlanar : SimpleGraph V → Prop}
    [Fintype V] [Nonempty V] [DecidableRel G.Adj]
    (hdonor : DonorCubicPlanar (G := G) IsPlanar)
    (hreg : G.IsRegularOfDegree 3) (hplanar : IsPlanar G) :
    (∃ (k : ℕ) (v : V) (c : G.Walk v v),
      k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k) ∧
    ∀ v : V, 3 ≤ G.degree v :=
  ⟨hdonor hreg hplanar, fun v => three_le_degree_of_regular hreg v⟩

/-- Boundary: the conclusion cycle has length at least 4 (`k ≥ 2` sharp
shape; a 2-cycle cannot occur in a simple graph anyway). -/
theorem length_ge_four_of_donor {IsPlanar : SimpleGraph V → Prop}
    [Fintype V] [Nonempty V] [DecidableRel G.Adj]
    (hdonor : DonorCubicPlanar (G := G) IsPlanar)
    (hreg : G.IsRegularOfDegree 3) (hplanar : IsPlanar G) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ 4 ≤ c.length := by
  obtain ⟨k, v, c, hk, hcyc, hlen⟩ := hdonor hreg hplanar
  refine ⟨v, c, hcyc, ?_⟩
  rw [hlen]
  calc (4 : ℕ) = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk

/-- Falsifier control 1: `Nonempty V` is load-bearing. On `Empty` the
bottom graph is vacuously 3-regular, yet no cycle exists — so the donor
hypothesis cannot even be stated without the nonempty instance. -/
theorem empty_regular_no_cycle :
    (⊥ : SimpleGraph Empty).IsRegularOfDegree 3 ∧
    ¬ ∃ (k : ℕ) (v : Empty) (c : (⊥ : SimpleGraph Empty).Walk v v),
      k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  refine ⟨fun v => v.elim, ?_⟩
  rintro ⟨_, v, _⟩
  exact v.elim

/-- Falsifier control 2: regularity is load-bearing. A single vertex has
degree 0 ≠ 3 and carries no cycle. -/
theorem single_vertex_not_regular_no_cycle :
    ¬ (⊥ : SimpleGraph (Fin 1)).IsRegularOfDegree 3 ∧
    ¬ ∃ (k : ℕ) (v : Fin 1) (c : (⊥ : SimpleGraph (Fin 1)).Walk v v),
      k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  constructor
  · intro hreg
    have h := hreg 0
    simp [SimpleGraph.degree] at h
  · rintro ⟨k, v, c, hk, hcyc, hlen⟩
    -- Any cycle on one vertex has length ≤ 1, but `2^k ≥ 4` for `k ≥ 2`.
    have hle := hcyc.length_le_natCard
    simp at hle
    rw [hlen] at hle
    have h4 : (4 : ℕ) ≤ 2 ^ k := by
      calc (4 : ℕ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega

#print axioms degree_eq_three_of_regular
#print axioms three_le_degree_of_regular
#print axioms cubic_planar_variant_of_donor
#print axioms length_ge_four_of_donor
#print axioms empty_regular_no_cycle
#print axioms single_vertex_not_regular_no_cycle

end Erdos64CubicPlanarAdapter
