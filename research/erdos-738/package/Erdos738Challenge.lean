module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Copy

public section

open SimpleGraph

/-!
# Erdős Problem #738 (Formal Conjectures exact statement)

If `G` is a triangle-free graph with infinite chromatic number, then every
finite tree is an induced subgraph of `G`.

This is the infinite form of the Gyárfás–Sumner conjecture at clique bound 2.
The finite theorem is due to Hodor, Illingworth, Micek and Steiner (Lean
certificate, PALOMAR-2026-12-16-000053); the passage from finite induced
subgraphs to the whole graph is de Bruijn–Erdős compactness. No new
mathematics is claimed here: this package is transport/composition.
-/

theorem Erdos738.erdos_738 : ∀ {V : Type} (G : SimpleGraph V),
    G.chromaticNumber = ⊤ → G.CliqueFree 3 →
    ∀ {W : Type} [Fintype W] (T : SimpleGraph W), T.IsTree → T.IsIndContained G := by
  sorry
