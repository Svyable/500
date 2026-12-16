module

public import Solution
public import Mathlib.Combinatorics.SimpleGraph.Finsubgraph
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

public section

open SimpleGraph

/-!
# Erdős Problem #738 — composition

Transport/composition only, no new mathematics and no novelty or priority
claim. The finite Gyárfás–Sumner theorem is `GS.gyarfas_sumner` by Jedrzej
Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner (pinned donor
dependency, Apache-2.0, PALOMAR-2026-12-16-000053). The authors state that
while they provided high-level guidance, all new ideas in their proof are due
to the LLMs they used. The bridge below is the classical de Bruijn–Erdős
compactness passage: the finite theorem gives one uniform colour bound for
every finite induced subgraph, and Mathlib's finite-target homomorphism
compactness (`SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom`) turns
those colourings into a colouring of the whole graph.
-/

/-- Finite-to-infinite bridge: the finite Gyárfás–Sumner interface (donor
signature verbatim as hypothesis) implies the exact Formal Conjectures
statement of Erdős #738. -/
theorem erdos738_bridge
    (finiteGS : ∀ {W : Type} [Finite W] (T : SimpleGraph W), T.IsTree →
      ∀ k : ℕ, 0 < k →
      ∃ c : ℕ, ∀ {V : Type} [Finite V] (G : SimpleGraph V),
        G.cliqueNum ≤ k → ¬ Nonempty (T ↪g G) → G.Colorable c) :
    ∀ {V : Type} (G : SimpleGraph V), G.chromaticNumber = ⊤ → G.CliqueFree 3 →
      ∀ {W : Type} [Fintype W] (T : SimpleGraph W), T.IsTree → T.IsIndContained G := by
  classical
  intro V G hchrom hfree W _ T ht
  by_contra hnot
  obtain ⟨c, hc⟩ := finiteGS T ht 2 (by decide)
  have hcolor : G.Colorable c := by
    apply SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom
    intro H hH
    letI : Finite H.verts := hH
    have hfree' : (G.induce H.verts).CliqueFree 3 :=
      hfree.comap (SimpleGraph.Embedding.induce H.verts).isContained
    have hclique : (G.induce H.verts).cliqueNum ≤ 2 := by
      by_contra! h
      obtain ⟨s, hs⟩ := (G.induce H.verts).exists_isNClique_cliqueNum
      exact (hfree'.mono (show 3 ≤ (G.induce H.verts).cliqueNum by omega)) s hs
    let f := Classical.choice (hc (G.induce H.verts) hclique (fun ⟨e⟩ =>
      hnot ((SimpleGraph.Embedding.induce H.verts).comp e).isIndContained))
    exact f.comp ⟨id, fun h => H.adj_sub h⟩
  have h := hcolor.chromaticNumber_le
  simp [hchrom] at h

/-- Erdős Problem #738, exact Formal Conjectures statement, composed from
the donor finite theorem and the compactness bridge. -/
theorem Erdos738.erdos_738 : ∀ {V : Type} (G : SimpleGraph V),
    G.chromaticNumber = ⊤ → G.CliqueFree 3 →
    ∀ {W : Type} [Fintype W] (T : SimpleGraph W), T.IsTree → T.IsIndContained G :=
  erdos738_bridge @GS.gyarfas_sumner

/-! ## Controls

Positive/boundary: a finite graph never has infinite chromatic number, and
the empty graph is `0`-colourable. Falsifier: uniformity of the colour bound
is load-bearing — complete graphs are each finitely colourable, but no single
`c` colours all of them, so a per-subgraph bound cannot replace the uniform
bound supplied by the finite Gyárfás–Sumner theorem. -/
theorem chromaticNumber_ne_top_of_finite {V : Type} [Fintype V] (G : SimpleGraph V) :
    G.chromaticNumber ≠ ⊤ := by
  have h := (colorable_of_fintype G).chromaticNumber_le
  exact fun htop => by simp [htop] at h

theorem colorable_zero_empty : (⊥ : SimpleGraph Empty).Colorable 0 :=
  ⟨Coloring.ofIsEmpty⟩

theorem no_uniform_color_bound_complete :
    ¬ ∃ c : ℕ, ∀ n : ℕ, (completeGraph (Fin n)).Colorable c := by
  rintro ⟨c, hc⟩
  obtain ⟨C⟩ := hc (c + 1)
  have hinj : Function.Injective C := by
    intro a b hab
    by_contra hne
    exact C.valid (show (completeGraph (Fin (c + 1))).Adj a b from hne) hab
  have hcard := Fintype.card_le_of_injective C hinj
  simp at hcard

