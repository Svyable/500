import Mathlib.Combinatorics.SimpleGraph.Finsubgraph
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

open SimpleGraph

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
      hfree.comap (Embedding.induce H.verts).isContained
    have hclique : (G.induce H.verts).cliqueNum ≤ 2 := by
      by_contra! h
      obtain ⟨s, hs⟩ := (G.induce H.verts).exists_isNClique_cliqueNum
      exact (hfree'.mono (show 3 ≤ (G.induce H.verts).cliqueNum by omega)) s hs
    let f := Classical.choice (hc (G.induce H.verts) hclique (fun ⟨e⟩ =>
      hnot ((Embedding.induce H.verts).comp e).isIndContained))
    exact f.comp ⟨id, fun h => H.adj_sub h⟩
  have h := hcolor.chromaticNumber_le
  simp [hchrom] at h
#print axioms erdos738_bridge
