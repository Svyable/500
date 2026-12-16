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

/-! ## Controls

Positive/boundary: a finite graph never has infinite chromatic number, and the
empty graph is `0`-colorable. Falsifier: uniformity of the color bound is
load-bearing — complete graphs are each finitely colorable, but no single `c`
colors all of them, so a per-subgraph bound cannot replace the uniform bound
supplied by the finite Gyárfás–Sumner interface above. -/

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

#print axioms chromaticNumber_ne_top_of_finite
#print axioms colorable_zero_empty
#print axioms no_uniform_color_bound_complete
