import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card

/-!
# One-edge component fusion for cut polynomial semantics

In a forest, every added subgraph edge connects two previously disconnected
components. This generic SimpleGraph companion identifies exactly which
reachability classes merge, and proves that the joined component has size
equal to the sum of its two former sizes. The statement is useful for the
keep-edge step of a rooted cut polynomial, independently of the particular
Li counterexample or the Stanley cut-twins construction.

This module is the graph-semantic primitive, not yet the full proof of the
rooted dynamic program, mask enumeration, or chromatic symmetric function.

On disjoint rooted forests A and B joined by one root edge, put
`R_A(z) = ∑_F (-1)^|F| z^(root size) ∏_(finished C) p_|C|`, where F is
an arbitrary selected edge subset. Let D linearly replace `z^k` by `p_k`.
Every subset of the joined forest splits uniquely into two old subsets and
one bridge bit. The cut case has weight `R_A * D(R_B)`. The keep case has
weight `-R_A * R_B` by the component fusion and untouched-class statements
below. Thus `R_join = R_A * D(R_B) - R_A * R_B`; applying D closes the root.
The enumeration-to-polynomial theorem remains an explicit separate target.
For the mathematical context see Stanley (1995), and Ethan Y. H. Li,
arXiv:2503.09484v2, Section 2. The application to the 31-vertex example is
credited to Cinna Davis and the accepted Lean package to aadrianvv and
contributors. No claim of priority for the underlying graph fact.
-/

namespace CutTwins.EdgeJoin
open SimpleGraph

variable {V : Type*} (G : SimpleGraph V) {u v x y : V}

/-- A new edge is used at most once for a reachability witness, in either
direction. This also applies if the endpoints were already connected. -/
theorem reachable_sup_edge_iff (hne : u ≠ v) :
    (G ⊔ edge u v).Reachable x y ↔
      G.Reachable x y ∨ (G.Reachable x u ∧ G.Reachable v y) ∨
        (G.Reachable x v ∧ G.Reachable u y) := by
  constructor
  · rw [reachable_iff_reflTransGen]
    intro h
    induction h with
    | refl => exact Or.inl .rfl
    | tail _ ha ih =>
      change G.Adj _ _ ∨ (edge u v).Adj _ _ at ha
      rcases ha with ha | he
      · rcases ih with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact Or.inl (h.trans ha.reachable)
        · exact Or.inr (Or.inl ⟨h₁, h₂.trans ha.reachable⟩)
        · exact Or.inr (Or.inr ⟨h₁, h₂.trans ha.reachable⟩)
      · rcases (edge_adj _ _ _ _).mp he with ⟨h | h, _⟩
        · rcases h with ⟨rfl, rfl⟩
          rcases ih with h | ⟨h₁, _⟩ | ⟨h₁, _⟩
          · exact Or.inr (Or.inl ⟨h, .rfl⟩)
          · exact Or.inr (Or.inl ⟨h₁, .rfl⟩)
          · exact Or.inl h₁
        · rcases h with ⟨rfl, rfl⟩
          rcases ih with h | ⟨h₁, _⟩ | ⟨h₁, _⟩
          · exact Or.inr (Or.inr ⟨h, .rfl⟩)
          · exact Or.inl h₁
          · exact Or.inr (Or.inr ⟨h₁, .rfl⟩)
  · intro h
    have huv : (G ⊔ edge u v).Reachable u v :=
      Reachable.mono le_sup_right
        ((edge_adj u v u v).mpr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩).reachable
    rcases h with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Reachable.mono le_sup_left h
    · exact (Reachable.mono le_sup_left h₁).trans (huv.trans (Reachable.mono le_sup_left h₂))
    · exact (Reachable.mono le_sup_left h₁).trans (huv.symm.trans (Reachable.mono le_sup_left h₂))

/-- Components away from both endpoints are unchanged by the new edge. -/
theorem reachable_sup_edge_iff_of_untouched (hne : u ≠ v)
    (hu : ¬ G.Reachable x u) (hv : ¬ G.Reachable x v) :
    (G ⊔ edge u v).Reachable x y ↔ G.Reachable x y := by
  rw [reachable_sup_edge_iff G hne]
  simp [hu, hv]

/-- Finite support of a native reachability class. -/
noncomputable def vertices [Fintype V] [DecidableEq V] (G : SimpleGraph V) (x : V) :
    Finset V := by
  classical
  exact Finset.univ.filter (G.Reachable x)

@[simp]
theorem mem_vertices [Fintype V] [DecidableEq V] :
    y ∈ vertices G x ↔ G.Reachable x y := by
  classical
  simp [vertices]

/-- The finite support is precisely the native connected-component support. -/
theorem coe_vertices_eq_supp [Fintype V] [DecidableEq V] :
    (vertices G x : Set V) = (G.connectedComponentMk x).supp := by
  ext z
  simp only [Finset.mem_coe, mem_vertices, ConnectedComponent.mem_supp_iff,
    ConnectedComponent.eq]
  exact reachable_comm

/-- Components disjoint from both endpoints retain every vertex. -/
theorem vertices_sup_edge_of_untouched [Fintype V] [DecidableEq V] (hne : u ≠ v)
    (hu : ¬ G.Reachable x u) (hv : ¬ G.Reachable x v) :
    vertices (G ⊔ edge u v) x = vertices G x := by
  ext z
  simp only [mem_vertices]
  exact reachable_sup_edge_iff_of_untouched G hne hu hv

/-- Adding the edge replaces the component of its endpoint by the union
of the two original components. -/
theorem vertices_sup_edge [Fintype V] [DecidableEq V] (hne : u ≠ v) :
    vertices (G ⊔ edge u v) u = vertices G u ∪ vertices G v := by
  ext z
  simp only [mem_vertices, Finset.mem_union, reachable_sup_edge_iff G hne]
  constructor
  · rintro (h | ⟨_, h⟩ | ⟨_, h⟩)
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inl h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨.rfl, h⟩)

/-- Different native reachability classes are disjoint. -/
theorem disjoint_vertices [Fintype V] [DecidableEq V] (h : ¬ G.Reachable u v) :
    Disjoint (vertices G u) (vertices G v) := by
  refine Finset.disjoint_left.mpr ?_
  intro z hu hv
  exact h (((mem_vertices G).mp hu).trans ((mem_vertices G).mp hv).symm)

/-- Exact root component size update when a bridge edge is kept. -/
theorem card_vertices_sup_edge [Fintype V] [DecidableEq V] (h : ¬ G.Reachable u v) :
    (vertices (G ⊔ edge u v) u).card = (vertices G u).card + (vertices G v).card := by
  have hne : u ≠ v := by
    rintro rfl
    exact h .rfl
  rw [vertices_sup_edge G hne, Finset.card_union_of_disjoint (disjoint_vertices G h)]

end CutTwins.EdgeJoin
