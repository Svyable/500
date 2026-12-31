/-
Independent adapter for statement comparison only. The bound is Adam McKenna's;
the geometric lemma is due to Balister et al., formalized by Gabriel Dahia.
-/
module

public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.List.OfFn

/-! A common, literal FC-style finite directed Ramsey statement. -/

@[expose] public section

namespace Ramsey112Bridge

/-- FC's list form, allowing loops and both arcs of an unordered vertex pair.
Independence and tournament order only inspect distinct vertices. -/
def property (n m N : ℕ) : Prop :=
  ∀ G : Digraph (Fin N),
    (∃ s : Finset (Fin N), s.card = n ∧
      G.toSimpleGraphInclusive.IsIndepSet (s : Set (Fin N))) ∨
    (∃ l : List (Fin N), l.length = m ∧ l.Nodup ∧ l.Pairwise G.Adj)

/-- The common directed Ramsey number. -/
noncomputable def ramsey (n m : ℕ) : ℕ := sInf {N | property n m N}

end Ramsey112Bridge
