import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Interval.Finset.Nat

namespace PendantGraph
open SimpleGraph

abbrev Label (m : ℕ) := Fin (m+1)

def delta {m : ℕ} (e : Sym2 (Label m)) : ℕ :=
  e.lift ⟨fun x y => Int.natAbs ((x.val : ℤ) - y.val),
    fun x y => by
      show ((x.val : ℤ) - y.val).natAbs = ((y.val : ℤ) - x.val).natAbs
      rw [← Int.natAbs_neg, neg_sub]⟩

/-- The host vertices are their labels. The identity is a graceful labeling. -/
def Graceful {m : ℕ} (H : SimpleGraph (Label m)) : Prop := by
  classical
  exact H.IsTree ∧ H.edgeFinset.card = m ∧ H.edgeFinset.image delta = Finset.Icc 1 m

variable {V : Type} {m n : ℕ}

/-- Every vertex after the hub has a neighbor earlier in the order. -/
def Earlier (G : SimpleGraph V) (s : Label n ≃ V) : Prop :=
  ∀ i : Fin n, ∃ k : Label n, k < i.succ ∧ G.Adj (s i.succ) (s k)

/-- Internal edges indexed by the endpoints farther from the hub. -/
abbrev Far (G : SimpleGraph V) (r : V) := {v : V // v ≠ r ∧ ¬ G.Adj v r}

/-- Exactly one two-edge arm for each vertex at distance at least two.
Every other new edge is a spoke. No old nonhub gains a neighbor. -/
def Shape (G : SimpleGraph V) (r : V) (H : SimpleGraph (Label m)) (j : V ↪ Label m) : Prop :=
  j r = 0 ∧ (∀ v w, G.Adj v w ↔ H.Adj (j v) (j w)) ∧
  ∃ tip mid : Far G r ↪ Label m,
    (∀ i, tip i ∉ Set.range j ∧ mid i ∉ Set.range j ∧
      H.Adj (tip i) (mid i) ∧ H.Adj (mid i) 0 ∧ ¬ H.Adj (tip i) 0) ∧
    (∀ x, x ∉ Set.range j → ∀ y, H.Adj x y →
      y = 0 ∨ ∃ i, (x = tip i ∧ y = mid i) ∨ (x = mid i ∧ y = tip i)) ∧
    (∀ x, x ∉ Set.range j → ¬ H.Adj x 0 → ∃ i, x = tip i)

/-- Orient each edge towards zero by a descending rank.
The weight permutation is its own inverse. -/
def Swaps (H : SimpleGraph (Label m)) : Prop :=
  ∃ u rank : ℕ → ℕ, u 0 = 0 ∧
    (∀ x y, H.Adj x y ↔ (0 < x.val ∧ u x.val = y.val) ∨
      (0 < y.val ∧ u y.val = x.val)) ∧
    (∀ x, 0 < x → x ≤ m → u x ≤ m ∧ rank (u x) < rank x) ∧
    let w := fun x => x - u x + (u x - x)
    ∀ x, 0 < x → x ≤ m → 0 < w x ∧ w x ≤ m ∧ w (w x) = x

end PendantGraph
