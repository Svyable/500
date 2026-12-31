import EdgeJoin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Finite signed join of rooted cut-state enumerations

A state is an arbitrary index carrying its root component size and the
already accumulated signed weight of its closed components. The two
independent finite state enumerations and one bridge bit describe a cut or
keep decision. This is a local polynomial recurrence in any commutative
ring, intended to be instantiated in the elementary-coordinate polynomial
ring with `p k` the k-th power sum.

The graph-semantic variant checks the actual root sizes using `EdgeJoin`.
It does not assert that a supplied state enumeration is itself the full
edge-subset enumeration of a given tree, nor identify the final sum with
the chromatic symmetric function; those are separate transport lemmas.

Context: Stanley (1995), Li arXiv:2503.09484v2 §2, and the rooted-cut
discussion in the Svyable restricted U-polynomial program. The 31-vertex
counterexample belongs to Cinna Davis; its existing Lean proofs belong to
aadrianvv and the contributing team. No counterexample is re-proved here.
-/

namespace CutTwins.EdgeJoin

open scoped BigOperators
open SimpleGraph

variable {α β R : Type*} [CommRing R]

/-- Root component retained as a power of the auxiliary variable. -/
def rootEvaluation (z : R) (A : Finset α) (size : α → ℕ) (weight : α → R) : R :=
  ∑ a ∈ A, weight a * z ^ size a

/-- Closing the root replaces its size monomial by the supplied power sum. -/
def closedEvaluation (p : ℕ → R) (A : Finset α) (size : α → ℕ)
    (weight : α → R) : R :=
  ∑ a ∈ A, weight a * p (size a)

/-- A kept bridge fuses roots and contributes minus one in the edge-subset
power-sum expansion; a cut bridge closes the second root. -/
def bridgeTerm (z : R) (p : ℕ → R) (s t : ℕ) (w₁ w₂ : R) (keep : Bool) : R :=
  if keep then -(w₁ * w₂) * z ^ (s + t)
  else w₁ * w₂ * z ^ s * p t

/-- Each pair of states occurs once for each bridge bit. Multiplicities are
represented by the indexed weights, not by collapsing equal root sizes. -/
def signedJoin (z : R) (p : ℕ → R) (A : Finset α) (B : Finset β)
    (s : α → ℕ) (t : β → ℕ) (w₁ : α → R) (w₂ : β → R) : R :=
  ∑ ab ∈ A ×ˢ B, ∑ keep : Bool, bridgeTerm z p (s ab.1) (t ab.2) (w₁ ab.1) (w₂ ab.2) keep

/-- Exact local factorization of the cut/keep sum, valid over any
commutative ring and including empty enumerations and zero weights. -/
theorem signedJoin_eq (z : R) (p : ℕ → R) (A : Finset α) (B : Finset β)
    (s : α → ℕ) (t : β → ℕ) (w₁ : α → R) (w₂ : β → R) :
    signedJoin z p A B s t w₁ w₂ =
      rootEvaluation z A s w₁ * (closedEvaluation p B t w₂ - rootEvaluation z B t w₂) := by
  classical
  unfold signedJoin rootEvaluation closedEvaluation
  rw [Finset.sum_product, mul_sub, Finset.sum_mul_sum, Finset.sum_mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  simp [Fintype.sum_bool, bridgeTerm, pow_add]
  ring

/-- The graph-semantic version uses the actual native components of a graph
before and after adding the bridge. Separation and pre-join state-size
identities are the interface obligations for a forest cut enumeration. -/
theorem signedJoin_graphWeight_eq {V : Type*} [Fintype V] [DecidableEq V]
    (z : R) (p : ℕ → R) (A : Finset α) (B : Finset β)
    (s : α → ℕ) (t : β → ℕ) (w₁ : α → R) (w₂ : β → R)
    (G : α → β → SimpleGraph V) (u v : V)
    (hsep : ∀ a ∈ A, ∀ b ∈ B, ¬ (G a b).Reachable u v)
    (hleft : ∀ a ∈ A, ∀ b ∈ B, (vertices (G a b) u).card = s a)
    (hright : ∀ a ∈ A, ∀ b ∈ B, (vertices (G a b) v).card = t b) :
    (∑ ab ∈ A ×ˢ B, ∑ keep : Bool,
      if keep then -(w₁ ab.1 * w₂ ab.2) * z ^ (vertices (G ab.1 ab.2 ⊔ edge u v) u).card
      else w₁ ab.1 * w₂ ab.2 * z ^ (vertices (G ab.1 ab.2) u).card *
        p (vertices (G ab.1 ab.2) v).card) =
      rootEvaluation z A s w₁ * (closedEvaluation p B t w₂ - rootEvaluation z B t w₂) := by
  classical
  calc
    _ = signedJoin z p A B s t w₁ w₂ := by
      unfold signedJoin
      apply Finset.sum_congr rfl
      intro ab hab
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      have hc := card_vertices_sup_edge (G ab.1 ab.2) (hsep ab.1 ha ab.2 hb)
      simp only [hc, hleft ab.1 ha ab.2 hb, hright ab.1 ha ab.2 hb, bridgeTerm]
    _ = _ := signedJoin_eq z p A B s t w₁ w₂

end CutTwins.EdgeJoin
