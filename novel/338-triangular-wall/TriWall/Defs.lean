import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Erdős 338, triangular variant: definitions

The four definitions below are copied verbatim from
`FormalConjectures/ErdosProblems/338.lean` in google-deepmind/formal-conjectures
(the `Erdos338` namespace), so the theorems in this project are about the exact
objects that `erdos_338.variants.triangular` names.
-/

open Filter

namespace Erdos338

/-- FC: `A` is an (asymptotic) additive basis of order `h`. -/
def HasOrder (A : Set ℕ) (h : ℕ) : Prop :=
  ∀ᶠ m in atTop, ∃ S : Multiset ℕ, (∀ x ∈ S, x ∈ A) ∧ S.card ≤ h ∧ S.sum = m

/-- FC: every large `m` is a sum of at most `t` *distinct* elements of `A`. -/
def HasRestrictedOrder (A : Set ℕ) (t : ℕ) : Prop :=
  ∀ᶠ m in atTop, ∃ S : Finset ℕ, (∀ x ∈ S, x ∈ A) ∧ S.card ≤ t ∧ ∑ x ∈ S, x = m

/-- FC: the order of a basis. -/
noncomputable def basisOrder (A : Set ℕ) : ℕ∞ := ⨅ (h : ℕ) (_ : HasOrder A h), (h : ℕ∞)

/-- FC: the restricted order. -/
noncomputable def restrictedOrder (A : Set ℕ) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : HasRestrictedOrder A t), (t : ℕ∞)

/-- The triangular numbers, exactly as written in `erdos_338.variants.triangular`. -/
def Tri : Set ℕ := Set.range fun k : ℕ ↦ k * (k + 1) / 2

end Erdos338
