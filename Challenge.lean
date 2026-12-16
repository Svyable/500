/-
Copyright 2026 Sven Hardy Benson.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Order.Bounds.Defs

/-!
# Erdős–Kleitman matching numbers: e(13,4), e(14,4), e(17,4)

`e(n, s)` is the largest size of a family of subsets of an `n`-element set
that contains no `s` pairwise disjoint members (Kleitman 1968; Erdős's
question). The ground set is `Fin n`, a family is a `Finset (Finset (Fin n))`,
and "no `s` pairwise disjoint members" means that no `s`-element subfamily is
pairwise disjoint. The empty set is allowed as a member, as in the literature.

These are statement fixtures for the comparator; the proofs are in `Solution`,
which does not import this file.
-/

namespace Kleitman

/-- `F` has no `s` distinct members that are pairwise disjoint. -/
def NoMatching (n s : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  ∀ M ⊆ F, M.card = s → ¬ (M : Set (Finset (Fin n))).PairwiseDisjoint id

/-- Sizes of families of subsets of `Fin n` with no `s` pairwise disjoint
members. Its greatest element is `e(n, s)`. -/
def matchingFreeSizes (n s : ℕ) : Set ℕ :=
  {k | ∃ F : Finset (Finset (Fin n)), NoMatching n s F ∧ F.card = k}

/-- `e(13, 4) = 7936`. -/
theorem e_13_4 : IsGreatest (matchingFreeSizes 13 4) 7936 := by
  sorry

/-- `e(14, 4) = 15992` (Frankl–Kupavskii, Theorem 1 of arXiv:1701.04107). -/
theorem e_14_4 : IsGreatest (matchingFreeSizes 14 4) 15992 := by
  sorry

/-- `e(17, 4) = 128888`. -/
theorem e_17_4 : IsGreatest (matchingFreeSizes 17 4) 128888 := by
  sorry

end Kleitman
