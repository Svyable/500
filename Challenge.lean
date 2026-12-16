/-
Copyright 2026 Sven Hardy Benson.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.PrimeFin

/-!
# Six integer tiles defeat the ω(m) Helly bound at a prescribed least period

A finite set `A ⊆ ℤ` tiles with `C ⊆ ℤ` if every integer is `a + c` in exactly
one way (`Tiles`). `Fundamental C P` says the periods of `C` are exactly `Pℤ`
with `P > 0`, so `P` is the least period of `C`.

`counterexample`: there are six distinct tiles of size `m = 3990`, with
`ω(3990) = 5`, such that every subfamily of at most five shares a complement
of least period `3990 · 3991`, but the six do not. So the Helly number for
this property at `m = 3990` is at least 6.

This is not a resolution of the Coven–Meyerowitz T2 conjecture: all six tiles
also tile with `3990ℤ`, so they share an ordinary complement. Only the
prescribed least period fails.

These are statement fixtures for the comparator; the proof is in `Solution`,
which does not import this file.
-/

namespace Atlas426.Newman

/-- Every integer has a unique tile point, which also determines its complement point. -/
def Tiles (A : Finset ℤ) (C : Set ℤ) : Prop :=
  ∀ t : ℤ, ∃! a : ℤ, a ∈ A ∧ t - a ∈ C

/-- An exact positive generator of the group of periods. -/
def Fundamental (C : Set ℤ) (P : ℤ) : Prop :=
  0 < P ∧ ∀ t : ℤ, (∀ x : ℤ, x + t ∈ C ↔ x ∈ C) ↔ P ∣ t

namespace Grid

/-- The family has one common complement of least period `3990 · 3991`. -/
def Works (S : Finset (Finset ℤ)) : Prop :=
  ∃ C, (∀ A ∈ S, Tiles A C) ∧ Fundamental C (3990 * (3990 + 1))

/-- Every subfamily of at most ω(3990) tiles works, but the family does not. -/
theorem counterexample :
    ∃ S : Finset (Finset ℤ), S.card = 6 ∧ (∀ A ∈ S, A.card = 3990) ∧
      (∀ T ⊆ S, T.card ≤ (3990 : ℕ).primeFactors.card → Works T) ∧ ¬ Works S := by
  sorry

end Grid

end Atlas426.Newman
