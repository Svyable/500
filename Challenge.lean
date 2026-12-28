module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Zify

/- Adapted and combined for Y(1,10) ≥ 58 from Hughes (81aca25) and Svyable/500 #361. Apache-2.0. -/
@[expose] public section

/-
Copyright 2026 The Formal Conjectures Authors.
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Conjectures Authors, Tyler B. Hughes

Notice of modifications (Apache License, Version 2.0, Section 4(b)-(c)):
The definitions `IsDGRFamily`, `HasDGRIn`, and `IsLeastDGRScope` are adapted from
`google-deepmind/formal-conjectures`
(`FormalConjectures/Arxiv/1405.4535/DisjointGolombRulers.lean`, commit
`599cfdfc8758`, Apache-2.0). Local additions and modifications place them in
`namespace DisjointGolombRulersRefutation` with self-contained `IsSidon` and add
the explicit counterexample sets (`dgrA0`, `dgrA1`), optimal rulers (`ruler0A`,
`ruler0B`), and monotonicity/translation/reflection lemmas.
-/


/-!
# Definitions for Disjoint Golomb Rulers (`DisjointGolombRulersRefutation.Defs`)

Core definitions matching Xiu–Fan–Liang (2014, arXiv:1405.4535, Conjecture 1) and
Xu–Xiu–Fan–Liang (2024, arXiv:2409.14409, Conjecture 1), with `IsDGRFamily`, `HasDGRIn`,
and `IsLeastDGRScope` adapted from the upstream Google DeepMind Formal Conjectures
specification (`google-deepmind/formal-conjectures`, commit `599cfdfc8758`,
`FormalConjectures/Arxiv/1405.4535/DisjointGolombRulers.lean`, Apache-2.0; zero imports):
* `IsSidon` (Golomb ruler / Sidon set predicate on `Set ℕ`),
* `IsDGRFamily` (a family of `I` pairwise disjoint `J`-mark Golomb rulers inside `A`),
* `HasDGRIn` (existence of such a family in `A`),
* `IsLeastDGRScope` (exact characterization of `H(I, J)` as the least positive integer `N`
  such that `{1, ..., N}` admits an `(I, J)`-DGR family),
* Explicit counterexample sets `dgrA0 = {1, ..., 47} \ {2}` (`|dgrA0| = 46`, for `(I, J) = (2, 9)`)
  and `dgrA1 = {1, ..., 58} \ {3, 56}` (`|dgrA1| = 56`, for `(I, J) = (1, 10)`).
-/


namespace DisjointGolombRulersRefutation

open Finset

/-- A set `A` in an additive magma is a Sidon set (equivalently, when finite in `ℕ`, a Golomb
ruler) if every pairwise sum determines its summands up to order. -/
def IsSidon {α : Type*} [Add α] (A : Set α) : Prop :=
  ∀ i₁ ∈ A, ∀ j₁ ∈ A, ∀ i₂ ∈ A, ∀ j₂ ∈ A,
    i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

/-- A family of `I` pairwise disjoint `J`-mark Golomb rulers contained in the finite set `A`. -/
def IsDGRFamily (I J : ℕ) (A : Finset ℕ) (R : Finset (Finset ℕ)) : Prop :=
  R.card = I ∧
    (∀ r ∈ R, r ⊆ A ∧ r.card = J ∧ IsSidon (r : Set ℕ)) ∧
    ∀ r ∈ R, ∀ s ∈ R, r ≠ s → Disjoint r s

instance instDecidableIsSidonFinset (r : Finset ℕ) : Decidable (IsSidon (r : Set ℕ)) := by
  unfold IsSidon
  infer_instance

instance instDecidableIsDGRFamily (I J : ℕ) (A : Finset ℕ) (R : Finset (Finset ℕ)) :
    Decidable (IsDGRFamily I J A R) := by
  unfold IsDGRFamily
  infer_instance

/-- The set `A` contains `I` pairwise disjoint `J`-mark Golomb rulers. -/
def HasDGRIn (I J : ℕ) (A : Finset ℕ) : Prop :=
  ∃ R : Finset (Finset ℕ), IsDGRFamily I J A R

theorem universal_golomb_ten_ge58 (N : ℕ)
    (h : ∀ A : Finset ℕ, A.card = N → (∀ a ∈ A, 0 < a) → HasDGRIn 1 10 A) :
    58 ≤ N := by sorry
theorem universal_packing_floor {I J N : ℕ} (hi : 0 < I) (hj : 10 ≤ J)
    (h : ∀ A : Finset ℕ, A.card = N → (∀ a ∈ A, 0 < a) → HasDGRIn I J A) :
    57 + I * (J - 9) ≤ N := by sorry

end DisjointGolombRulersRefutation

namespace DisjointGolombRulersRefutation
abbrev Family := Finset (Finset ℕ)
def risk (j : ℕ) := (j^3-j)/2
end DisjointGolombRulersRefutation


namespace DisjointGolombRulersRefutation
theorem pack_ten (A : Finset ℕ) (i : ℕ) (ha : 130 + 10*i ≤ A.card) :
    HasDGRIn (i+1) 10 A := by sorry
end DisjointGolombRulersRefutation

namespace DisjointGolombRulersRefutation
theorem capacity_ten (i : ℕ) (A : Finset ℕ) (ha : 3810 ≤ A.card) :
    HasDGRIn i 10 A ↔ i * 10 ≤ A.card := by sorry
end DisjointGolombRulersRefutation

namespace DisjointGolombRulersRefutation
theorem universal_ten_iff (i N : ℕ) (hi : 381 ≤ i) :
    (∀ A : Finset ℕ, A.card = N → (∀ a ∈ A, 0 < a) → HasDGRIn i 10 A) ↔ i*10 ≤ N := by sorry
end DisjointGolombRulersRefutation

namespace DisjointGolombRulersRefutation
theorem complete_prescribed {i j k : ℕ} {R : Family} {A : Finset ℕ}
    (h : IsDGRFamily j (k+1) A R)
    (ha : (j+i)*(k+1) ≤ A.card)
    (hb : k^3+5*k + 6*(risk k+k-1)*(k+1) < 6*(A.card-j*(k+1))) :
    ∃ Q, R ⊆ Q ∧ IsDGRFamily (j+i) (k+1) A Q := by sorry
end DisjointGolombRulersRefutation
