/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# Erdős Problem 241 — Palomar package Challenge (Green's upper bound)

The definition `Erdos241.f` and the statement of
`Erdos241.erdos_241.variants.upper_bound` below are verbatim from
`google-deepmind/formal-conjectures`,
`FormalConjectures/ErdosProblems/241.lean` (Apache-2.0), retrieved from
FC main on 2026-12-23. The only adaptations are the imports (the FC file
imports `FormalConjecturesUtil`; this standalone challenge imports the
Mathlib modules the statement needs) and the omission of the sibling
statements of the FC file (the open main question, the Bose–Chowla lower
bound, White's variant, and the general-`r` variants), which are out of
scope for this package.

The two placeholders are for Comparator; `Solution.lean` is
sorry-free. Scope: Green's 2001 upper bound
`f(N) ≤ ((7/2)^{1/3} + o(1)) N^{1/3}` only. White's improved constant
(FC `erdos_241.variants.upper_bound_white`) is NOT part of this package
and remains open in this repository. Label: classical formalization,
self-assessed, no human referee, NOT submitted to Palomar.
-/

open Filter Finset
open scoped Asymptotics

namespace Erdos241

/--
Let $f(N)$ be the maximum size of $A\subseteq \{1,\ldots,N\}$ such that the sums $a+b+c$ with
$a,b,c\in A$ are all distinct (aside from the trivial coincidences).

Formalization note: this is generalized to allow for different $r$.
-/
noncomputable def f (N r : ℕ) : ℕ :=
  open scoped Classical in
  letI candidates := (Icc 1 N).powerset.filter (fun A ↦
    ∀ m₁ m₂ : Multiset ℕ,
      m₁.card = r → m₂.card = r →
      (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) →
      m₁.sum = m₂.sum → m₁ = m₂)
  candidates.sup card

/--
Green [Gr01] proved the upper bound $f(N) \leq ((7/2)^{1/3}+o(1))N^{1/3}$
(note that $(7/2)^{1/3}\approx 1.519$).
-/
theorem erdos_241.variants.upper_bound :
    ∃ ε : ℕ → ℝ, ε =o[atTop] (fun _ ↦ (1 : ℝ)) ∧
    ∀ᶠ N in atTop, (f N 3 : ℝ) ≤ ((7 / 2 : ℝ) ^ ((1 : ℝ) / 3) + ε N) * (N : ℝ) ^ ((1 : ℝ) / 3) := by
  sorry

theorem green_blocks {δ : ℝ} (hd : 0 < δ) :
    ∃ K : ℕ, ∀ {ι : Type} (s : Finset ι) (n m : ι → ℕ),
      (∀ i ∈ s, K ≤ n i) → (∀ i ∈ s, m i ≤ f (n i) 3) →
      ∑ i ∈ s, (m i : ℝ)^3 ≤ (7/2 + δ) * ∑ i ∈ s, (n i : ℝ) := by sorry

end Erdos241



namespace Erdos241
theorem weighted_green_blocks {ε : ℝ} (he : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {ι : Type} (s : Finset ι) (n m : ι → ℕ) (w : ι → ℝ),
      (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, m i ≤ f (n i) 3) →
      L * ∑ i ∈ s, w i ≤ ∑ i ∈ s, w i*n i →
      ∑ i ∈ s, w i*(m i:ℝ)^3 ≤ (7/2+ε)*∑ i ∈ s, w i*n i := by sorry
end Erdos241
