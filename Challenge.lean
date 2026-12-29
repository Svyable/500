/- Copyright 2026 Sven Hardy Benson. AI-assisted. SPDX-License-Identifier: Apache-2.0
Comparator question only. -/
module
public import Mathlib.Data.Finset.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
@[expose] public section
namespace Orthant
noncomputable section
open scoped Classical

def positiveParts {ι : Type} (F : Finset (ι → ℝ)) : Finset (ι → ℝ) :=
  (F ×ˢ F).image fun p i => max (p.1 i - p.2 i) 0

def sharpOrder (d : ℕ) (a : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    (∀ F : Finset (Fin d → ℝ), F.Nonempty →
      c * (F.card : ℝ)^a ≤ ((positiveParts F).card : ℝ)) ∧
    (∀ n : ℕ, 0 < n → ∃ F : Finset (Fin d → ℝ), F.card = n ∧
      (∀ x∈F, ∀ i, ∃ z : ℤ, x i = z) ∧
      ((positiveParts F).card : ℝ) ≤ C * (n : ℝ)^a)

def recursion (r : ℕ → ℝ) : Prop :=
  r 1 = 1 ∧ ∀ d : ℕ, 1 < d →
    IsLeast {x : ℝ | ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ p + q = d ∧
      x = (r p + r q)/(1 + r p + r q)} (r d)

theorem critical_oscillation :
    (∃ r : ℕ → ℝ, recursion r ∧ (∀ d : ℕ, 0 < d → sharpOrder d (r d)) ∧
      (∀ k d : ℕ, 2^k ≤ d → d ≤ 2*2^k →
        3*(2:ℝ)^k-d ≤ 8*((2:ℝ)^k)^2 * (r d - 1/2) ∧
        8*((2:ℝ)^k)^2 * (r d - 1/2) ≤ 3*2^k-d+2*((k:ℝ)+1)) ∧
      ∀ d : ℕ, 0 < d →
        (∀ F : Finset (Fin d → ℝ), F.Nonempty →
          r d * Real.log F.card - (d*Real.log 2 +
            8*Real.log (16*((Nat.log 2 F.card + 1 : ℕ):ℝ))*Real.log (2*(d:ℝ)))
          ≤ Real.log (positiveParts F).card) ∧
        (∀ n : ℕ, 0 < n → ∃ F : Finset (Fin d → ℝ), F.card = n ∧
          (∀ x∈F, ∀ i, ∃ z : ℤ, x i = z) ∧
          9*((positiveParts F).card:ℝ) ≤ 45^d*(n:ℝ)^(r d))) ∧
    ∀ k d e : ℕ, 32 ≤ k → d = 2^k → e = 3*2^k →
      (∃ F : Finset (Fin d → ℝ), F.card = 2^(512*d^2) ∧
        (∀ x∈F, ∀ i, ∃ z : ℤ, x i = z) ∧
        Real.log (positiveParts F).card ≤ (256*(d:ℝ)^2+135*d)*Real.log 2) ∧
      (∀ F : Finset (Fin e → ℝ), F.card = 2^(512*e^2) →
        (256*(e:ℝ)^2+142*e)*Real.log 2 ≤ Real.log (positiveParts F).card) := by
  sorry
end
end Orthant
