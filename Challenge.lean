/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Apache-2.0. The mathematical statement uses only Mathlib.
-/
module

public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

open Filter

namespace FactorialSignedShift

theorem common_cutoff {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ θ c : ℝ, 0 ≤ θ → 0 < c → θ+c ≤ 1-ε →
      ∀ r : ℤ, r ≠ 0 → (r.natAbs : ℝ) ≤ (n.factorial : ℝ)^θ →
      c * (n : ℝ) * Real.log (n : ℝ) <
        (Nat.maxPrimeFac ((n.factorial : ℤ) + r).natAbs : ℝ) := by sorry
end FactorialSignedShift
