/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Apache-2.0. The exact statement is proved by the module-compatible provider composition.
-/
module

public import Mathlib.Data.Nat.Prime.Factorial
import FactorialShiftSharp
public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

open Filter

namespace FactorialSignedShift

/-- The power-sized signed shift window has a uniform greatest-prime-factor
lower bound for every coefficient c strictly below 1−θ. -/
theorem uniform_prime {θ c : ℝ} (hθ : 0 ≤ θ) (hc : 0 < c) (hgap : θ + c < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℤ, r ≠ 0 →
      (r.natAbs : ℝ) ≤ (n.factorial : ℝ) ^ θ →
      c * (n : ℝ) * Real.log (n : ℝ) <
        (Nat.maxPrimeFac ((n.factorial : ℤ) + r).natAbs : ℝ) := by
  simpa [FactorialShift.shift, ShiftLedger.ℓ] using
    FactorialShift.factorial_uniform_prime_sharp hθ hc hgap

end FactorialSignedShift

#print axioms FactorialSignedShift.uniform_prime
