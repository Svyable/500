/-
Copyright 2026 The Formal Conjectures Authors (the threshold definitions).
Copyright 2026 Sven Hardy Benson (new bound).
SPDX-License-Identifier: Apache-2.0
The threshold definitions are from FormalConjectures/ErdosProblems/539.lean.
-/
module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

open scoped Finset

namespace Erdos539

/-- The Formal Conjectures definition, with nonnegative integers and literal natural-number division. -/
def IsCofactorLowerBound (n m : ℕ) : Prop := ∀ A : Finset ℕ, #A = n →
  m ≤ #((A ×ˢ A).image fun (a, b) ↦ a / a.gcd b)

/-- The same cofactor threshold as Formal Conjectures, including zero. -/
noncomputable def cofactorThreshold (n : ℕ) : ℕ :=
  sSup {m | IsCofactorLowerBound n m}

end Erdos539

namespace Erdos539Sharp
noncomputable def BigS : ℝ := (12000000:ℝ)^8

-- Comparator statement only. Never imported by the solution.
theorem erdos539_sqrtlog_lower_nine :
    ∀ n : ℕ, Real.exp (BigS+1) ≤ (n:ℝ) →
      Real.sqrt (n:ℝ)*Real.exp ((1/9:ℝ)*Real.sqrt (Real.log (n:ℝ)))≤
        (Erdos539.cofactorThreshold n:ℝ) := by
  sorry
end Erdos539Sharp
