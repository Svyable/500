/-
Copyright 2026 The Formal Conjectures Authors (the threshold definitions).
Copyright 2026 Sven Hardy Benson (new bound).
SPDX-License-Identifier: Apache-2.0
The threshold definitions are from FormalConjectures/ErdosProblems/539.lean.
-/
module
public import VariableWidth

@[expose] public section

open scoped Finset

namespace Erdos539

/-- The Formal Conjectures definition, with nonnegative integers and literal natural-number division. -/
def IsCofactorLowerBound (n m : ℕ) : Prop := ∀ A : Finset ℕ, #A = n →
  m ≤ #((A ×ˢ A).image fun (a, b) ↦ a / a.gcd b)

/-- The same cofactor threshold as Formal Conjectures, including zero. -/
noncomputable def cofactorThreshold (n : ℕ) : ℕ :=
  sSup {m | IsCofactorLowerBound n m}

/-- An explicit eventual upper bound, not a resolution of the multiplicative-order problem. -/
theorem upper_76478_explicit (n : ℕ) (hn : ⌈Real.exp 25000000000000⌉₊ ≤ n) :
    (cofactorThreshold n : ℝ) ≤ Real.sqrt n * Real.exp ((76478/100000:ℝ)*Real.sqrt (Real.log n)) := by
  exact Erdos539Upper.erdos539_sqrtlog_upper_76478_cutoff n hn


theorem upper_band (n s : ℕ) (hn : ⌈Real.exp 25000000000000⌉₊ ≤ n)
    (hl : 208/100 * (2:ℝ)^s ≤ Real.sqrt (Real.log n))
    (hh : Real.sqrt (Real.log n) < 4 * (2:ℝ)^s) :
    (cofactorThreshold n : ℝ) ≤ Real.sqrt n * Real.exp ((75999/100000:ℝ)*Real.sqrt (Real.log n)) := by
  have hp : 0 < (2:ℝ)^s := by positivity
  apply Erdos539Upper.upper_at_depth n hn s _ (by linarith) (by linarith)
  intro L t u hu ht he htR
  exact Erdos539Upper.scalar_band hu (by rw [ht, he]; exact hl) (by rw [ht, he]; exact hh) htR

theorem upper_center (n s : ℕ) (hn : ⌈Real.exp 25000000000000⌉₊ ≤ n)
    (hl : 278/100 * (2:ℝ)^s ≤ Real.sqrt (Real.log n))
    (hh : Real.sqrt (Real.log n) < 3 * (2:ℝ)^s) :
    (cofactorThreshold n : ℝ) ≤ Real.sqrt n * Real.exp ((722/1000:ℝ)*Real.sqrt (Real.log n)) := by
  have hp : 0 < (2:ℝ)^s := by positivity
  apply Erdos539Upper.upper_at_depth n hn s _ (by linarith) (by linarith)
  intro L t u hu ht he htR
  exact Erdos539Upper.scalar_center hu (by rw [ht, he]; exact hl) (by rw [ht, he]; exact hh) htR

end Erdos539
#print axioms Erdos539.upper_76478_explicit
#print axioms Erdos539.upper_band
#print axioms Erdos539.upper_center
