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

/-- An explicit eventual upper bound, not a resolution of the multiplicative-order problem. -/
theorem upper_76478_explicit (n : ℕ) (hn : ⌈Real.exp 25000000000000⌉₊ ≤ n) :
    (cofactorThreshold n : ℝ) ≤ Real.sqrt n * Real.exp ((76478/100000:ℝ)*Real.sqrt (Real.log n)) := by
  sorry

theorem upper_band (n s : ℕ) (hn : ⌈Real.exp 25000000000000⌉₊ ≤ n)
    (hl : 208/100 * (2:ℝ)^s ≤ Real.sqrt (Real.log n))
    (hh : Real.sqrt (Real.log n) < 4 * (2:ℝ)^s) :
    (cofactorThreshold n : ℝ) ≤ Real.sqrt n * Real.exp ((75999/100000:ℝ)*Real.sqrt (Real.log n)) := by
  sorry

theorem upper_center (n s : ℕ) (hn : ⌈Real.exp 25000000000000⌉₊ ≤ n)
    (hl : 278/100 * (2:ℝ)^s ≤ Real.sqrt (Real.log n))
    (hh : Real.sqrt (Real.log n) < 3 * (2:ℝ)^s) :
    (cofactorThreshold n : ℝ) ≤ Real.sqrt n * Real.exp ((722/1000:ℝ)*Real.sqrt (Real.log n)) := by
  sorry


/-- A whole interval [m,m²] lies in the wider band. A nested interval
[m,2m] has the smaller constant. -/
theorem recurring (B : ℕ) : ∃ m : ℕ, B < m ∧
    (∀ n : ℕ, m ≤ n → n ≤ m^2 →
      (cofactorThreshold n : ℝ) ≤ Real.sqrt n * Real.exp ((75999/100000:ℝ)*Real.sqrt (Real.log n))) ∧
    (∀ n : ℕ, m ≤ n → n ≤ 2*m →
      (cofactorThreshold n : ℝ) ≤ Real.sqrt n * Real.exp ((722/1000:ℝ)*Real.sqrt (Real.log n))) := by sorry

end Erdos539

open Filter
open scoped Topology
namespace Erdos539
noncomputable def upperConstant : ℝ := 3/8 * Real.sqrt (2 * Real.log 8)
noncomputable def centralConstant : ℝ := Real.sqrt (Real.log 8)/2
noncomputable def residual (n : ℕ) :=
  (Real.log (Erdos539.cofactorThreshold n : ℝ) - Real.log n/2) / Real.sqrt (Real.log n)


end Erdos539
namespace Erdos539
def MiddleEstimate : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ s : ℕ,
    4 * (2:ℝ)^s ≤ Real.sqrt (Real.log n) →
    Real.sqrt (Real.log n) ≤ 4.16 * (2:ℝ)^s →
    Real.log (cofactorThreshold n : ℝ) ≤
      Real.log n/2 + (Real.log 8/2 * (1.5 * (2:ℝ)^s) + Real.log n/(12*(2:ℝ)^s)) +
        Real.log (Real.sqrt (Real.log n)) + 6

end Erdos539
namespace Erdos539
def ThreeStrip (m q : ℝ) : Prop :=
  ∃ a b c x y z k l p : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ k ∧ 0 ≤ l ∧
    2*a ≤ 3*x ∧ 2*b ≤ 3*y ∧ 2*c ≤ 3*z ∧
    y+z ≤ p ∧ b+k ≤ p ∧ c+k ≤ p ∧
    x+p ≤ q ∧ a+l ≤ q ∧ b+c+k+l ≤ q ∧ m ≤ a+b+c+k+l

end Erdos539


namespace Erdos539
theorem sharp_three_strip :
    ThreeStrip 47 26 ∧ ∀ m q : ℝ, ThreeStrip m q → 26*m ≤ 47*q := by sorry
end Erdos539

namespace Erdos539
theorem long_blocks (B : ℕ) :
    ∃ m : ℕ, B < m ∧ ∀ n : ℕ, m ≤ n → n^100 ≤ m^369 →
      residual n < 759999/1000000 := by sorry
end Erdos539

namespace Erdos539
theorem middle_suffices (h : MiddleEstimate) :
    ∀ᶠ n in atTop, residual n < 759999/1000000 := by sorry
end Erdos539

namespace Erdos539
theorem quadratic_lower (n : ℕ) :
    2 * (n-1) ≤ cofactorThreshold n * (cofactorThreshold n - 1) := by sorry
end Erdos539

namespace Erdos539
theorem log_order :
    Tendsto (fun n : ℕ => Real.log (cofactorThreshold n : ℝ) / Real.log n)
      atTop (𝓝 (1/2:ℝ)) := by sorry
end Erdos539

namespace Erdos539
theorem sharp_global (n : ℕ) (hn : 40000 ≤ Real.log n) :
    Real.log (Erdos539.cofactorThreshold n : ℝ) ≤
    Real.log n/2 + upperConstant * Real.sqrt (Real.log n) + Real.log (Real.sqrt (Real.log n)) + 6 := by sorry
end Erdos539

namespace Erdos539
theorem global_decimal : ∀ᶠ n in atTop, residual n < 76475025/100000000 := by sorry
end Erdos539

namespace Erdos539
theorem central_blocks {c : ℝ} (hc : centralConstant < c) (B : ℕ) :
    ∃ m : ℕ, B < m ∧ ∀ n : ℕ, m ≤ n → n ≤ 2*m → residual n < c := by sorry
end Erdos539

namespace Erdos539
theorem residual_bounds :
    0 ≤ liminf residual atTop ∧ liminf residual atTop ≤ centralConstant ∧
    liminf residual atTop ≤ limsup residual atTop ∧ limsup residual atTop ≤ upperConstant := by sorry
end Erdos539
