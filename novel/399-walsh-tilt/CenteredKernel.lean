import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# A signed factorization of the centered ternary distance kernel

This file concerns the distance-tilt expansion in Girardi, Della Fiore, Lami
and Dalai, *Trifferent codes have exponential growth strictly below 3/2*,
DOI 10.5281/zenodo.25136973, Section 2. The three nonconstant rows are
restrictions of the nontrivial binary characters to the three letters.

The proved bound is local. It does not certify the preprint or a new rate.
-/

namespace TrifferenceTilt

/-- Restricted Walsh characters on the three nonzero binary vectors. -/
def walsh (j : Fin 3) (x : Fin 3) : ℝ := if j = x then 1 else -1

theorem abs_walsh (j x : Fin 3) : |walsh j x| = 1 := by
  unfold walsh
  split <;> norm_num

theorem entry (a : ℝ) (x y : Fin 3) :
    (if x = y then 1 else a) =
      (1 + 3*a)/4 - ((a - 1)/4) *
        (walsh 0 x * walsh 0 y + walsh 1 x * walsh 1 y + walsh 2 x * walsh 2 y) := by
  fin_cases x <;> fin_cases y <;> norm_num [walsh, Fin.ext_iff] <;> ring

theorem centered_coefficient_cost {a : ℝ} (ha : 1 ≤ a) :
    ((|(1+3*a)/4| + 3*|(a-1)/4|)^2)/a ≤ a^2 := by
  have hpos : 0 < a := by linarith
  rw [abs_of_nonneg (by positivity : 0 ≤ (1+3*a)/4),
      abs_of_nonneg (by linarith : 0 ≤ (a-1)/4), div_le_iff₀ hpos]
  have hf : 0 ≤ (a-1)^2 * (4*a-1) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith only [hf]

/-- Rational exponent margins for the proposed retuning, using
`log (27/16) ≥ 22/43` and the preprint's upper slope `a < 0.242`.
These inequalities alone do not prove the asymptotic bound. -/
theorem retuning_margins :
    let L : ℚ := 530
    let t : ℚ := 23 / 20000000
    let delta : ℚ := 1 / 10^9
    let beta : ℚ := 22 / 43
    let u := 2*L*t
    let v := 4*L*t
    let w := 2*t + v/2 + v^2/8
    delta < t/2 ∧ u < 1/2 ∧ w < 1/2 ∧
    3*delta < ((1/4 - 242/1000 - u/8)*L - (2 + 21/10))*t ∧
    2*delta < 2*beta*t/L - t^2 - t^4/2 ∧
    2*delta < beta*t - v^2/16 - w^2/8 := by
  norm_num

end TrifferenceTilt

#print axioms TrifferenceTilt.abs_walsh
#print axioms TrifferenceTilt.entry
#print axioms TrifferenceTilt.centered_coefficient_cost

#print axioms TrifferenceTilt.retuning_margins
