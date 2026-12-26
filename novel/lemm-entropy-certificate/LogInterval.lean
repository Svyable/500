/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Rational brackets for logarithms, using the native Mathlib
finite atanh-series bound. No new analytic expansion is assumed. -/
namespace LemmEntropy
open Finset Real

/-- Partial sum for the logarithm of (1+z)/(1-z). -/
noncomputable def logLower (n : ℕ) (z : ℝ) : ℝ :=
  2 * ∑ i ∈ range n, z ^ (2*i+1) / (2*i+1)

/-- Native Mathlib geometric residual (a deliberately safe bound). -/
noncomputable def logUpper (n : ℕ) (z : ℝ) : ℝ :=
  2 * ((∑ i ∈ range n, z ^ (2*i+1) / (2*i+1)) + z ^ (2*n+1)/(1-z^2))

theorem log_bracket (n : ℕ) (z : ℝ) (h0 : 0≤z) (h1 : z<1) :
    logLower n z ≤ Real.log ((1+z)/(1-z)) ∧
      Real.log ((1+z)/(1-z)) ≤ logUpper n z := by
  have hl := Real.sum_range_le_log_div h0 h1 n
  have hu := Real.log_div_le_sum_range_add h0 h1 n
  constructor
  · unfold logLower
    linarith only [hl]
  · unfold logUpper
    linarith only [hu]

/-- Dyadic range reduction keeps the rational argument small even
for a ratio much larger than two. -/
theorem log_dyadic_bracket (n d : ℕ) (x z : ℝ) (h0 : 0≤z) (h1 : z<1)
    (he : x=(2:ℝ)^d*((1+z)/(1-z))) :
    (d:ℝ)*logLower n (1/3)+logLower n z ≤ Real.log x ∧
      Real.log x ≤ (d:ℝ)*logUpper n (1/3)+logUpper n z := by
  have hb := log_bracket n (1/3) (by norm_num) (by norm_num)
  rw [show (1+(1/3:ℝ))/(1-1/3)=2 by norm_num] at hb
  have hz := log_bracket n z h0 h1
  have hp : 0 < (1+z)/(1-z) := div_pos (by linarith) (by linarith)
  rw [he, Real.log_mul (pow_ne_zero _ (by norm_num : (2:ℝ)≠0)) hp.ne',
    Real.log_pow]
  exact ⟨add_le_add (mul_le_mul_of_nonneg_left hb.1 (Nat.cast_nonneg d)) hz.1,
    add_le_add (mul_le_mul_of_nonneg_left hb.2 (Nat.cast_nonneg d)) hz.2⟩

#print axioms log_bracket
#print axioms log_dyadic_bracket
end LemmEntropy
