/-
Copyright 2026 Sven Hardy Benson. AI-assisted.
SPDX-License-Identifier: Apache-2.0
Exact asymptotic-order statement for the logarithmic correction.
-/
import UpperSharp
import Mathlib.Analysis.Asymptotics.Defs
open scoped Asymptotics
open Filter Erdos539
namespace Erdos539Sharp

theorem log_correction_eventually :
    ∀ᶠ n : ℕ in atTop,
      Real.sqrt (Real.log (n:ℝ))/64≤Real.log (cofactorThreshold n:ℝ)-Real.log (n:ℝ)/2 ∧
      Real.log (cofactorThreshold n:ℝ)-Real.log (n:ℝ)/2≤2*Real.sqrt (Real.log (n:ℝ)) := by
  obtain ⟨N,hN⟩ := erdos539_log_scale_sharp
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hn1 : 1≤n := (le_max_right _ _).trans hn
  have hnR : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hnp : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 hnR
  obtain ⟨hl,hu⟩ := hN n ((le_max_left _ _).trans hn)
  have hlp : 0<Real.sqrt (n:ℝ)*Real.exp (Real.sqrt (Real.log (n:ℝ))/64) := by positivity
  have hHp : 0<(cofactorThreshold n:ℝ) := hlp.trans_le hl
  have hll := Real.log_le_log hlp hl
  have hul := Real.log_le_log hHp hu
  rw [Real.log_mul hnp.ne' (Real.exp_pos _).ne',Real.log_sqrt hnR.le,Real.log_exp] at hll hul
  constructor <;> linarith

/-- The logarithm of the correction to sqrt(n) has exact order sqrt(log n).
This does not determine h(n) itself up to constant factors. -/
theorem erdos539_log_correction_isTheta :
    (fun n : ℕ => Real.log (cofactorThreshold n:ℝ)-Real.log (n:ℝ)/2) =Θ[atTop]
      (fun n : ℕ => Real.sqrt (Real.log (n:ℝ))) := by
  constructor
  · apply Asymptotics.IsBigO.of_bound 2
    filter_upwards [log_correction_eventually] with n hn
    have hs := Real.sqrt_nonneg (Real.log (n:ℝ))
    have hf : 0≤Real.log (cofactorThreshold n:ℝ)-Real.log (n:ℝ)/2 := by linarith [hn.1]
    simp only [Real.norm_eq_abs,abs_of_nonneg hf,abs_of_nonneg hs]
    exact hn.2
  · apply Asymptotics.IsBigO.of_bound 64
    filter_upwards [log_correction_eventually] with n hn
    have hs := Real.sqrt_nonneg (Real.log (n:ℝ))
    have hf : 0≤Real.log (cofactorThreshold n:ℝ)-Real.log (n:ℝ)/2 := by linarith [hn.1]
    simp only [Real.norm_eq_abs,abs_of_nonneg hf,abs_of_nonneg hs]
    linarith [hn.1]

#print axioms log_correction_eventually
#print axioms erdos539_log_correction_isTheta
end Erdos539Sharp
