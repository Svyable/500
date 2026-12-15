/-
Copyright 2026 Sven Hardy Benson.
SPDX-License-Identifier: Apache-2.0
-/
module

public import RamseyScale
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# The exponential growth of the packing threshold

A polynomial loss on the diagonal Ramsey scale becomes a vanishing
difference after taking logarithms and dividing by the clique size.
No convergence assumption on the diagonal Ramsey numbers is needed.
-/

namespace Erdos1015
open Filter SimpleGraph Real
open scoped Topology

/-- For t ≥ 1 the sum of the coefficients bounds the polynomial divided by t⁸. -/
theorem packingFactor_le_eighth {t : ℕ} (ht : 1 ≤ t) :
    packingFactor t ≤ 95607 * t^8 := by
  have h (i : ℕ) (hi : i ≤ 8) : t^i ≤ t^8 := pow_le_pow_right₀ ht hi
  unfold packingFactor chainFactor
  linarith only [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
    h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

private theorem scale_pos {t : ℕ} (ht : 3 ≤ t) :
    0 < (classicalRamsey t t : ℝ) ∧ 0 < (onset t : ℝ) := by
  have hd := ramsey_pos t t (by omega) (by omega)
  exact ⟨Nat.cast_pos.mpr hd, Nat.cast_pos.mpr (hd.trans_le (onset_ramsey_scale ht).1)⟩

theorem onset_log_gap :
    Tendsto (fun t : ℕ => log (onset t) / t - log (classicalRamsey t t) / t)
      atTop (𝓝 0) := by
  have hnat : Tendsto (fun t : ℕ => (t : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun t : ℕ => log t / t) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hnat
  have hu : Tendsto (fun t : ℕ => log 95607 / t + 8 * (log t / t)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (hnat.const_div_atTop (log 95607)).add (hlog.const_mul 8)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with t ht
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right
      (log_le_log (scale_pos ht).1 (by exact_mod_cast (onset_ramsey_scale ht).1))
      (Nat.cast_nonneg _))
  · filter_upwards [eventually_ge_atTop 3] with t ht
    have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr (by omega)
    obtain ⟨hd,ho⟩ := scale_pos ht
    have h := (onset_ramsey_scale ht).2.trans
      (Nat.mul_le_mul_right _ (packingFactor_le_eighth (by omega : 1 ≤ t)))
    have hk : (onset t:ℝ) ≤ 95607 * (t:ℝ)^8 * classicalRamsey t t := by exact_mod_cast h
    have hlog' := log_le_log ho hk
    rw [log_mul (by positivity) hd.ne',log_mul (by norm_num) (by positivity), log_pow] at hlog'
    norm_num at hlog'
    rw [← sub_div, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) ht'.le

/-- The t-th root of the ratio converges unconditionally, even if neither
individual root sequence has a limit. -/
theorem onset_root_ratio :
    Tendsto (fun t : ℕ => ((onset t : ℝ) / classicalRamsey t t) ^ (1 / (t : ℝ)))
      atTop (𝓝 1) := by
  refine (tendsto_exp_nhds_zero_nhds_one.comp onset_log_gap).congr' ?_
  filter_upwards [eventually_ge_atTop 3] with t ht
  obtain ⟨hd,ho⟩ := scale_pos ht
  simp only [Function.comp_apply]
  rw [rpow_def_of_pos (div_pos ho hd), log_div ho.ne' hd.ne', ← sub_div, mul_one_div]

theorem onset_log_limit_iff (L : ℝ) :
    Tendsto (fun t : ℕ => log (onset t) / t) atTop (𝓝 L) ↔
      Tendsto (fun t : ℕ => log (classicalRamsey t t) / t) atTop (𝓝 L) := by
  constructor
  · intro h
    simpa only [sub_sub_cancel, sub_zero] using h.sub onset_log_gap
  · intro h
    simpa only [sub_add_cancel, zero_add] using onset_log_gap.add h

/-- Equivalence for every proposed real exponential base. -/
theorem onset_root_limit_iff (L : ℝ) :
    Tendsto (fun t : ℕ => (onset t : ℝ) ^ (1 / (t : ℝ))) atTop (𝓝 L) ↔
      Tendsto (fun t : ℕ => (classicalRamsey t t : ℝ) ^ (1 / (t : ℝ))) atTop (𝓝 L) := by
  constructor
  · intro h
    have h' := h.div onset_root_ratio one_ne_zero
    rw [div_one] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with t ht
    obtain ⟨hd,ho⟩ := scale_pos ht
    simp only [Pi.div_apply]
    rw [Real.div_rpow ho.le hd.le, div_div_cancel₀ (Real.rpow_pos_of_pos ho _).ne']
  · intro h
    have h' := onset_root_ratio.mul h
    rw [one_mul] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with t ht
    obtain ⟨hd,ho⟩ := scale_pos ht
    rw [Real.div_rpow ho.le hd.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hd _).ne']

end Erdos1015

#print axioms Erdos1015.packingFactor_le_eighth
#print axioms Erdos1015.onset_log_gap
#print axioms Erdos1015.onset_root_ratio
#print axioms Erdos1015.onset_log_limit_iff
#print axioms Erdos1015.onset_root_limit_iff
