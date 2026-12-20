import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The signed first moment from the v derivative of the scalar envelope.
See HEXAGON-V-MONOTONICITY.md. We compare at the zero of the linear factor
instead of normalizing a density. Only positive arguments of the tilt matter. -/
open Real MeasureTheory Set
namespace Hexagon

theorem seam_bound {w : ℝ} (hw : 0 < w) (ha : 2 ≤ w + log w) :
    w + log w ≤ log w * exp w := by
  have h45 : (31/20 : ℝ) < exp (9/20) := by
    have h := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 9/20) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hlow : 31/20 ≤ w := by
    by_contra! h
    have : log w < 9/20 := by
      rw [← exp_lt_exp, exp_log hw]
      exact h.trans h45
    linarith
  have hlog : 43/100 ≤ log w := by
    rw [← exp_le_exp, exp_log hw]
    have h := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 57/100) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    have he : exp (43/100) * exp (57/100) = exp 1 := by
      rw [← exp_add]; norm_num
    nlinarith [exp_one_lt_d9, exp_pos (43/100)]
  have hbase : (93/20 : ℝ) ≤ exp (31/20) := by
    have h := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 31/20) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have ht := mul_le_mul hbase (add_one_le_exp (w - 31/20))
    (by linarith) (exp_pos _).le
  rw [← exp_add, show (31:ℝ)/20 + (w - 31/20) = w by ring] at ht
  nlinarith [mul_nonneg (sub_nonneg.mpr hlog) (show 0 ≤ exp w - 1 by linarith)]


/-- Scaling the argument preserves the decreasing hyperbolic tilt. -/
theorem tilt_anti {k : ℝ} (hk : 0 < k) :
    AntitoneOn (fun x => (x / sinh (k*x))^2) (Ioi 0) := by
  have hc : ConvexOn ℝ (Ici 0) sinh := by
    apply convexOn_of_deriv2_nonneg (convex_Ici _) continuous_sinh.continuousOn
      differentiable_sinh.differentiableOn
    · rw [Real.deriv_sinh]
      exact differentiable_cosh.differentiableOn
    · intro x hx
      rw [interior_Ici, mem_Ioi] at hx
      change 0 ≤ deriv (deriv sinh) x
      rw [Real.deriv_sinh, Real.deriv_cosh]
      exact sinh_nonneg_iff.mpr hx.le
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  have h := hc.2 (show k*y ∈ Ici 0 from (mul_pos hk hy).le)
    (show (0:ℝ) ∈ Ici 0 from by simp) (div_nonneg hx.le hy.le)
    (sub_nonneg.mpr ((div_le_one hy).mpr hxy)) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, sinh_zero] at h
  rw [show x / y * (k*y) = k*x by field_simp] at h
  have hx' := sinh_pos_iff.mpr (mul_pos hk hx)
  have hy' := sinh_pos_iff.mpr (mul_pos hk hy)
  apply pow_le_pow_left₀ (div_nonneg hy.le hy'.le) _ 2
  rw [div_le_div_iff₀ hy' hx']
  rw [div_mul_eq_mul_div] at h
  nlinarith [(le_div_iff₀ hy).mp h]

theorem tilt_integrable {k w : ℝ} (hk : 0 < k) (hw : 0 < w) :
    IntervalIntegrable (fun x => (x / sinh (k*x))^2) volume 0 w := by
  let f := fun x : ℝ => if x = 0 then (1/k)^2 else (x / sinh (k*x))^2
  have hf : AntitoneOn f (uIcc 0 w) := by
    rw [uIcc_of_le hw.le]
    intro x hx y hy hxy
    by_cases h : x = 0
    · subst x
      by_cases hy0 : y = 0
      · subst y; exact le_rfl
      have hp := lt_of_le_of_ne hy.1 (Ne.symm hy0)
      simp only [f, ite_eq_left rfl, ite_eq_right hy0]
      have hs := sinh_pos_iff.mpr (mul_pos hk hp)
      apply pow_le_pow_left₀ (div_nonneg hp.le hs.le) _ 2
      rw [div_le_div_iff₀ hs hk, one_mul, mul_comm y]
      exact self_le_sinh_iff.mpr (mul_pos hk hp).le
    · have hp := lt_of_le_of_ne hx.1 (Ne.symm h)
      have hq := hp.trans_le hxy
      simp only [f, ite_eq_right h, ite_eq_right hq.ne']
      exact tilt_anti hk hp hq hxy
  apply (intervalIntegrable_congr (f := f) _).mp hf.intervalIntegrable
  rw [uIoc_of_le hw.le]
  intro x hx
  simp [f, hx.1.ne']

/-- One crossing suffices. Neither a probability normalization nor a lower
bound on the mass of the tilt is required. -/
theorem exp_moment {w c : ℝ} (hw : 0 < w) (hc : 0 < c)
    (hbudget : c + 1 ≤ (c + 1 - w) * exp w)
    (f : ℝ → ℝ) (hanti : AntitoneOn f (Ioi 0)) (hpos : 0 ≤ f c)
    (hint : IntervalIntegrable f volume 0 w) :
    (∫ x in (0:ℝ)..w, f x * ((x - c) * exp x)) ≤ 0 := by
  have hi : IntervalIntegrable (fun x => (x - c) * exp x) volume 0 w :=
    (by fun_prop : Continuous (fun x => (x - c) * exp x)).intervalIntegrable _ _
  have hd (x : ℝ) : HasDerivAt (fun t => (t - c - 1) * exp t)
      ((x - c) * exp x) x := by
    convert (((hasDerivAt_id' x).sub_const c).sub_const 1).mul (hasDerivAt_exp x) using 1
    ring
  calc
    _ ≤ ∫ x in (0:ℝ)..w, f c * ((x - c) * exp x) := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hw.le
        (hint.mul_continuousOn (by fun_prop)) (hi.const_mul _)
      intro x hx
      rcases le_total x c with h | h
      · exact mul_le_mul_of_nonpos_right (hanti hx.1 hc h)
          (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (exp_pos x).le)
      · exact mul_le_mul_of_nonneg_right (hanti hc hx.1 h)
          (mul_nonneg (sub_nonneg.mpr h) (exp_pos x).le)
    _ ≤ 0 := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi, exp_zero]
      exact mul_nonpos_of_nonneg_of_nonpos hpos (by linarith)

theorem hyperbolic_moment {k w : ℝ} (hk : 0 < k) (hw : 0 < w)
    (ha : 2 ≤ w + log w) :
    (∫ x in (0:ℝ)..w, (x / sinh (k*x))^2 *
      ((x - (w + log w - 1)) * exp x)) ≤ 0 := by
  apply exp_moment hw (by linarith) _ _ (tilt_anti hk) (sq_nonneg _) (tilt_integrable hk hw)
  simpa only [sub_add_cancel, add_sub_cancel_left] using seam_bound hw ha

#print axioms hyperbolic_moment
end Hexagon

