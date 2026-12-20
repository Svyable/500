import HexagonMoment
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Freeze the saturation point at the parameter being tested. The unsaturated
branch then gives a differentiable upper support, with the saturated tail held
constant. This file proves the sign of that support's derivative. -/
open Real Set MeasureTheory Filter
open scoped Topology
namespace Hexagon

theorem frozen_slope {k v a s : ℝ} (hk : 0 < k) (hv : 0 < v) (hs : 0 < s)
    (ha : 2 ≤ v*a) (hcut : v*s + log (v*s) = v*a) :
    (∫ t in (0:ℝ)..s, (t / sinh (k*t))^2 *
      ((1 + v*(t-a)) * exp (v*(t-a)))) ≤ 0 := by
  let f := fun x : ℝ => (x / sinh (k/v*x))^2 *
    ((x - (v*s + log (v*s) - 1)) * exp x)
  have hm : (∫ x in (0:ℝ)..v*s, f x) ≤ 0 :=
    hyperbolic_moment (div_pos hk hv) (mul_pos hv hs) (hcut.symm ▸ ha : 2 ≤ v*s + log (v*s))
  have hid (t : ℝ) : (t / sinh (k*t))^2 * ((1 + v*(t-a)) * exp (v*(t-a))) =
      (exp (-(v*a)) / v^2) * f (v*t) := by
    unfold f
    rw [hcut, show k/v*(v*t) = k*t by field_simp,
      show v*(t-a) = v*t + -(v*a) by ring, exp_add]
    field_simp
    ring
  simp_rw [hid]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left f hv.ne', mul_zero, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) hm)

/-- Actual differentiation under the integral at fixed cutoff. -/
theorem frozen_derivative {k v a s : ℝ} (hk : 0 < k) (hv : 0 < v) (hs : 0 < s)
    (ha : 2 ≤ v*a) (hcut : v*s + log (v*s) = v*a) :
    ∃ d : ℝ, d ≤ 0 ∧ HasDerivAt
      (fun u : ℝ => ∫ t in (0:ℝ)..s, (t / sinh (k*t))^2 *
        (u * exp (u*(t-a)))) d v := by
  let μ := volume.restrict (Ioc (0:ℝ) s)
  let g := fun t : ℝ => (t / sinh (k*t))^2
  let F := fun u t : ℝ => g t * (u * exp (u*(t-a)))
  let L := fun p : ℝ × ℝ => (1 + p.1*(p.2-a)) * exp (p.1*(p.2-a))
  let D := fun u t : ℝ => g t * L (u,t)
  have hg : Integrable g μ := (tilt_integrable hk hs).1
  have hf (u : ℝ) : Integrable (F u) μ :=
    ((tilt_integrable hk hs).mul_continuousOn
      (g := fun t => u * exp (u*(t-a))) (by fun_prop)).1
  have hd : Integrable (D v) μ :=
    ((tilt_integrable hk hs).mul_continuousOn
      (g := fun t => L (v,t)) (by unfold L; fun_prop)).1
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (v-1) (v+1) ×ˢ Icc (0:ℝ) s)).exists_bound_of_continuousOn
      (show ContinuousOn L _ by unfold L; fun_prop)
  have hb : ∀ᵐ t ∂μ, ∀ u ∈ Icc (v-1) (v+1), ‖D u t‖ ≤ ‖g t‖ * M := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := s))] with t ht
    intro u hu
    unfold D
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM (u,t) ⟨hu, ht.1.le, ht.2⟩) (norm_nonneg _)
  have hdif : ∀ᵐ t ∂μ, ∀ u ∈ Icc (v-1) (v+1), HasDerivAt (F · t) (D u t) u := by
    apply Eventually.of_forall
    intro t u _
    unfold F D L
    convert (((hasDerivAt_id' u).mul (((hasDerivAt_id' u).mul_const (t-a)).exp)).const_mul
      (g t)) using 1
    ring
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (μ := μ) (x₀ := v)
    (Icc_mem_nhds (by linarith : v-1 < v) (by linarith : v < v+1))
    (Eventually.of_forall fun u => (hf u).aestronglyMeasurable) (hf v)
    hd.aestronglyMeasurable hb (hg.norm.mul_const M) hdif).2
  refine ⟨_, frozen_slope hk hv hs ha hcut, ?_⟩
  simp only [intervalIntegral.integral_of_le hs.le]
  exact h

#print axioms frozen_derivative
end Hexagon
