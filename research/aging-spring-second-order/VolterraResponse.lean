/-
Copyright 2026 Sven Hardy Benson
Licensed under the Apache License, Version 2.0.

Exact operator response seam for weighted Volterra perturbation. No
assertion that the physical Volterra operator has the required norm or
that the stretched-exponential profile has a weighted remainder.
-/
module
public import Mathlib

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Svyable.AgingSpring

section Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A perturbed solution is certified by its residual, not by constructing
an inverse. This is valid in the weighted norm only once its operator
bound has actually been proved. -/
theorem contraction_residual (K : E →L[ℝ] E) (ρ : ℝ)
    (hρ : ρ < 1) (hK : ‖K‖ ≤ ρ) (e : E) :
    ‖e‖ ≤ ‖e + K e‖ / (1 - ρ) := by
  have h := norm_sub_le (e + K e) (K e)
  rw [add_sub_cancel_right] at h
  have hk := (K.le_opNorm e).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg e))
  apply (le_div_iff₀ (sub_pos.mpr hρ)).mpr
  nlinarith

theorem solution_error (K : E →L[ℝ] E) (ρ : ℝ) (hρ : ρ < 1)
    (hK : ‖K‖ ≤ ρ) (x y f : E) (hx : x + K x = f) :
    ‖y - x‖ ≤ ‖y + K y - f‖ / (1 - ρ) := by
  have h := contraction_residual K ρ hρ hK (y - x)
  have he : (y - x) + K (y - x) = y + K y - f := by
    rw [map_sub, ← hx]
    abel
  rwa [he] at h

/-- The exact second-order response polynomial (h=1/z). -/
noncomputable def response (h : ℝ) (x0 x1 x2 : E) : E :=
  x0 + h • x1 + h ^ 2 • x2

/-- This is the actual residual identity behind the second-order
Volterra expansion, with all cubic/quartic and operator remainder terms
retained. It holds for every h, not merely asymptotically. -/
theorem second_order_defect (K0 K1 K2 D : E →L[ℝ] E)
    (h : ℝ) (x0 x1 x2 f : E)
    (h0 : x0 + K0 x0 = f)
    (h1 : x1 + K0 x1 + K1 x0 = 0)
    (h2 : x2 + K0 x2 + K1 x1 + K2 x0 = 0) :
    response h x0 x1 x2 +
      (K0 + h • K1 + h ^ 2 • K2 + D) (response h x0 x1 x2) - f =
      h ^ 3 • (K1 x2 + K2 x1) + h ^ 4 • K2 x2 + D (response h x0 x1 x2) := by
  calc
    _ = (x0 + K0 x0 - f) +
      h • (x1 + K0 x1 + K1 x0) +
      h ^ 2 • (x2 + K0 x2 + K1 x1 + K2 x0) +
      h ^ 3 • (K1 x2 + K2 x1) + h ^ 4 • K2 x2 +
      D (response h x0 x1 x2) := by
        simp only [response, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
          map_add, map_smul, smul_add]
        module
    _ = _ := by simp [h0,h1,h2]

/-- A finite-h norm certificate for any solved second-order response
system. The hypotheses are operator norm <1 and the three response
equations, not an assumed Taylor conclusion. -/
theorem second_order_solution_bound (K0 K1 K2 D K : E →L[ℝ] E)
    (ρ h : ℝ) (x x0 x1 x2 f : E)
    (hρ : ρ < 1) (hK : ‖K‖ ≤ ρ)
    (decomp : K = K0 + h • K1 + h ^ 2 • K2 + D)
    (hx : x + K x = f) (h0 : x0 + K0 x0 = f)
    (h1 : x1 + K0 x1 + K1 x0 = 0)
    (h2 : x2 + K0 x2 + K1 x1 + K2 x0 = 0) :
    ‖response h x0 x1 x2 - x‖ ≤
      ‖h ^ 3 • (K1 x2 + K2 x1) + h ^ 4 • K2 x2 +
        D (response h x0 x1 x2)‖ / (1 - ρ) := by
  have hh := solution_error K ρ hρ hK x (response h x0 x1 x2) f hx
  rw [decomp, second_order_defect K0 K1 K2 D h x0 x1 x2 f h0 h1 h2] at hh
  exact hh

end Operator

/-- Exact root-jet cancellation. U0,U1,V0,W0 are the response values and
first derivative from the written expansion. This validates the coefficient
algebra, not the analytic root existence or third-order remainder. -/
theorem root_jet (a c d U0 U1 V0 W0 : ℝ) (hd : d ≠ 0) :
    let C := U0 / d
    let K2 := (C * U1 - V0) / d
    let K3 := -W0 / d
    let r1 := -a * C
    let r2 := a ^ 2 * K2 + a * c * K3
    d * r1 + a * U0 = 0 ∧
      d * r2 + a * r1 * U1 + a ^ 2 * V0 + a * c * W0 = 0 := by
  dsimp
  constructor <;> field_simp <;> ring

/-- At p=1 the two curvature coefficients vanish exactly. -/
theorem exponential_jet_zero (C K2 K3 : ℝ) :
    let a : ℝ := (1 - 1) / 1
    let c : ℝ := (1 - 2) / 1
    -a * C = 0 ∧ a ^ 2 * K2 + a * c * K3 = 0 := by
  norm_num

/- The controls are actual finite identities, rather than merely examples
whose claimed asymptotic behavior has not been proved. -/

open Set

/-- A long shoulder may be invisible on every fixed compact interval.
The profile is continuous at its joins but is not claimed smooth there;
smooth shoulder variants and late-root Sturm comparison are written
arguments, not results of this packet. -/
noncomputable def shoulder (M u : ℝ) : ℝ :=
  if u ≤ M then Real.exp (-2 * u)
  else if u ≤ M + Real.exp (2 * M) then Real.exp (-2 * M)
  else Real.exp (-2 * (u - Real.exp (2 * M)))

theorem shoulder_local (M u : ℝ) (h : u ≤ M) :
    shoulder M u = Real.exp (-2 * u) := by
  simp [shoulder,h]

/-- The exact shoulder area is one regardless of how far right the
unchanged exponential segment extends. This is the finite mass control
showing why local agreement alone cannot replace uniform weighted tails. -/
theorem shoulder_area (M : ℝ) :
    (∫ u in M..(M + Real.exp (2 * M)), shoulder M u) = 1 := by
  have hle : M ≤ M + Real.exp (2 * M) := le_add_of_nonneg_right (Real.exp_pos _).le
  calc
    _ = ∫ _u in M..(M + Real.exp (2 * M)), Real.exp (-2 * M) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hle
      intro u hu
      simp [shoulder, not_le.mpr hu.1, hu.2.le]
    _ = Real.exp (2 * M) * Real.exp (-2 * M) := by
      rw [intervalIntegral.integral_const]
      simp
    _ = 1 := by rw [← Real.exp_add, show 2 * M + (-2 * M) = 0 by ring, Real.exp_zero]

#print axioms contraction_residual
#print axioms solution_error
#print axioms second_order_defect
#print axioms second_order_solution_bound
#print axioms root_jet
#print axioms exponential_jet_zero
#print axioms shoulder_local
#print axioms shoulder_area

end Svyable.AgingSpring
