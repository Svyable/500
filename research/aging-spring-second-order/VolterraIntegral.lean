/-
Copyright 2026 Sven Hardy Benson
Licensed under the Apache License, Version 2.0.

Actual integral-kernel factorial estimate on a finite interval.
Leander's 2026-12-25 aging-spring analysis gives the ordered-integration
argument; this module supplies its finite interval FTC recursion.
-/
module
public import Mathlib
public import VolterraResponse

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Svyable.AgingSpring

open MeasureTheory Set
open scoped Interval

/-- Tail integral of a continuous real density. -/
noncomputable def tailMass (m : ℝ → ℝ) (b u : ℝ) : ℝ :=
  ∫ s in u..b, m s

theorem tailMass_hasDerivAt {m : ℝ → ℝ} (hm : Continuous m) (b u : ℝ) :
    HasDerivAt (tailMass m b) (-m u) u := by
  exact intervalIntegral.integral_hasDerivAt_left (hm.intervalIntegrable _ _)
    hm.aestronglyMeasurable.stronglyMeasurableAtFilter hm.continuousAt

theorem tailMass_continuous {m : ℝ → ℝ} (hm : Continuous m) (b : ℝ) :
    Continuous (tailMass m b) := by
  have h : Differentiable ℝ (tailMass m b) := fun u =>
    (tailMass_hasDerivAt hm b u).differentiableAt
  exact h.continuous

theorem tailMass_end (m : ℝ → ℝ) (b : ℝ) : tailMass m b b = 0 := by
  simp [tailMass]

/-- Ordered simplex integration: exact identity for the power of the
remaining mass, valid without a smallness condition on that mass.
The identity itself does not require m≥0. -/
theorem tailMass_power_integral {m : ℝ → ℝ} (hm : Continuous m) (b u : ℝ) (n : Nat) :
    (∫ s in u..b, m s * (tailMass m b s)^n) =
      (tailMass m b u)^(n+1) / ((n+1 : Nat) : ℝ) := by
  have hd (s : ℝ) : HasDerivAt (fun t => (tailMass m b t)^(n+1))
      (-((n+1 : Nat) : ℝ) * (m s * (tailMass m b s)^n)) s := by
    convert (tailMass_hasDerivAt hm b s).pow (n+1) using 1
    simp only [Nat.add_sub_cancel]
    ring
  have hc : Continuous (fun s => -((n+1 : Nat) : ℝ) * (m s * (tailMass m b s)^n)) :=
    continuous_const.mul (hm.mul ((tailMass_continuous hm b).pow n))
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hd s) (hc.intervalIntegrable u b)
  rw [intervalIntegral.integral_const_mul, tailMass_end, zero_pow (Nat.succ_ne_zero n),
    zero_sub] at hi
  apply (eq_div_iff (by positivity : ((n+1 : Nat) : ℝ) ≠ 0)).mpr
  linarith

/-- The actual Volterra operator, with terminal point b. -/
noncomputable def finiteVolterra (Q : ℝ → ℝ) (b : ℝ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ s in u..b, (s-u) * Q s * f s

/-- Iterates of the actual integral operator. No placeholder linear
operator or factorial norm premise appears here. -/
noncomputable def finiteIterate (Q : ℝ → ℝ) (b : ℝ) (f : ℝ → ℝ) : Nat → ℝ → ℝ
  | 0 => f
  | n+1 => finiteVolterra Q b (finiteIterate Q b f n)

theorem finiteVolterra_expand {Q f : ℝ → ℝ}
    (hQ : Continuous Q) (hf : Continuous f) (b u : ℝ) :
    finiteVolterra Q b f u =
      tailMass (fun s => s * Q s * f s) b u -
      u * tailMass (fun s => Q s * f s) b u := by
  unfold finiteVolterra tailMass
  have h1 : Continuous (fun s => s * Q s * f s) :=
    (continuous_id.mul hQ).mul hf
  have h2 : Continuous (fun s => u * (Q s * f s)) :=
    continuous_const.mul (hQ.mul hf)
  calc
    _ = ∫ s in u..b, s * Q s * f s - u * (Q s * f s) := by
      apply intervalIntegral.integral_congr
      intro s _
      ring
    _ = _ := by
      rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul]

theorem finiteVolterra_continuous {Q f : ℝ → ℝ}
    (hQ : Continuous Q) (hf : Continuous f) (b : ℝ) :
    Continuous (finiteVolterra Q b f) := by
  have he : finiteVolterra Q b f = fun u =>
      tailMass (fun s => s * Q s * f s) b u -
      u * tailMass (fun s => Q s * f s) b u :=
    funext (finiteVolterra_expand hQ hf b)
  rw [he]
  exact (tailMass_continuous ((continuous_id.mul hQ).mul hf) b).sub
    (continuous_id.mul (tailMass_continuous (hQ.mul hf) b))

theorem finiteIterate_continuous {Q f : ℝ → ℝ}
    (hQ : Continuous Q) (hf : Continuous f) (b : ℝ) (n : Nat) :
    Continuous (finiteIterate Q b f n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact finiteVolterra_continuous hQ ih b

/-- The nonnegative majorant density on [a,b]. -/
noncomputable def momentDensity (Q : ℝ → ℝ) (a s : ℝ) : ℝ :=
  (s-a) * |Q s|

noncomputable def momentMass (Q : ℝ → ℝ) (a b u : ℝ) : ℝ :=
  tailMass (momentDensity Q a) b u

theorem momentDensity_continuous {Q : ℝ → ℝ} (hQ : Continuous Q) (a : ℝ) :
    Continuous (momentDensity Q a) :=
  (continuous_id.sub continuous_const).mul hQ.abs

theorem momentMass_nonneg {Q : ℝ → ℝ} {a b u : ℝ} (hau : a ≤ u) (hub : u ≤ b) :
    0 ≤ momentMass Q a b u := by
  apply intervalIntegral.integral_nonneg hub
  intro s hs
  exact mul_nonneg (sub_nonneg.mpr (hau.trans hs.1)) (abs_nonneg _)

/-- Genuine factorial iterate bound for the finite Volterra kernel.
For each u∈[a,b], the cost is the remaining majorant mass at u.
No direct contraction or operator-norm hypothesis is needed. -/
theorem finite_iterate_factorial {Q f : ℝ → ℝ} (hQ : Continuous Q) (hf : Continuous f)
    (a b C : ℝ) (hbound : ∀ s ∈ Icc a b, |f s| ≤ C) :
    ∀ n : Nat, ∀ u ∈ Icc a b,
      |finiteIterate Q b f n u| ≤ C * (momentMass Q a b u)^n / (n.factorial : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro u hu
    simpa [finiteIterate] using hbound u hu
  | succ n ih =>
    intro u hu
    let F := finiteIterate Q b f n
    let m := momentDensity Q a
    let M := momentMass Q a b
    have hF : Continuous F := finiteIterate_continuous hQ hf b n
    have hm : Continuous m := momentDensity_continuous hQ a
    have hM : Continuous M := tailMass_continuous hm b
    have hn : 0 < (n.factorial : ℝ) := by positivity
    have h1 : Continuous (fun s => |(s-u)*Q s*F s|) :=
      (((continuous_id.sub continuous_const).mul hQ).mul hF).abs
    have h2 : Continuous (fun s => (C / (n.factorial : ℝ)) * (m s * (M s)^n)) :=
      continuous_const.mul (hm.mul (hM.pow n))
    have hpoint (s : ℝ) (hs : s ∈ Icc u b) :
        |(s-u)*Q s*F s| ≤ (C / (n.factorial : ℝ)) * (m s * (M s)^n) := by
      have hsa : a ≤ s := hu.1.trans hs.1
      have hsb : s ≤ b := hs.2
      have hFbound := ih s ⟨hsa,hsb⟩
      rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hs.1)]
      calc
        _ ≤ (s-a) * |Q s| * |F s| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (sub_le_sub_left hu.1 s) (abs_nonneg _))
            (abs_nonneg _)
        _ ≤ (s-a) * |Q s| * (C*(M s)^n/(n.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hFbound
            (mul_nonneg (sub_nonneg.mpr hsa) (abs_nonneg _))
        _ = _ := by
          dsimp only [m,momentDensity]; ring
    have hmassInt :
        (∫ s in u..b, m s * (M s)^n) = (M u)^(n+1)/((n+1 : Nat) : ℝ) :=
      tailMass_power_integral hm b u n
    change |finiteVolterra Q b F u| ≤ C * (M u)^(n+1) / ((n+1).factorial : ℝ)
    calc
      _ ≤ ∫ s in u..b, |(s-u)*Q s*F s| :=
        intervalIntegral.abs_integral_le_integral_abs hu.2
      _ ≤ ∫ s in u..b, (C/(n.factorial : ℝ))*(m s*(M s)^n) :=
        intervalIntegral.integral_mono_on hu.2 (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _) hpoint
      _ = (C/(n.factorial : ℝ))*((M u)^(n+1)/((n+1 : Nat) : ℝ)) := by
        rw [intervalIntegral.integral_const_mul,hmassInt]
      _ = _ := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        field_simp [ne_of_gt hn]
        ring

/-- Re-anchor at the evaluation point to avoid pricing the discarded
prefix. This is the true local moment, not a global worst-case mass. -/
theorem finite_iterate_local_factorial {Q f : ℝ → ℝ} (hQ : Continuous Q) (hf : Continuous f)
    (u b C : ℝ) (hub : u ≤ b)
    (hbound : ∀ s ∈ Icc u b, |f s| ≤ C) (n : Nat) :
    |finiteIterate Q b f n u| ≤
      C * (∫ s in u..b, (s-u) * |Q s|)^n / (n.factorial : ℝ) :=
  finite_iterate_factorial hQ hf u b C hbound n u ⟨le_rfl,hub⟩

/-- Sharp n=1 kernel control on a constant potential and the constant
unit input. It tests the factor of two from the genuine (s-u) kernel. -/
theorem finite_const_kernel (q b u : ℝ) :
    finiteVolterra (fun _ => q) b (fun _ => 1) u = q*(b-u)^2/2 := by
  have hd (s : ℝ) : HasDerivAt (fun t : ℝ => q*(t-u)^2/2)
      ((s-u)*q*1) s := by
    convert ((((hasDerivAt_id s).sub_const u).pow 2).const_mul q).div_const 2 using 1
    · rfl
    · norm_num; ring
  have hi : Continuous (fun s : ℝ => (s-u)*q*1) :=
    ((continuous_id.sub continuous_const).mul continuous_const).mul continuous_const
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hd s) (hi.intervalIntegrable u b)
  unfold finiteVolterra
  convert h using 1
  ring

#print axioms tailMass_hasDerivAt
#print axioms tailMass_power_integral
#print axioms finiteVolterra_expand
#print axioms finiteIterate_continuous
#print axioms momentMass_nonneg
#print axioms finite_iterate_factorial
#print axioms finite_iterate_local_factorial
#print axioms finite_const_kernel

end Svyable.AgingSpring
