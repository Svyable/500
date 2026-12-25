/-
Copyright 2026 Sven Hardy Benson
Licensed under the Apache License, Version 2.0.

Actual half-line Volterra integral recursion. The ordered-simplex
factorial estimate is credited to Corey Leander (2026-12-25); Long Paper I
Section 6 uses alternating Volterra iterates and nodal bounds.
-/
module
public import VolterraIntegral

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Svyable.AgingSpring

open MeasureTheory Set Filter
open scoped Topology Interval

noncomputable def rayTail (m : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ s in Ioi u, m s

/-- Integrability on one continuous ray extends to every finite lower
endpoint, since the missing interval is compact. -/
theorem integrable_ray_all {g : ℝ → ℝ} (hg : Continuous g) {a : ℝ}
    (ha : IntegrableOn g (Ioi a)) (u : ℝ) : IntegrableOn g (Ioi u) := by
  by_cases h : a ≤ u
  · exact ha.mono_set (Ioi_subset_Ioi h)
  · have hu : u ≤ a := le_of_not_ge h
    rw [← Ioc_union_Ioi_eq_Ioi hu, integrableOn_union]
    exact ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mp
      (hg.intervalIntegrable _ _), ha⟩

theorem rayTail_difference {m : ℝ → ℝ} (hm : Continuous m) {a : ℝ}
    (ha : IntegrableOn m (Ioi a)) (u v : ℝ) :
    rayTail m v = rayTail m u - ∫ s in u..v, m s := by
  unfold rayTail
  have h := intervalIntegral.integral_interval_add_Ioi
    (integrable_ray_all hm ha u) (integrable_ray_all hm ha v)
  linarith

theorem rayTail_hasDerivAt {m : ℝ → ℝ} (hm : Continuous m) {a : ℝ}
    (ha : IntegrableOn m (Ioi a)) (u : ℝ) :
    HasDerivAt (rayTail m) (-m u) u := by
  have he : rayTail m = fun v => rayTail m u - ∫ s in u..v, m s :=
    funext (rayTail_difference hm ha u)
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right (hm.intervalIntegrable _ _)
    hm.aestronglyMeasurable.stronglyMeasurableAtFilter hm.continuousAt).const_sub _

theorem rayTail_continuous {m : ℝ → ℝ} (hm : Continuous m) {a : ℝ}
    (ha : IntegrableOn m (Ioi a)) : Continuous (rayTail m) := by
  have h : Differentiable ℝ (rayTail m) := fun u =>
    (rayTail_hasDerivAt hm ha u).differentiableAt
  exact h.continuous

theorem rayTail_nonneg {m : ℝ → ℝ} {a : ℝ} (hp : ∀ s ≥ a, 0 ≤ m s)
    {u : ℝ} (hu : a ≤ u) : 0 ≤ rayTail m u := by
  apply setIntegral_nonneg measurableSet_Ioi
  intro s hs
  exact hp s (hu.trans hs.le)

theorem rayTail_le {m : ℝ → ℝ} (hm : Continuous m) {a : ℝ}
    (ha : IntegrableOn m (Ioi a)) (hp : ∀ s ≥ a, 0 ≤ m s)
    {u : ℝ} (hu : a ≤ u) : rayTail m u ≤ rayTail m a := by
  rw [rayTail_difference hm ha a u]
  have hi : 0 ≤ ∫ s in a..u, m s := intervalIntegral.integral_nonneg hu
    (fun s hs => hp s hs.1)
  linarith

/-- The infinite ordered-simplex FTC identity; both integrability and
value are proved, not supplied as premises. -/
theorem rayTail_power_integral {m : ℝ → ℝ} (hm : Continuous m) {a : ℝ}
    (ha : IntegrableOn m (Ioi a)) (hp : ∀ s ≥ a, 0 ≤ m s)
    {u : ℝ} (hu : a ≤ u) (n : Nat) :
    IntegrableOn (fun s => m s * (rayTail m s)^n) (Ioi u) ∧
      (∫ s in Ioi u, m s * (rayTail m s)^n) =
        (rayTail m u)^(n+1) / ((n+1 : Nat) : ℝ) := by
  have hd (s : ℝ) : HasDerivAt (fun t => -(rayTail m t)^(n+1))
      (((n+1 : Nat) : ℝ) * (m s * (rayTail m s)^n)) s := by
    convert ((rayTail_hasDerivAt hm ha s).pow (n+1)).neg using 1
    simp only [Nat.add_sub_cancel]
    ring
  have hpos (s : ℝ) (hs : s ∈ Ioi u) :
      0 ≤ ((n+1 : Nat) : ℝ) * (m s * (rayTail m s)^n) :=
    mul_nonneg (by positivity) (mul_nonneg (hp s (hu.trans hs.le))
      (pow_nonneg (rayTail_nonneg hp (hu.trans hs.le)) _))
  have ht : Tendsto (rayTail m) atTop (𝓝 0) := by
    exact tendsto_integral_Ioi_zero (f := m) tendsto_id
  have hlim : Tendsto (fun s => -(rayTail m s)^(n+1)) atTop (𝓝 0) := by
    simpa using (ht.pow (n+1)).neg
  have hi := integrableOn_Ioi_deriv_of_nonneg' (fun s _ => hd s) hpos hlim
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg' (fun s _ => hd s) hpos hlim
  have hn : ((n+1 : Nat) : ℝ) ≠ 0 := by positivity
  constructor
  · have hh := hi.const_mul (1/((n+1 : Nat) : ℝ))
    have he : (fun s : ℝ => (1 / ((n+1 : Nat) : ℝ)) *
        (((n+1 : Nat) : ℝ) * (m s * (rayTail m s)^n))) =
        (fun s => m s * (rayTail m s)^n) := by
      funext s
      field_simp
    rw [he] at hh
    exact hh
  · rw [integral_const_mul, zero_sub, neg_neg] at hval
    apply (eq_div_iff hn).mpr
    linarith

/-- Domination by an integrable factor times a bound on the other
continuous factor. This is used for true half-line, not compact, kernels. -/
theorem integrable_bounded_mul {g f : ℝ → ℝ}
    (hg : Continuous g) (hf : Continuous f) {a C : ℝ}
    (hint : IntegrableOn g (Ioi a)) (hbound : ∀ s ≥ a, |f s| ≤ C) :
    IntegrableOn (fun s => g s * f s) (Ioi a) := by
  apply (hint.norm.const_mul C).mono' (hg.mul hf).aestronglyMeasurable
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  exact ae_of_all _ (fun s hs => by
    change |g s * f s| ≤ C * ‖g s‖
    rw [abs_mul, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hbound s hs.le) (abs_nonneg _))

/-- The weighted moment implies ordinary Q-integrability on the same
ray: continuity pays the first unit interval, weight≥1 pays the tail. -/
theorem moment_implies_integrable {Q : ℝ → ℝ} (hQ : Continuous Q) {a : ℝ}
    (hm : IntegrableOn (momentDensity Q a) (Ioi a)) :
    IntegrableOn Q (Ioi a) := by
  have htail : IntegrableOn Q (Ioi (a+1)) := by
    apply (hm.mono_set (Ioi_subset_Ioi (by linarith))).mono' hQ.aestronglyMeasurable
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    exact ae_of_all _ (fun s hs => by
      change ‖Q s‖ ≤ (s-a) * |Q s|
      rw [Real.norm_eq_abs]
      exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [show a + 1 < s from hs]))
  exact integrable_ray_all hQ htail a

theorem weighted_integrable {Q : ℝ → ℝ} (hQ : Continuous Q) {a : ℝ}
    (hm : IntegrableOn (momentDensity Q a) (Ioi a)) :
    IntegrableOn (fun s => (s-a)*Q s) (Ioi a) := by
  apply hm.mono' ((continuous_id.sub continuous_const).mul hQ).aestronglyMeasurable
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  exact ae_of_all _ (fun s hs => by
    change ‖(s-a)*Q s‖ ≤ (s-a) * |Q s|
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr hs.le)])

noncomputable def rayVolterra (Q f : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ s in Ioi u, (s-u)*Q s*f s

noncomputable def rayIterate (Q : ℝ → ℝ) (f : ℝ → ℝ) : Nat → ℝ → ℝ
  | 0 => f
  | n+1 => rayVolterra Q (rayIterate Q f n)

noncomputable def rayMoment (Q : ℝ → ℝ) (a u : ℝ) : ℝ :=
  rayTail (momentDensity Q a) u

theorem rayVolterra_factors {Q f : ℝ → ℝ} (hQ : Continuous Q) (hf : Continuous f)
    {a C : ℝ} (hm : IntegrableOn (momentDensity Q a) (Ioi a))
    (hbound : ∀ s ≥ a, |f s| ≤ C) :
    (∀ u, IntegrableOn (fun s => (s-a)*Q s*f s) (Ioi u)) ∧
    (∀ u, IntegrableOn (fun s => Q s*f s) (Ioi u)) := by
  have h1 : Continuous (fun s => (s-a)*Q s*f s) :=
    ((continuous_id.sub continuous_const).mul hQ).mul hf
  have h2 : Continuous (fun s => Q s*f s) := hQ.mul hf
  exact ⟨fun u => integrable_ray_all h1
    (integrable_bounded_mul ((continuous_id.sub continuous_const).mul hQ) hf
      (weighted_integrable hQ hm) hbound) u,
    fun u => integrable_ray_all h2
      (integrable_bounded_mul hQ hf (moment_implies_integrable hQ hm) hbound) u⟩

theorem rayVolterra_integrable {Q f : ℝ → ℝ} (hQ : Continuous Q) (hf : Continuous f)
    {a C : ℝ} (hm : IntegrableOn (momentDensity Q a) (Ioi a))
    (hbound : ∀ s ≥ a, |f s| ≤ C) (u : ℝ) :
    IntegrableOn (fun s => (s-u)*Q s*f s) (Ioi u) := by
  obtain ⟨h1,h2⟩ := rayVolterra_factors hQ hf hm hbound
  have he : (fun s => (s-u)*Q s*f s) = (fun s => (s-a)*Q s*f s - (u-a)*(Q s*f s)) := by
    funext s
    ring
  rw [he]
  exact (h1 u).sub ((h2 u).const_mul (u-a))

theorem rayVolterra_expand {Q f : ℝ → ℝ} (hQ : Continuous Q) (hf : Continuous f)
    {a C : ℝ} (hm : IntegrableOn (momentDensity Q a) (Ioi a))
    (hbound : ∀ s ≥ a, |f s| ≤ C) (u : ℝ) :
    rayVolterra Q f u =
      rayTail (fun s => (s-a)*Q s*f s) u -
        (u-a)*rayTail (fun s => Q s*f s) u := by
  obtain ⟨h1,h2⟩ := rayVolterra_factors hQ hf hm hbound
  unfold rayVolterra rayTail
  have he : (fun s => (s-u)*Q s*f s) = (fun s => (s-a)*Q s*f s - (u-a)*(Q s*f s)) := by
    funext s
    ring
  rw [he,integral_sub (h1 u) ((h2 u).const_mul (u-a)),integral_const_mul]

theorem rayVolterra_continuous {Q f : ℝ → ℝ} (hQ : Continuous Q) (hf : Continuous f)
    {a C : ℝ} (hm : IntegrableOn (momentDensity Q a) (Ioi a))
    (hbound : ∀ s ≥ a, |f s| ≤ C) :
    Continuous (rayVolterra Q f) := by
  have he : rayVolterra Q f = fun u => rayTail (fun s => (s-a)*Q s*f s) u -
    (u-a)*rayTail (fun s => Q s*f s) u :=
    funext (rayVolterra_expand hQ hf hm hbound)
  obtain ⟨h1,h2⟩ := rayVolterra_factors hQ hf hm hbound
  rw [he]
  exact (rayTail_continuous (((continuous_id.sub continuous_const).mul hQ).mul hf)
    (h1 a)).sub ((continuous_id.sub continuous_const).mul
      (rayTail_continuous (hQ.mul hf) (h2 a)))

/-- Genuine half-line factorial bound with just one weighted moment.
The proof inducts the actual improper integrals and also reconstructs
their continuity. No assumed operator norm or abstract iterate bound. -/
theorem ray_iterate_factorial {Q f : ℝ → ℝ} (hQ : Continuous Q) (hf : Continuous f)
    {a C : ℝ} (hm : IntegrableOn (momentDensity Q a) (Ioi a))
    (hbound : ∀ s ≥ a, |f s| ≤ C) :
    ∀ n : Nat, Continuous (rayIterate Q f n) ∧
      ∀ u ≥ a, |rayIterate Q f n u| ≤ C*(rayMoment Q a u)^n/(n.factorial : ℝ) := by
  have hC := (abs_nonneg (f a)).trans (hbound a le_rfl)
  let m := momentDensity Q a
  let M := rayMoment Q a
  have hc : Continuous m := momentDensity_continuous hQ a
  have hp (s : ℝ) (hs : a ≤ s) : 0 ≤ m s :=
    mul_nonneg (sub_nonneg.mpr hs) (abs_nonneg _)
  intro n
  induction n with
  | zero => exact ⟨hf,fun u hu => by simpa [rayIterate] using hbound u hu⟩
  | succ n ih =>
    let F := rayIterate Q f n
    have hF : Continuous F := ih.1
    have hBn (s : ℝ) (hs : a ≤ s) : |F s| ≤ C*(M a)^n/(n.factorial : ℝ) := by
      have hle := rayTail_le hc hm hp hs
      have hnn := rayTail_nonneg hp hs
      exact (ih.2 s hs).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hnn hle _) hC) (by positivity))
    have hcont := rayVolterra_continuous hQ hF hm hBn
    refine ⟨hcont,?_⟩
    intro u hu
    have hInt := rayVolterra_integrable hQ hF hm hBn u
    have hmass := rayTail_power_integral hc hm hp hu n
    have hupper := hmass.1.const_mul (C/(n.factorial : ℝ))
    have hpoint (s : ℝ) (hs : s ∈ Ioi u) :
        |(s-u)*Q s*F s| ≤ (C/(n.factorial : ℝ))*(m s*(M s)^n) := by
      have hsa := hu.trans hs.le
      rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hs.le)]
      calc
        _ ≤ (s-a) * |Q s| * |F s| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (sub_le_sub_left hu s) (abs_nonneg _))
            (abs_nonneg _)
        _ ≤ (s-a) * |Q s| * (C*(M s)^n/(n.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (ih.2 s hsa)
            (mul_nonneg (sub_nonneg.mpr hsa) (abs_nonneg _))
        _ = _ := by dsimp only [m,momentDensity]; ring
    change |rayVolterra Q F u| ≤ C*(M u)^(n+1)/((n+1).factorial : ℝ)
    calc
      _ ≤ ∫ s in Ioi u, |(s-u)*Q s*F s| := by
        unfold rayVolterra
        simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (μ := volume.restrict (Ioi u))
            (fun s => (s-u)*Q s*F s))
      _ ≤ ∫ s in Ioi u, (C/(n.factorial : ℝ))*(m s*(M s)^n) :=
        setIntegral_mono_on hInt.abs hupper measurableSet_Ioi hpoint
      _ = (C/(n.factorial : ℝ)) * ((M u)^(n+1)/((n+1 : Nat) : ℝ)) := by
        rw [integral_const_mul]
        exact congrArg _ hmass.2
      _ = _ := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        field_simp

/-- Re-anchoring on the half-line exactly matches the local moment. -/
theorem ray_iterate_local_factorial {Q f : ℝ → ℝ} (hQ : Continuous Q) (hf : Continuous f)
    {u C : ℝ} (hm : IntegrableOn (momentDensity Q u) (Ioi u))
    (hbound : ∀ s ≥ u, |f s| ≤ C) (n : Nat) :
    |rayIterate Q f n u| ≤ C*(∫ s in Ioi u, (s-u) * |Q s|)^n/(n.factorial : ℝ) :=
  (ray_iterate_factorial hQ hf hm hbound n).2 u le_rfl

#print axioms rayTail_hasDerivAt
#print axioms rayTail_power_integral
#print axioms moment_implies_integrable
#print axioms rayVolterra_integrable
#print axioms rayVolterra_continuous
#print axioms ray_iterate_factorial
#print axioms ray_iterate_local_factorial

end Svyable.AgingSpring
