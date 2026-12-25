/-
Copyright 2026 Sven Hardy Benson
Licensed under the Apache License, Version 2.0.
Actual Volterra residual, uniqueness, and normalized ODE transport.
-/
module
public import VolterraSolution
public import AgingSpring

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Svyable.AgingSpring

open MeasureTheory Set Filter NormedSpace
open scoped Topology Interval

theorem bounded_sub {f g : ℝ → ℝ} (hf : BoundedOnRays f) (hg : BoundedOnRays g) :
    BoundedOnRays (fun s => f s - g s) := by
  intro a
  obtain ⟨C,hC,hf⟩ := hf a
  obtain ⟨D,hD,hg⟩ := hg a
  exact ⟨C+D,add_nonneg hC hD,fun s hs =>
    (by simpa only [Real.norm_eq_abs] using norm_sub_le (f s) (g s) :
      |f s - g s| ≤ |f s| + |g s|).trans (add_le_add (hf s hs) (hg s hs))⟩

theorem bounded_add {f g : ℝ → ℝ} (hf : BoundedOnRays f) (hg : BoundedOnRays g) :
    BoundedOnRays (fun s => f s + g s) := by
  intro a
  obtain ⟨C,hC,hf⟩ := hf a
  obtain ⟨D,hD,hg⟩ := hg a
  exact ⟨C+D,add_nonneg hC hD,fun s hs =>
    (abs_add_le _ _).trans (add_le_add (hf s hs) (hg s hs))⟩

theorem rayVolterra_bounded {Q f : ℝ → ℝ} (hQ : Continuous Q) (hf : Continuous f) {a : ℝ}
    (hm : IntegrableOn (momentDensity Q a) (Ioi a)) (hb : BoundedOnRays f) :
    BoundedOnRays (rayVolterra Q f) := by
  intro b
  obtain ⟨C,hC,hcb⟩ := hb b
  have hMb := moment_reanchor hQ hm b
  have hp (s : ℝ) (hs : b ≤ s) : 0 ≤ momentDensity Q b s :=
    mul_nonneg (sub_nonneg.mpr hs) (abs_nonneg _)
  refine ⟨C*rayMoment Q b b,mul_nonneg hC (rayTail_nonneg hp le_rfl),?_⟩
  intro u hu
  have h := (ray_iterate_factorial hQ hf hMb hcb 1).2 u hu
  exact (by simpa [rayIterate] using h :
    |rayVolterra Q f u| ≤ C*rayMoment Q b u).trans
    (mul_le_mul_of_nonneg_left
      (rayTail_le (momentDensity_continuous hQ b) hMb hp hu) hC)

theorem rayVolterra_const_mul (Q f : ℝ → ℝ) (r u : ℝ) :
    rayVolterra Q (fun s => r*f s) u = r*rayVolterra Q f u := by
  unfold rayVolterra
  have he : (fun s : ℝ => (s-u)*Q s*(r*f s)) =
      (fun s => r*((s-u)*Q s*f s)) := by funext s; ring
  rw [he,integral_const_mul]

theorem rayVolterra_sub {Q f g : ℝ → ℝ} (hQ : Continuous Q) (hf : Continuous f)
    (hg : Continuous g) {a : ℝ} (hm : IntegrableOn (momentDensity Q a) (Ioi a))
    (hfb : BoundedOnRays f) (hgb : BoundedOnRays g) (u : ℝ) :
    rayVolterra Q (fun s => f s - g s) u = rayVolterra Q f u - rayVolterra Q g u := by
  obtain ⟨C,_,hC⟩ := hfb a
  obtain ⟨D,_,hD⟩ := hgb a
  have h1 := rayVolterra_integrable hQ hf hm hC u
  have h2 := rayVolterra_integrable hQ hg hm hD u
  unfold rayVolterra
  have he : (fun s : ℝ => (s-u)*Q s*(f s - g s)) =
      (fun s => (s-u)*Q s*f s - (s-u)*Q s*g s) := by funext s; ring
  rw [he,integral_sub h1 h2]

theorem rayVolterra_add {Q f g : ℝ → ℝ} (hQ : Continuous Q) (hf : Continuous f)
    (hg : Continuous g) {a : ℝ} (hm : IntegrableOn (momentDensity Q a) (Ioi a))
    (hfb : BoundedOnRays f) (hgb : BoundedOnRays g) (u : ℝ) :
    rayVolterra Q (fun s => f s + g s) u = rayVolterra Q f u + rayVolterra Q g u := by
  obtain ⟨C,_,hC⟩ := hfb a
  obtain ⟨D,_,hD⟩ := hgb a
  have h1 := rayVolterra_integrable hQ hf hm hC u
  have h2 := rayVolterra_integrable hQ hg hm hD u
  unfold rayVolterra
  have he : (fun s : ℝ => (s-u)*Q s*(f s + g s)) =
      (fun s => (s-u)*Q s*f s + (s-u)*Q s*g s) := by funext s; ring
  rw [he,integral_add h1 h2]

/-- Exact uniqueness of every bounded continuous Volterra response, by
the actual factorial iterate bound. No Banach contraction required. -/
theorem ray_homogeneous_zero {Q f : ℝ → ℝ} (hQ : Continuous Q) (hf : Continuous f)
    {a : ℝ} (hm : IntegrableOn (momentDensity Q a) (Ioi a))
    (hb : BoundedOnRays f) (heq : ∀ u, f u + rayVolterra Q f u = 0)
    (u : ℝ) : f u = 0 := by
  have hK (s : ℝ) : rayVolterra Q f s = -f s := by linarith [heq s]
  have hiter (n : Nat) : ∀ s, rayIterate Q f n s = (-1 : ℝ)^n * f s := by
    induction n with
    | zero => intro s; simp [rayIterate]
    | succ n ih =>
      intro s
      rw [rayIterate, show rayIterate Q f n = (fun t => (-1:ℝ)^n * f t) from funext ih,
        rayVolterra_const_mul,hK,pow_succ]
      ring
  obtain ⟨C,_,hC⟩ := hb u
  have hMu := moment_reanchor hQ hm u
  have hle (n : Nat) : |f u| ≤ C*((rayMoment Q u u)^n/(n.factorial : ℝ)) := by
    have h := (ray_iterate_factorial hQ hf hMu hC n).2 u le_rfl
    rw [hiter] at h
    simpa [abs_mul,abs_pow,mul_div_assoc] using h
  have ht : Tendsto (fun n : Nat => C*((rayMoment Q u u)^n/(n.factorial : ℝ)))
      atTop (𝓝 0) := by
    simpa using ((factorial_series (rayMoment Q u u)).summable.tendsto_atTop_zero).const_mul C
  exact abs_eq_zero.mp (le_antisymm (ge_of_tendsto' ht hle) (abs_nonneg _))

theorem rayResponse_unique {Q f g : ℝ → ℝ} (hQ : Continuous Q) (hf : Continuous f)
    (hg : Continuous g) {a : ℝ} (hm : IntegrableOn (momentDensity Q a) (Ioi a))
    (hfb : BoundedOnRays f) (hgb : BoundedOnRays g)
    (heq : ∀ u, g u + rayVolterra Q g u = f u) :
    g = rayResponse Q f := by
  have hr := rayResponse_continuous hQ hf hm hfb
  have hrb := rayResponse_bounded hQ hf hm hfb
  let e := fun s => g s - rayResponse Q f s
  have he (s : ℝ) : e s + rayVolterra Q e s = 0 := by
    dsimp only [e]
    rw [rayVolterra_sub hQ hg hr hm hgb hrb]
    linarith [heq s, rayResponse_volterra hQ hf hm hfb s]
  funext s
  exact sub_eq_zero.mp (ray_homogeneous_zero hQ (hg.sub hr) hm (bounded_sub hgb hrb) he s)

/-- Actual half-line residual certificate. The error bound follows
from the constructed response and uniqueness, not from a small-norm
hypothesis on a placeholder operator. -/
theorem actual_residual_certificate {Q f : ℝ → ℝ} (hQ : Continuous Q) (hf : Continuous f)
    {a C : ℝ} (hm : IntegrableOn (momentDensity Q a) (Ioi a))
    (hb : BoundedOnRays f) (hres : ∀ s ≥ a, |f s + rayVolterra Q f s| ≤ C)
    {u : ℝ} (hu : a ≤ u) :
    ‖f u‖ ≤ C * Real.exp (rayMoment Q a u) := by
  obtain ⟨D,_,hD⟩ := hb a
  have hK := rayVolterra_continuous hQ hf hm hD
  have hKb := rayVolterra_bounded hQ hf hm hb
  let r := fun s => f s + rayVolterra Q f s
  have hrc : Continuous r := hf.add hK
  have hrb : BoundedOnRays r := bounded_add hb hKb
  have he : f = rayResponse Q r := rayResponse_unique hQ hrc hf hm hrb hb (fun _ => rfl)
  rw [he]
  exact rayResponse_bound hQ hrc hm hres hu

/-- Derivative of the actual half-line Volterra kernel. The moving lower
endpoint cancels the factor (s-u), leaving the tail integral of Qf. -/
theorem rayVolterra_derivative {Q f : ℝ → ℝ} (hQ : Continuous Q) (hf : Continuous f)
    {a : ℝ} (hm : IntegrableOn (momentDensity Q a) (Ioi a))
    (hb : BoundedOnRays f) (u : ℝ) :
    HasDerivAt (rayVolterra Q f) (-rayTail (fun s => Q s*f s) u) u := by
  obtain ⟨C,_,hC⟩ := hb a
  obtain ⟨h1,h2⟩ := rayVolterra_factors hQ hf hm hC
  have h1c : Continuous (fun s => (s-a)*Q s*f s) :=
    ((continuous_id.sub continuous_const).mul hQ).mul hf
  have h2c : Continuous (fun s => Q s*f s) := hQ.mul hf
  have he : rayVolterra Q f = fun s => rayTail (fun t => (t-a)*Q t*f t) s -
      (s-a)*rayTail (fun t => Q t*f t) s := funext (rayVolterra_expand hQ hf hm hC)
  rw [he]
  convert (rayTail_hasDerivAt h1c (h1 a) u).sub
    (((hasDerivAt_id u).sub_const a).mul (rayTail_hasDerivAt h2c (h2 a) u)) using 1
  · rfl
  · simp only [id_eq]; ring

noncomputable def terminalVelocity (Q : ℝ → ℝ) (u : ℝ) : ℝ :=
  rayTail (fun s => Q s*terminalSolution Q s) u

/-- The constructed terminal solution really solves the original ODE,
with its actual derivative, not just an integral fixed point. -/
theorem terminalSolution_ode {Q : ℝ → ℝ} (hQ : Continuous Q) {a : ℝ}
    (hm : IntegrableOn (momentDensity Q a) (Ioi a)) :
    ∀ u, HasDerivAt (terminalSolution Q) (terminalVelocity Q u) u ∧
      HasDerivAt (terminalVelocity Q) (-Q u*terminalSolution Q u) u := by
  have hb := terminalSolution_continuous hQ hm
  have hbb : BoundedOnRays (terminalSolution Q) :=
    rayResponse_bounded hQ continuous_const hm bounded_one
  have he : terminalSolution Q = fun u => 1 - rayVolterra Q (terminalSolution Q) u := by
    funext u
    linarith [terminalSolution_volterra hQ hm u]
  intro u
  constructor
  · have hd := (rayVolterra_derivative hQ hb hm hbb u).const_sub 1
    rw [← he, neg_neg] at hd
    exact hd
  · obtain ⟨C,_,hC⟩ := hbb a
    obtain ⟨_,h2⟩ := rayVolterra_factors hQ hb hm hC
    have hbc : Continuous (fun s => Q s*terminalSolution Q s) := hQ.mul hb
    unfold terminalVelocity
    convert rayTail_hasDerivAt hbc (h2 a) u using 1
    ring

theorem terminalVelocity_tendsto_zero (Q : ℝ → ℝ) :
    Tendsto (terminalVelocity Q) atTop (𝓝 0) :=
  tendsto_integral_Ioi_zero (f := fun s => Q s*terminalSolution Q s) tendsto_id

#print axioms ray_homogeneous_zero
#print axioms rayResponse_unique
#print axioms actual_residual_certificate
#print axioms rayVolterra_derivative
#print axioms terminalSolution_ode
#print axioms terminalVelocity_tendsto_zero

end Svyable.AgingSpring
