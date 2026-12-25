/-
Copyright 2026 Sven Hardy Benson
Licensed under the Apache License, Version 2.0.
Exact weighted half-line solution perturbation: no small operator norm.
-/
module
public import VolterraCertificate

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Svyable.AgingSpring

open MeasureTheory Set

theorem bounded_const_mul {f : ℝ → ℝ} (hb : BoundedOnRays f) (r : ℝ) :
    BoundedOnRays (fun s => r*f s) := by
  intro a
  obtain ⟨C,hC,hcb⟩ := hb a
  refine ⟨|r| * C,mul_nonneg (abs_nonneg _) hC,?_⟩
  intro s hs
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hcb s hs) (abs_nonneg _)

theorem rayVolterra_uniform_bound {Q f : ℝ → ℝ} (hQ : Continuous Q) (hf : Continuous f)
    {a C : ℝ} (hm : IntegrableOn (momentDensity Q a) (Ioi a)) (hC : 0 ≤ C)
    (hb : ∀ s ≥ a, |f s| ≤ C) {u : ℝ} (hu : a ≤ u) :
    |rayVolterra Q f u| ≤ C*rayMoment Q a a := by
  have hp (s : ℝ) (hs : a ≤ s) : 0 ≤ momentDensity Q a s :=
    mul_nonneg (sub_nonneg.mpr hs) (abs_nonneg _)
  have h := (ray_iterate_factorial hQ hf hm hb 1).2 u hu
  exact (by simpa [rayIterate] using h :
    |rayVolterra Q f u| ≤ C*rayMoment Q a u).trans
    (mul_le_mul_of_nonneg_left
      (rayTail_le (momentDensity_continuous hQ a) hm hp hu) hC)

noncomputable def physicalResponseApprox (h : ℝ) (y0 y1 y2 : ℝ → ℝ) (u : ℝ) : ℝ :=
  y0 u + h*y1 u + h^2*y2 u

theorem responseApprox_continuous {y0 y1 y2 : ℝ → ℝ}
    (h0 : Continuous y0) (h1 : Continuous y1) (h2 : Continuous y2) (h : ℝ) :
    Continuous (physicalResponseApprox h y0 y1 y2) :=
  (h0.add (continuous_const.mul h1)).add (continuous_const.mul h2)

theorem responseApprox_bounded {y0 y1 y2 : ℝ → ℝ}
    (h0 : BoundedOnRays y0) (h1 : BoundedOnRays y1) (h2 : BoundedOnRays y2) (h : ℝ) :
    BoundedOnRays (physicalResponseApprox h y0 y1 y2) :=
  bounded_add (bounded_add h0 (bounded_const_mul h1 h)) (bounded_const_mul h2 (h^2))

theorem responseApprox_abs_bound {y0 y1 y2 : ℝ → ℝ} (h : ℝ) {u C0 C1 C2 : ℝ}
    (hy0 : |y0 u| ≤ C0) (hy1 : |y1 u| ≤ C1) (hy2 : |y2 u| ≤ C2) :
    |physicalResponseApprox h y0 y1 y2 u| ≤ C0+|h| * C1+|h|^2*C2 := by
  unfold physicalResponseApprox
  calc
    _ ≤ |y0 u| + |h*y1 u| + |h^2*y2 u| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by
      rw [abs_mul,abs_mul,abs_pow]
      exact add_le_add (add_le_add hy0 (mul_le_mul_of_nonneg_left hy1 (abs_nonneg _)))
        (mul_le_mul_of_nonneg_left hy2 (sq_nonneg _))

/-- Exact potential-side linearity over the genuine improper integrals.
Each integrability fact comes from the moment and bounded function. -/
theorem rayVolterra_potential_combination {q0 q1 q2 D f : ℝ → ℝ}
    (hq0 : Continuous q0) (hq1 : Continuous q1) (hq2 : Continuous q2) (hD : Continuous D)
    (hf : Continuous f) {a : ℝ}
    (hm0 : IntegrableOn (momentDensity q0 a) (Ioi a))
    (hm1 : IntegrableOn (momentDensity q1 a) (Ioi a))
    (hm2 : IntegrableOn (momentDensity q2 a) (Ioi a))
    (hmD : IntegrableOn (momentDensity D a) (Ioi a))
    (hb : BoundedOnRays f) (h u : ℝ) :
    rayVolterra (fun s => q0 s+h*q1 s+h^2*q2 s+D s) f u =
      rayVolterra q0 f u + h*rayVolterra q1 f u +
        h^2*rayVolterra q2 f u + rayVolterra D f u := by
  obtain ⟨C,_,hC⟩ := hb a
  have h0 := rayVolterra_integrable hq0 hf hm0 hC u
  have h1 := (rayVolterra_integrable hq1 hf hm1 hC u).const_mul h
  have h2 := (rayVolterra_integrable hq2 hf hm2 hC u).const_mul (h^2)
  have h3 := rayVolterra_integrable hD hf hmD hC u
  unfold rayVolterra
  have he : (fun s : ℝ => (s-u)*(q0 s+h*q1 s+h^2*q2 s+D s)*f s) =
      (fun s => (s-u)*q0 s*f s+h*((s-u)*q1 s*f s)+
        h^2*((s-u)*q2 s*f s)+(s-u)*D s*f s) := by funext s; ring
  rw [he]
  have hA := integral_add ((h0.add h1).add h2) h3
  have hB := integral_add (h0.add h1) h2
  have hC' := integral_add h0 h1
  simp only [Pi.add_apply] at hA hB hC'
  rw [hA,hB,hC',integral_const_mul,integral_const_mul]

theorem rayVolterra_input_combination {Q y0 y1 y2 : ℝ → ℝ}
    (hQ : Continuous Q) (hy0 : Continuous y0) (hy1 : Continuous y1) (hy2 : Continuous y2)
    {a : ℝ} (hm : IntegrableOn (momentDensity Q a) (Ioi a))
    (hb0 : BoundedOnRays y0) (hb1 : BoundedOnRays y1) (hb2 : BoundedOnRays y2) (h u : ℝ) :
    rayVolterra Q (physicalResponseApprox h y0 y1 y2) u =
      rayVolterra Q y0 u + h*rayVolterra Q y1 u + h^2*rayVolterra Q y2 u := by
  obtain ⟨C0,_,hC0⟩ := hb0 a
  obtain ⟨C1,_,hC1⟩ := hb1 a
  obtain ⟨C2,_,hC2⟩ := hb2 a
  have h0 := rayVolterra_integrable hQ hy0 hm hC0 u
  have h1 := (rayVolterra_integrable hQ hy1 hm hC1 u).const_mul h
  have h2 := (rayVolterra_integrable hQ hy2 hm hC2 u).const_mul (h^2)
  unfold rayVolterra
  have he : (fun s : ℝ => (s-u)*Q s*physicalResponseApprox h y0 y1 y2 s) =
      (fun s => (s-u)*Q s*y0 s+h*((s-u)*Q s*y1 s)+h^2*((s-u)*Q s*y2 s)) := by
    funext s
    unfold physicalResponseApprox
    ring
  rw [he]
  have hA := integral_add (h0.add h1) h2
  have hB := integral_add h0 h1
  simp only [Pi.add_apply] at hA hB
  rw [hA,hB,integral_const_mul,integral_const_mul]

/-- Actual second-order coefficient residual, using real improper kernels
rather than the prior abstract continuous-linear operator statement. -/
theorem actual_second_order_defect {Q q0 q1 q2 D y0 y1 y2 f : ℝ → ℝ}
    (hq0 : Continuous q0) (hq1 : Continuous q1) (hq2 : Continuous q2) (hD : Continuous D)
    (hy0 : Continuous y0) (hy1 : Continuous y1) (hy2 : Continuous y2) {a : ℝ}
    (hm0 : IntegrableOn (momentDensity q0 a) (Ioi a))
    (hm1 : IntegrableOn (momentDensity q1 a) (Ioi a))
    (hm2 : IntegrableOn (momentDensity q2 a) (Ioi a))
    (hmD : IntegrableOn (momentDensity D a) (Ioi a))
    (hb0 : BoundedOnRays y0) (hb1 : BoundedOnRays y1) (hb2 : BoundedOnRays y2) (h : ℝ)
    (hQ : Q = fun s => q0 s+h*q1 s+h^2*q2 s+D s)
    (he0 : ∀ u, y0 u+rayVolterra q0 y0 u = f u)
    (he1 : ∀ u, y1 u+rayVolterra q0 y1 u+rayVolterra q1 y0 u = 0)
    (he2 : ∀ u, y2 u+rayVolterra q0 y2 u+rayVolterra q1 y1 u+rayVolterra q2 y0 u = 0)
    (u : ℝ) :
    physicalResponseApprox h y0 y1 y2 u +
      rayVolterra Q (physicalResponseApprox h y0 y1 y2) u - f u =
      h^3*(rayVolterra q1 y2 u+rayVolterra q2 y1 u)+h^4*rayVolterra q2 y2 u+
      rayVolterra D (physicalResponseApprox h y0 y1 y2) u := by
  rw [hQ,rayVolterra_potential_combination hq0 hq1 hq2 hD
    (responseApprox_continuous hy0 hy1 hy2 h) hm0 hm1 hm2 hmD
    (responseApprox_bounded hb0 hb1 hb2 h) h u,
    rayVolterra_input_combination hq0 hy0 hy1 hy2 hm0 hb0 hb1 hb2,
    rayVolterra_input_combination hq1 hy0 hy1 hy2 hm1 hb0 hb1 hb2,
    rayVolterra_input_combination hq2 hy0 hy1 hy2 hm2 hb0 hb1 hb2]
  rw [show physicalResponseApprox h y0 y1 y2 u = y0 u+h*y1 u+h^2*y2 u by rfl]
  calc
    _ = (y0 u+rayVolterra q0 y0 u-f u)+
      h*(y1 u+rayVolterra q0 y1 u+rayVolterra q1 y0 u)+
      h^2*(y2 u+rayVolterra q0 y2 u+rayVolterra q1 y1 u+rayVolterra q2 y0 u)+
      h^3*(rayVolterra q1 y2 u+rayVolterra q2 y1 u)+h^4*rayVolterra q2 y2 u+
      rayVolterra D (physicalResponseApprox h y0 y1 y2) u := by
        ring
    _ = _ := by rw [he0,he1,he2,sub_self]; ring

/-- The exact explicit bound on the actual second-order error. Each
M_i is a genuine weighted L1 moment of a kernel. In particular the
remainder potential D appears through its weighted moment, not a
local Taylor jet or a presumed operator norm. -/
theorem actual_second_order_error {Q q0 q1 q2 D y0 y1 y2 f : ℝ → ℝ}
    (hQ : Continuous Q) (hq0 : Continuous q0) (hq1 : Continuous q1)
    (hq2 : Continuous q2) (hD : Continuous D)
    (hy0 : Continuous y0) (hy1 : Continuous y1) (hy2 : Continuous y2)
    (hf : Continuous f) {a C0 C1 C2 : ℝ}
    (hmQ : IntegrableOn (momentDensity Q a) (Ioi a))
    (hm0 : IntegrableOn (momentDensity q0 a) (Ioi a))
    (hm1 : IntegrableOn (momentDensity q1 a) (Ioi a))
    (hm2 : IntegrableOn (momentDensity q2 a) (Ioi a))
    (hmD : IntegrableOn (momentDensity D a) (Ioi a))
    (hb0 : BoundedOnRays y0) (hb1 : BoundedOnRays y1) (hb2 : BoundedOnRays y2)
    (hbf : BoundedOnRays f) (h : ℝ)
    (decomp : Q = fun s => q0 s+h*q1 s+h^2*q2 s+D s)
    (he0 : ∀ u, y0 u+rayVolterra q0 y0 u = f u)
    (he1 : ∀ u, y1 u+rayVolterra q0 y1 u+rayVolterra q1 y0 u = 0)
    (he2 : ∀ u, y2 u+rayVolterra q0 y2 u+rayVolterra q1 y1 u+rayVolterra q2 y0 u = 0)
    (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hby0 : ∀ s ≥ a, |y0 s| ≤ C0) (hby1 : ∀ s ≥ a, |y1 s| ≤ C1)
    (hby2 : ∀ s ≥ a, |y2 s| ≤ C2) {u : ℝ} (hu : a ≤ u) :
    ‖physicalResponseApprox h y0 y1 y2 u - rayResponse Q f u‖ ≤
      (|h|^3*(C2*rayMoment q1 a a + C1*rayMoment q2 a a) +
        |h|^4*C2*rayMoment q2 a a +
        (C0+|h| * C1+|h|^2*C2)*rayMoment D a a) * Real.exp (rayMoment Q a u) := by
  let y := physicalResponseApprox h y0 y1 y2
  let x := rayResponse Q f
  let e := fun s => y s - x s
  have hy := responseApprox_continuous hy0 hy1 hy2 h
  have hyb := responseApprox_bounded hb0 hb1 hb2 h
  have hx := rayResponse_continuous hQ hf hmQ hbf
  have hxb := rayResponse_bounded hQ hf hmQ hbf
  have hC : 0 ≤ C0+|h| * C1+|h|^2*C2 := by positivity
  have hybound (s : ℝ) (hs : a ≤ s) :
      |y s| ≤ C0+|h| * C1+|h|^2*C2 :=
    responseApprox_abs_bound h (hby0 s hs) (hby1 s hs) (hby2 s hs)
  have hres (s : ℝ) (hs : a ≤ s) :
      |e s + rayVolterra Q e s| ≤
        |h|^3*(C2*rayMoment q1 a a+C1*rayMoment q2 a a)+
          |h|^4*C2*rayMoment q2 a a+(C0+|h| * C1+|h|^2*C2)*rayMoment D a a := by
    have hr : e s+rayVolterra Q e s = y s+rayVolterra Q y s-f s := by
      dsimp only [e]
      rw [rayVolterra_sub hQ hy hx hmQ hyb hxb]
      linarith [rayResponse_volterra hQ hf hmQ hbf s]
    rw [hr,actual_second_order_defect hq0 hq1 hq2 hD hy0 hy1 hy2 hm0 hm1 hm2 hmD
      hb0 hb1 hb2 h decomp he0 he1 he2]
    have h12 := rayVolterra_uniform_bound hq1 hy2 hm1 hC2 hby2 hs
    have h21 := rayVolterra_uniform_bound hq2 hy1 hm2 hC1 hby1 hs
    have h22 := rayVolterra_uniform_bound hq2 hy2 hm2 hC2 hby2 hs
    have hDy := rayVolterra_uniform_bound hD hy hmD hC hybound hs
    calc
      _ ≤ |h^3*(rayVolterra q1 y2 s+rayVolterra q2 y1 s)|+
        |h^4*rayVolterra q2 y2 s|+|rayVolterra D y s| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ _ := by
        rw [abs_mul,abs_mul,abs_pow,abs_pow]
        have hsum := (abs_add_le (rayVolterra q1 y2 s) (rayVolterra q2 y1 s)).trans
          (add_le_add h12 h21)
        have h22' := mul_le_mul_of_nonneg_left h22 (pow_nonneg (abs_nonneg h) 4)
        nlinarith [mul_le_mul_of_nonneg_left hsum (pow_nonneg (abs_nonneg h) 3)]
  exact actual_residual_certificate hQ (hy.sub hx) hmQ (bounded_sub hyb hxb) hres hu

/-- Actual coefficient-response functions from the certified resolvent,
not hypotheses declaring a desired expansion. -/
noncomputable def coefficientZero (q0 : ℝ → ℝ) : ℝ → ℝ :=
  terminalSolution q0
noncomputable def coefficientOne (q0 q1 : ℝ → ℝ) : ℝ → ℝ :=
  rayResponse q0 (fun u => -rayVolterra q1 (coefficientZero q0) u)
noncomputable def coefficientTwo (q0 q1 q2 : ℝ → ℝ) : ℝ → ℝ :=
  rayResponse q0 (fun u => -rayVolterra q1 (coefficientOne q0 q1) u -
    rayVolterra q2 (coefficientZero q0) u)

/-- Every response is continuous, bounded on every finite-start ray, and
satisfies the three exact coefficient equations of the physical kernel. -/
theorem actual_coefficients {q0 q1 q2 : ℝ → ℝ}
    (hq0 : Continuous q0) (hq1 : Continuous q1) (hq2 : Continuous q2) {a : ℝ}
    (hm0 : IntegrableOn (momentDensity q0 a) (Ioi a))
    (hm1 : IntegrableOn (momentDensity q1 a) (Ioi a))
    (hm2 : IntegrableOn (momentDensity q2 a) (Ioi a)) :
    Continuous (coefficientZero q0) ∧ BoundedOnRays (coefficientZero q0) ∧
    Continuous (coefficientOne q0 q1) ∧ BoundedOnRays (coefficientOne q0 q1) ∧
    Continuous (coefficientTwo q0 q1 q2) ∧ BoundedOnRays (coefficientTwo q0 q1 q2) ∧
    (∀ u, coefficientZero q0 u + rayVolterra q0 (coefficientZero q0) u = 1) ∧
    (∀ u, coefficientOne q0 q1 u + rayVolterra q0 (coefficientOne q0 q1) u +
      rayVolterra q1 (coefficientZero q0) u = 0) ∧
    (∀ u, coefficientTwo q0 q1 q2 u + rayVolterra q0 (coefficientTwo q0 q1 q2) u +
      rayVolterra q1 (coefficientOne q0 q1) u + rayVolterra q2 (coefficientZero q0) u = 0) := by
  let y0 := coefficientZero q0
  let y1 := coefficientOne q0 q1
  let y2 := coefficientTwo q0 q1 q2
  have hy0 : Continuous y0 := terminalSolution_continuous hq0 hm0
  have hb0 : BoundedOnRays y0 := rayResponse_bounded hq0 continuous_const hm0 bounded_one
  obtain ⟨C0,_,hC0⟩ := hb0 a
  have hk10 := rayVolterra_continuous hq1 hy0 hm1 hC0
  have hb10 := rayVolterra_bounded hq1 hy0 hm1 hb0
  have hf1 : Continuous (fun u => -rayVolterra q1 y0 u) := hk10.neg
  have hbf1 : BoundedOnRays (fun u => -rayVolterra q1 y0 u) := by
    simpa only [neg_one_mul] using bounded_const_mul hb10 (-1)
  have hy1 : Continuous y1 := rayResponse_continuous hq0 hf1 hm0 hbf1
  have hb1 : BoundedOnRays y1 := rayResponse_bounded hq0 hf1 hm0 hbf1
  obtain ⟨C1,_,hC1⟩ := hb1 a
  have hk11 := rayVolterra_continuous hq1 hy1 hm1 hC1
  have hk20 := rayVolterra_continuous hq2 hy0 hm2 hC0
  have hb11 := rayVolterra_bounded hq1 hy1 hm1 hb1
  have hb20 := rayVolterra_bounded hq2 hy0 hm2 hb0
  have hf2 : Continuous (fun u => -rayVolterra q1 y1 u-rayVolterra q2 y0 u) :=
    hk11.neg.sub hk20
  have hbneg : BoundedOnRays (fun u => -rayVolterra q1 y1 u) := by
    simpa only [neg_one_mul] using bounded_const_mul hb11 (-1)
  have hbf2 := bounded_sub hbneg hb20
  have hy2 : Continuous y2 := rayResponse_continuous hq0 hf2 hm0 hbf2
  have hb2 : BoundedOnRays y2 := rayResponse_bounded hq0 hf2 hm0 hbf2
  refine ⟨hy0,hb0,hy1,hb1,hy2,hb2,terminalSolution_volterra hq0 hm0,?_,?_⟩
  · intro u
    have hh := rayResponse_volterra hq0 hf1 hm0 hbf1 u
    change y1 u+rayVolterra q0 y1 u = -rayVolterra q1 y0 u at hh
    change y1 u+rayVolterra q0 y1 u+rayVolterra q1 y0 u = 0
    linarith
  · intro u
    have hh := rayResponse_volterra hq0 hf2 hm0 hbf2 u
    change y2 u+rayVolterra q0 y2 u = -rayVolterra q1 y1 u-rayVolterra q2 y0 u at hh
    linarith

#print axioms rayVolterra_uniform_bound
#print axioms responseApprox_abs_bound
#print axioms rayVolterra_potential_combination
#print axioms rayVolterra_input_combination
#print axioms actual_second_order_defect
#print axioms actual_second_order_error
#print axioms actual_coefficients

end Svyable.AgingSpring
