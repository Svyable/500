/-
Copyright 2026 Sven Hardy Benson
Licensed under the Apache License, Version 2.0.
Dimensionless decomposition of the actual response coefficients.
-/
module
public import PhysicalTime

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace Svyable.AgingSpring
open Set MeasureTheory Filter
open scoped Topology

noncomputable def curvature (p : ℝ) : ℝ := (p-1)/p
noncomputable def curvatureNext (p : ℝ) : ℝ := (p-2)/p
noncomputable def qA (u : ℝ) : ℝ := -2*u^2*universalQ u
noncomputable def qB (u : ℝ) : ℝ := 2*u^4*universalQ u
noncomputable def qC (u : ℝ) : ℝ := -(4/3)*u^3*universalQ u
noncomputable def responseU : ℝ → ℝ := coefficientOne universalQ qA
noncomputable def responseV : ℝ → ℝ := coefficientTwo universalQ qA qB
noncomputable def responseW : ℝ → ℝ := coefficientOne universalQ qC

theorem potential_decomposition (p : ℝ) :
    firstPotential p = fun u => curvature p*qA u :=
  funext (fun u => by unfold firstPotential exponentA curvature qA; ring)

theorem second_potential_decomposition (p : ℝ) :
    secondPotential p = fun u => (curvature p)^2*qB u+curvature p*curvatureNext p*qC u := by
  funext u
  unfold secondPotential exponentA exponentB curvature curvatureNext qB qC
  ring

theorem rayVolterra_scale_potential (Q f : ℝ → ℝ) (r u : ℝ) :
    rayVolterra (fun s => r*Q s) f u = r*rayVolterra Q f u := by
  unfold rayVolterra
  have he : (fun s : ℝ => (s-u)*(r*Q s)*f s) =
      (fun s => r*((s-u)*Q s*f s)) := funext (fun _ => by ring)
  rw [he,integral_const_mul]

theorem rayVolterra_scale_input (Q f : ℝ → ℝ) (r u : ℝ) :
    rayVolterra Q (fun s => r*f s) u = r*rayVolterra Q f u := by
  unfold rayVolterra
  have he : (fun s : ℝ => (s-u)*Q s*(r*f s)) =
      (fun s => r*((s-u)*Q s*f s)) := funext (fun _ => by ring)
  rw [he,integral_const_mul]

theorem rayVolterra_add_input {Q f g : ℝ → ℝ} (hQ : Continuous Q)
    (hf : Continuous f) (hg : Continuous g) {a : ℝ}
    (hm : IntegrableOn (momentDensity Q a) (Ioi a))
    (hbf : BoundedOnRays f) (hbg : BoundedOnRays g) (u : ℝ) :
    rayVolterra Q (fun s => f s+g s) u = rayVolterra Q f u+rayVolterra Q g u := by
  obtain ⟨C,_,hC⟩ := hbf a
  obtain ⟨D,_,hD⟩ := hbg a
  have hi := integral_add (rayVolterra_integrable hQ hf hm hC u) (rayVolterra_integrable hQ hg hm hD u)
  unfold rayVolterra
  rw [show (fun s : ℝ => (s-u)*Q s*(f s+g s)) =
    (fun s => (s-u)*Q s*f s+(s-u)*Q s*g s) by funext s; ring]
  simpa only [Pi.add_apply] using hi

theorem rayVolterra_add_potential {Q R f : ℝ → ℝ} (hQ : Continuous Q)
    (hR : Continuous R) (hf : Continuous f) {a : ℝ}
    (hmQ : IntegrableOn (momentDensity Q a) (Ioi a))
    (hmR : IntegrableOn (momentDensity R a) (Ioi a))
    (hbf : BoundedOnRays f) (u : ℝ) :
    rayVolterra (fun s => Q s+R s) f u = rayVolterra Q f u+rayVolterra R f u := by
  obtain ⟨C,_,hC⟩ := hbf a
  have hi := integral_add (rayVolterra_integrable hQ hf hmQ hC u) (rayVolterra_integrable hR hf hmR hC u)
  unfold rayVolterra
  rw [show (fun s : ℝ => (s-u)*(Q s+R s)*f s) =
    (fun s => (s-u)*Q s*f s+(s-u)*R s*f s) by funext s; ring]
  simpa only [Pi.add_apply] using hi

theorem moment_scale {Q : ℝ → ℝ} {a : ℝ} (hM : IntegrableOn (momentDensity Q a) (Ioi a))
    (r : ℝ) : IntegrableOn (momentDensity (fun s => r*Q s) a) (Ioi a) := by
  have he : momentDensity (fun s => r*Q s) a = fun s => |r| * momentDensity Q a s := by
    funext s
    unfold momentDensity
    rw [abs_mul]
    ring
  rw [he]
  exact hM.const_mul _

/-- The constructed actual response is linear, by uniqueness of the
integral equation rather than by exchanging a formal series. -/
theorem rayResponse_scale {Q f : ℝ → ℝ} (hQ : Continuous Q) (hf : Continuous f)
    {a : ℝ} (hm : IntegrableOn (momentDensity Q a) (Ioi a))
    (hbf : BoundedOnRays f) (r : ℝ) :
    rayResponse Q (fun s => r*f s) = fun s => r*rayResponse Q f s := by
  symm
  apply rayResponse_unique hQ (continuous_const.mul hf)
    (continuous_const.mul (rayResponse_continuous hQ hf hm hbf)) hm
    (bounded_const_mul hbf r) (bounded_const_mul (rayResponse_bounded hQ hf hm hbf) r)
  intro u
  change r*rayResponse Q f u+rayVolterra Q (fun s => r*rayResponse Q f s) u=r*f u
  rw [rayVolterra_scale_input]
  have he := rayResponse_volterra hQ hf hm hbf u
  change r*rayResponse Q f u+r*rayVolterra Q (rayResponse Q f) u=r*f u
  linear_combination r*he

theorem rayResponse_add {Q f g : ℝ → ℝ} (hQ : Continuous Q) (hf : Continuous f)
    (hg : Continuous g) {a : ℝ} (hm : IntegrableOn (momentDensity Q a) (Ioi a))
    (hbf : BoundedOnRays f) (hbg : BoundedOnRays g) :
    rayResponse Q (fun s => f s+g s) = fun s => rayResponse Q f s+rayResponse Q g s := by
  let y := rayResponse Q f
  let z := rayResponse Q g
  have hy : Continuous y := rayResponse_continuous hQ hf hm hbf
  have hz : Continuous z := rayResponse_continuous hQ hg hm hbg
  have hby : BoundedOnRays y := rayResponse_bounded hQ hf hm hbf
  have hbz : BoundedOnRays z := rayResponse_bounded hQ hg hm hbg
  symm
  apply rayResponse_unique hQ (hf.add hg) (hy.add hz) hm (bounded_add hbf hbg) (bounded_add hby hbz)
  intro u
  change y u+z u+rayVolterra Q (fun s => y s+z s) u=f u+g u
  rw [rayVolterra_add_input hQ hy hz hm hby hbz]
  linarith [rayResponse_volterra hQ hf hm hbf u,rayResponse_volterra hQ hg hm hbg u]

theorem dimensionless_response_one (p : ℝ) :
    coefficientOne universalQ (firstPotential p) = fun u => curvature p*responseU u := by
  have hq : Continuous universalQ := by unfold universalQ; fun_prop
  have ha : Continuous qA := by unfold qA universalQ; fun_prop
  have hm := universal_moment_integrable 0
  have hma : IntegrableOn (momentDensity qA 0) (Ioi 0) := polynomial_exponential_moment (-2) 0 2
  have hb : BoundedOnRays (coefficientZero universalQ) :=
    rayResponse_bounded hq continuous_const hm bounded_one
  have hc : Continuous (coefficientZero universalQ) := terminalSolution_continuous hq hm
  obtain ⟨C,_,hC⟩ := hb 0
  let f := fun u => -rayVolterra qA (coefficientZero universalQ) u
  have hfc : Continuous f := (rayVolterra_continuous ha hc hma hC).neg
  have hfb : BoundedOnRays f := by
    unfold f
    simpa only [neg_one_mul] using bounded_const_mul (rayVolterra_bounded ha hc hma hb) (-1)
  rw [potential_decomposition]
  unfold coefficientOne responseU
  rw [show (fun u => -rayVolterra (fun s => curvature p*qA s) (coefficientZero universalQ) u) =
    (fun u => curvature p*f u) by funext u; rw [rayVolterra_scale_potential]; unfold f; ring]
  exact rayResponse_scale hq hfc hm hfb _

theorem dimensionless_response_two (p : ℝ) :
    coefficientTwo universalQ (firstPotential p) (secondPotential p) =
      fun u => (curvature p)^2*responseV u+curvature p*curvatureNext p*responseW u := by
  let a := curvature p
  let c := curvatureNext p
  let y0 := coefficientZero universalQ
  let U := responseU
  have hq : Continuous universalQ := by unfold universalQ; fun_prop
  have ha : Continuous qA := by unfold qA universalQ; fun_prop
  have hb : Continuous qB := by unfold qB universalQ; fun_prop
  have hc : Continuous qC := by unfold qC universalQ; fun_prop
  have hm := universal_moment_integrable 0
  have hma : IntegrableOn (momentDensity qA 0) (Ioi 0) := polynomial_exponential_moment (-2) 0 2
  have hmb : IntegrableOn (momentDensity qB 0) (Ioi 0) := polynomial_exponential_moment 2 0 4
  have hmc : IntegrableOn (momentDensity qC 0) (Ioi 0) := polynomial_exponential_moment (-(4/3)) 0 3
  obtain ⟨hy0,hby0,hU,hbU,_,_,_,_,_⟩ := actual_coefficients hq ha hb hm hma hmb
  change Continuous y0 at hy0
  change BoundedOnRays y0 at hby0
  change Continuous U at hU
  change BoundedOnRays U at hbU
  obtain ⟨C0,_,hC0⟩ := hby0 0
  obtain ⟨C1,_,hC1⟩ := hbU 0
  let f := fun u => -rayVolterra qA U u-rayVolterra qB y0 u
  let g := fun u => -rayVolterra qC y0 u
  have hf : Continuous f := (rayVolterra_continuous ha hU hma hC1).neg.sub
    (rayVolterra_continuous hb hy0 hmb hC0)
  have hg : Continuous g := (rayVolterra_continuous hc hy0 hmc hC0).neg
  have hbf : BoundedOnRays f := by
    have hh := bounded_const_mul (rayVolterra_bounded ha hU hma hbU) (-1)
    exact bounded_sub (by simpa only [neg_one_mul] using hh) (rayVolterra_bounded hb hy0 hmb hby0)
  have hbg : BoundedOnRays g := by
    simpa only [neg_one_mul] using bounded_const_mul (rayVolterra_bounded hc hy0 hmc hby0) (-1)
  unfold coefficientTwo responseV responseW
  rw [dimensionless_response_one,potential_decomposition,second_potential_decomposition]
  have he : (fun u => -rayVolterra (fun s => curvature p*qA s)
      (fun s => curvature p*responseU s) u-
      rayVolterra (fun s => (curvature p)^2*qB s+curvature p*curvatureNext p*qC s) y0 u)
      = fun u => a^2*f u+a*c*g u := by
    funext u
    change -rayVolterra (fun s => a*qA s) (fun s => a*U s) u-
      rayVolterra (fun s => a^2*qB s+a*c*qC s) y0 u = _
    rw [rayVolterra_scale_potential,rayVolterra_scale_input,
      rayVolterra_add_potential (Q:=fun s => a^2*qB s) (R:=fun s => a*c*qC s) (f:=y0)
        (continuous_const.mul hb) (continuous_const.mul hc) hy0
        (moment_scale hmb (a^2)) (moment_scale hmc (a*c)) hby0,
      rayVolterra_scale_potential,rayVolterra_scale_potential]
    unfold f g
    ring
  change rayResponse universalQ (fun u => -rayVolterra (fun s => curvature p*qA s)
    (fun s => curvature p*responseU s) u-
      rayVolterra (fun s => (curvature p)^2*qB s+curvature p*curvatureNext p*qC s) y0 u) = _
  rw [he,rayResponse_add (f:=fun s => a^2*f s) (g:=fun s => a*c*g s) hq
    (continuous_const.mul hf) (continuous_const.mul hg) hm (bounded_const_mul hbf _) (bounded_const_mul hbg _)]
  rw [rayResponse_scale hq hf hm hbf,rayResponse_scale hq hg hm hbg]
  rfl

#print axioms potential_decomposition
#print axioms second_potential_decomposition
#print axioms rayVolterra_scale_potential
#print axioms rayVolterra_scale_input
#print axioms rayResponse_scale
#print axioms rayResponse_add
#print axioms dimensionless_response_one
#print axioms dimensionless_response_two

noncomputable def Croot (u : ℝ) : ℝ := responseU u/terminalVelocity universalQ u
noncomputable def Kroot2 (u : ℝ) : ℝ :=
  (Croot u*deriv responseU u-responseV u)/terminalVelocity universalQ u
noncomputable def Kroot3 (u : ℝ) : ℝ := -responseW u/terminalVelocity universalQ u

/-- The derivative of the universal first response is actual, via the
p=2 specialization of the already differentiated coefficient. -/
theorem responseU_differentiable (u : ℝ) : DifferentiableAt ℝ responseU u := by
  have he : responseU = fun t => 2*coefficientOne universalQ (firstPotential 2) t := by
    funext t
    have h := congrFun (dimensionless_response_one 2) t
    norm_num [curvature] at h
    linarith
  rw [he]
  exact ((physical_coefficient_derivatives 2 u).1.differentiableAt.const_mul 2)

/-- Dimensionless coefficients independent of the physical exponent.
This is the exact factorization r1=−a C, r2=a²K2+a c K3, not a fit. -/
theorem physical_root_coefficient_form (p u : ℝ) (hd : terminalVelocity universalQ u≠0) :
    -coefficientOne universalQ (firstPotential p) u/terminalVelocity universalQ u =
      -curvature p*Croot u ∧
    -(deriv (coefficientOne universalQ (firstPotential p)) u*
      (-coefficientOne universalQ (firstPotential p) u/terminalVelocity universalQ u)+
      coefficientTwo universalQ (firstPotential p) (secondPotential p) u)/terminalVelocity universalQ u =
      (curvature p)^2*Kroot2 u+curvature p*curvatureNext p*Kroot3 u := by
  have hder : deriv (coefficientOne universalQ (firstPotential p)) u =
      curvature p*deriv responseU u := by
    rw [dimensionless_response_one]
    exact ((responseU_differentiable u).hasDerivAt.const_mul (curvature p)).deriv
  rw [hder,dimensionless_response_one,dimensionless_response_two]
  simp only [Kroot2,Kroot3,Croot]
  constructor
  · ring
  · field_simp [hd]
    ring

theorem actual_p_one_root_coefficients (u : ℝ) (hd : terminalVelocity universalQ u≠0) :
    -coefficientOne universalQ (firstPotential 1) u/terminalVelocity universalQ u=0 ∧
    -(deriv (coefficientOne universalQ (firstPotential 1)) u*
      (-coefficientOne universalQ (firstPotential 1) u/terminalVelocity universalQ u)+
      coefficientTwo universalQ (firstPotential 1) (secondPotential 1) u)/terminalVelocity universalQ u=0 := by
  obtain ⟨h1,h2⟩ := physical_root_coefficient_form 1 u hd
  exact ⟨h1.trans (by norm_num [curvature]),h2.trans (by norm_num [curvature])⟩

#print axioms responseU_differentiable
#print axioms physical_root_coefficient_form
#print axioms actual_p_one_root_coefficients

/-- Every actual Volterra term vanishes at the terminal end, using the
same weighted moment as the certified response construction. -/
theorem rayVolterra_tendsto_zero {Q f : ℝ → ℝ} (hQ : Continuous Q) (hf : Continuous f)
    {a : ℝ} (hm : IntegrableOn (momentDensity Q a) (Ioi a))
    (hb : BoundedOnRays f) : Tendsto (rayVolterra Q f) atTop (𝓝 0) := by
  obtain ⟨C,hC,hbC⟩ := hb a
  have ht : Tendsto (rayMoment Q a) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero (f:=momentDensity Q a) tendsto_id
  have hlim : Tendsto (fun u => C*rayMoment Q a u) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hlim
  filter_upwards [eventually_ge_atTop a] with u hu
  have h := (ray_iterate_factorial hQ hf hm hbC 1).2 u hu
  simpa [rayIterate,Real.norm_eq_abs] using h

/-- An exact terminal Wronskian integral, now with the forcing and
terminal limits explicit. The actual response equations below supply
all these premises. -/
theorem forced_wronskian_ray {b db x dx F : ℝ → ℝ}
    (hW : ∀ t, HasDerivAt (wronskian b db x dx) (-F t) t)
    (hF : Continuous F) {a : ℝ} (hm : IntegrableOn F (Ioi a))
    (hb : Tendsto b atTop (𝓝 1)) (hdb : Tendsto db atTop (𝓝 0))
    (hx : Tendsto x atTop (𝓝 0)) (hdx : Tendsto dx atTop (𝓝 0))
    (u : ℝ) : wronskian b db x dx u=rayTail F u := by
  let H := fun t => wronskian b db x dx t-rayTail F t
  have hder (t : ℝ) : HasDerivAt H 0 t := by
    have hd := (hW t).sub (rayTail_hasDerivAt hF hm t)
    change HasDerivAt H (-F t - -F t) t at hd
    simpa only [sub_self] using hd
  have hconst (t : ℝ) : H t=H u := by
    have hh := radial_mvt (df:=fun _ => 0) hder (a:=u) (x:=t) (C:=0)
      (fun _ _ => by norm_num)
    have hh' : |H t-H u| ≤ 0 := by simpa only [zero_mul] using hh
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hh' (abs_nonneg _)))
  have hWlim : Tendsto (wronskian b db x dx) atTop (𝓝 0) := by
    unfold wronskian
    simpa only [one_mul,mul_zero,sub_zero] using (hb.mul hdx).sub (hdb.mul hx)
  have hTail : Tendsto (rayTail F) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero (f:=F) tendsto_id
  have hlim : Tendsto H atTop (𝓝 0) := by
    simpa only [sub_zero] using hWlim.sub hTail
  have he : H=fun _ => H u := funext hconst
  rw [he] at hlim
  have hz : H u=0 := tendsto_nhds_unique tendsto_const_nhds hlim
  exact sub_eq_zero.mp (show H u=0 from hz)

/-- Coefficient values and derivatives for the actual physical family:
two Wronskians and the derivative needed in the second-order root. -/
theorem physical_response_wronskians (p u : ℝ) :
    let q0 := universalQ
    let q1 := firstPotential p
    let q2 := secondPotential p
    let y0 := coefficientZero q0
    let y1 := coefficientOne q0 q1
    let y2 := coefficientTwo q0 q1 q2
    let d0 := terminalVelocity q0
    let d1 := fun t => rayTail (fun s => q0 s*y1 s) t+rayTail (fun s => q1 s*y0 s) t
    let d2 := fun t => rayTail (fun s => q0 s*y2 s) t+rayTail (fun s => q1 s*y1 s) t+
      rayTail (fun s => q2 s*y0 s) t
    wronskian y0 d0 y1 d1 u=rayTail (fun s => q1 s*(y0 s)^2) u ∧
    wronskian y0 d0 y2 d2 u=rayTail (fun s => q1 s*y0 s*y1 s+q2 s*(y0 s)^2) u ∧
    deriv y1 u=d1 u := by
  dsimp only
  let q0 := universalQ
  let q1 := firstPotential p
  let q2 := secondPotential p
  let y0 := coefficientZero q0
  let y1 := coefficientOne q0 q1
  let y2 := coefficientTwo q0 q1 q2
  let d0 := terminalVelocity q0
  let d1 := fun t => rayTail (fun s => q0 s*y1 s) t+rayTail (fun s => q1 s*y0 s) t
  let d2 := fun t => rayTail (fun s => q0 s*y2 s) t+rayTail (fun s => q1 s*y1 s) t+
    rayTail (fun s => q2 s*y0 s) t
  have hq0 : Continuous q0 := by unfold q0 universalQ; fun_prop
  have hq1 : Continuous q1 := by unfold q1 firstPotential exponentA universalQ; fun_prop
  have hq2 : Continuous q2 := by unfold q2 secondPotential exponentA exponentB universalQ; fun_prop
  have hm0 : IntegrableOn (momentDensity q0 0) (Ioi 0) := universal_moment_integrable 0
  have hm1 : IntegrableOn (momentDensity q1 0) (Ioi 0) := firstPotential_moment p 0
  have hm2 : IntegrableOn (momentDensity q2 0) (Ioi 0) := secondPotential_moment p 0
  obtain ⟨hy0,hb0,hy1,hb1,hy2,hb2,_,he1,he2⟩ := actual_coefficients hq0 hq1 hq2 hm0 hm1 hm2
  have hd0 (t : ℝ) : HasDerivAt y0 (d0 t) t := (terminalSolution_ode hq0 hm0 t).1
  have hd0' (t : ℝ) : HasDerivAt d0 (-q0 t*y0 t) t := (terminalSolution_ode hq0 hm0 t).2
  have hd1 (t : ℝ) : HasDerivAt y1 (d1 t) t := (physical_coefficient_derivatives p t).1
  have hd1' (t : ℝ) : HasDerivAt d1 (-(q0 t*y1 t+q1 t*y0 t)) t := (physical_coefficient_derivatives p t).2.1
  have hd2 (t : ℝ) : HasDerivAt y2 (d2 t) t := (physical_coefficient_derivatives p t).2.2
  obtain ⟨C0,hC0,hBC0⟩ := hb0 0
  obtain ⟨C1,hC1,hBC1⟩ := hb1 0
  obtain ⟨C2,_,hBC2⟩ := hb2 0
  have hTail02 := (rayVolterra_factors hq0 hy2 hm0 hBC2).2
  have hTail11 := (rayVolterra_factors hq1 hy1 hm1 hBC1).2
  have hTail20 := (rayVolterra_factors hq2 hy0 hm2 hBC0).2
  have hd2' (t : ℝ) : HasDerivAt d2 (-(q0 t*y2 t+q1 t*y1 t+q2 t*y0 t)) t := by
    convert (((rayTail_hasDerivAt (hq0.mul hy2) (hTail02 0) t).add
      (rayTail_hasDerivAt (hq1.mul hy1) (hTail11 0) t)).add
      (rayTail_hasDerivAt (hq2.mul hy0) (hTail20 0) t)) using 1
    simp only [Pi.mul_apply]
    ring
  have hW1 (t : ℝ) : HasDerivAt (wronskian y0 d0 y1 d1)
      (-(q1 t*(y0 t)^2)) t := by
    convert ((hd0 t).mul (hd1' t)).sub ((hd0' t).mul (hd1 t)) using 1
    · rfl
    · ring
  have hW2 (t : ℝ) : HasDerivAt (wronskian y0 d0 y2 d2)
      (-(q1 t*y0 t*y1 t+q2 t*(y0 t)^2)) t := by
    convert ((hd0 t).mul (hd2' t)).sub ((hd0' t).mul (hd2 t)) using 1
    · rfl
    · ring
  have hF1 : Continuous (fun s => q1 s*(y0 s)^2) := hq1.mul (hy0.pow 2)
  have hF2 : Continuous (fun s => q1 s*y0 s*y1 s+q2 s*(y0 s)^2) :=
    ((hq1.mul hy0).mul hy1).add (hq2.mul (hy0.pow 2))
  have hsq (s : ℝ) (hs : 0 ≤ s) : |(y0 s)^2| ≤ C0^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hBC0 s hs) _
  have hF1m := integrable_bounded_mul hq1 (hy0.pow 2) (moment_implies_integrable hq1 hm1) hsq
  have hF2m0 : IntegrableOn (fun s => q1 s*y0 s*y1 s) (Ioi 0) :=
    integrable_bounded_mul (hq1.mul hy0) hy1 ((rayVolterra_factors hq1 hy0 hm1 hBC0).2 0) hBC1
  have hF2m1 := integrable_bounded_mul hq2 (hy0.pow 2) (moment_implies_integrable hq2 hm2) hsq
  have hF2m : IntegrableOn (fun s => q1 s*y0 s*y1 s+q2 s*(y0 s)^2) (Ioi 0) := hF2m0.add hF2m1
  have hy0lim := terminalSolution_tendsto_one hq0 hm0
  have hd0lim := terminalVelocity_tendsto_zero q0
  have hy1lim : Tendsto y1 atTop (𝓝 0) := by
    have he : y1 = fun s => -rayVolterra q0 y1 s-rayVolterra q1 y0 s := by funext s; linarith [he1 s]
    rw [he]
    simpa only [neg_zero,sub_zero] using ((rayVolterra_tendsto_zero hq0 hy1 hm0 hb1).neg.sub
      (rayVolterra_tendsto_zero hq1 hy0 hm1 hb0))
  have hy2lim : Tendsto y2 atTop (𝓝 0) := by
    have he : y2 = fun s => -rayVolterra q0 y2 s-rayVolterra q1 y1 s-rayVolterra q2 y0 s := by funext s; linarith [he2 s]
    rw [he]
    simpa only [neg_zero,sub_zero] using (((rayVolterra_tendsto_zero hq0 hy2 hm0 hb2).neg.sub
      (rayVolterra_tendsto_zero hq1 hy1 hm1 hb1)).sub (rayVolterra_tendsto_zero hq2 hy0 hm2 hb0))
  have hd1lim : Tendsto d1 atTop (𝓝 0) := by
    unfold d1 rayTail
    simpa only [zero_add,id_eq] using
      ((tendsto_integral_Ioi_zero (f:=fun s => q0 s*y1 s) tendsto_id).add
        (tendsto_integral_Ioi_zero (f:=fun s => q1 s*y0 s) tendsto_id))
  have hd2lim : Tendsto d2 atTop (𝓝 0) := by
    unfold d2 rayTail
    simpa only [zero_add,id_eq] using
      (((tendsto_integral_Ioi_zero (f:=fun s => q0 s*y2 s) tendsto_id).add
        (tendsto_integral_Ioi_zero (f:=fun s => q1 s*y1 s) tendsto_id)).add
        (tendsto_integral_Ioi_zero (f:=fun s => q2 s*y0 s) tendsto_id))
  exact ⟨forced_wronskian_ray hW1 hF1 hF1m hy0lim hd0lim hy1lim hd1lim u,
    forced_wronskian_ray hW2 hF2 hF2m hy0lim hd0lim hy2lim hd2lim u,(hd1 u).deriv⟩

/-- Explicit integral formula for first and second response values at the
universal root. The sign of both terms follows from the actual terminal
Wronskian, not from an assumed Green function. -/
theorem response_values_at_root (p u : ℝ) (hz : terminalSolution universalQ u=0)
    (hd : terminalVelocity universalQ u≠0) :
    let d := terminalVelocity universalQ u
    let y0 := coefficientZero universalQ
    let y1 := coefficientOne universalQ (firstPotential p)
    let y2 := coefficientTwo universalQ (firstPotential p) (secondPotential p)
    y1 u/d = -rayTail (fun s => firstPotential p s*(y0 s)^2) u/d^2 ∧
    y2 u/d = -rayTail (fun s => firstPotential p s*y0 s*y1 s+secondPotential p s*(y0 s)^2) u/d^2 := by
  dsimp only
  obtain ⟨h1,h2,_⟩ := physical_response_wronskians p u
  unfold wronskian at h1 h2
  change coefficientZero universalQ u=0 at hz
  simp only [hz,zero_mul,zero_sub] at h1 h2
  constructor
  · field_simp [hd]
    linarith
  · have he : (fun s => firstPotential p s*coefficientZero universalQ s*coefficientOne universalQ (firstPotential p) s+
          secondPotential p s*(coefficientZero universalQ s)^2) =
        (fun s => coefficientZero universalQ s*(firstPotential p s*coefficientOne universalQ (firstPotential p) s+
          coefficientZero universalQ s*secondPotential p s)) := by funext s; ring
    rw [he] at h2
    field_simp [hd]
    linarith

#print axioms rayVolterra_tendsto_zero
#print axioms forced_wronskian_ray
#print axioms physical_response_wronskians
#print axioms response_values_at_root

/-- Exact first and second root coefficients in Wronskian integral form. -/
theorem root_integral_coefficients (p u : ℝ) (hz : terminalSolution universalQ u=0)
    (hd : terminalVelocity universalQ u≠0) :
    let d := terminalVelocity universalQ u
    let y0 := coefficientZero universalQ
    let y1 := coefficientOne universalQ (firstPotential p)
    let y2 := coefficientTwo universalQ (firstPotential p) (secondPotential p)
    let I1 := rayTail (fun s => firstPotential p s*(y0 s)^2) u
    let I2 := rayTail (fun s => firstPotential p s*y0 s*y1 s+secondPotential p s*(y0 s)^2) u
    (-y1 u/d=I1/d^2) ∧
    -(deriv y1 u*(-y1 u/d)+y2 u)/d=I2/d^2-deriv y1 u*(I1/d^2)/d := by
  dsimp only
  obtain ⟨h1,h2⟩ := response_values_at_root p u hz hd
  have hr1 : -coefficientOne universalQ (firstPotential p) u/terminalVelocity universalQ u =
      rayTail (fun s => firstPotential p s*(coefficientZero universalQ s)^2) u /
        (terminalVelocity universalQ u)^2 := by
    simpa only [neg_div,neg_neg] using congrArg Neg.neg h1
  refine ⟨hr1,?_⟩
  rw [hr1]
  simp only [neg_add,add_div,neg_div]
  rw [h2]
  ring

/-- Exact splitting of the Wronskian integrals into the quartic,
iterated first correction, and cross-curvature charges. Every term
is an actual convergent integral on the universal profile. -/
theorem dimensionless_integral_split (p u : ℝ) :
    let a := curvature p
    let c := curvatureNext p
    let y0 := coefficientZero universalQ
    let y1 := coefficientOne universalQ (firstPotential p)
    let I_A := rayTail (fun s => qA s*(y0 s)^2) u
    let I_B := rayTail (fun s => qA s*y0 s*responseU s+qB s*(y0 s)^2) u
    let I_C := rayTail (fun s => qC s*(y0 s)^2) u
    rayTail (fun s => firstPotential p s*(y0 s)^2) u=a*I_A ∧
    rayTail (fun s => firstPotential p s*y0 s*y1 s+secondPotential p s*(y0 s)^2) u=
      a^2*I_B+a*c*I_C := by
  dsimp only
  let a := curvature p
  let c := curvatureNext p
  let y0 := coefficientZero universalQ
  let U := responseU
  have hq0 : Continuous universalQ := by unfold universalQ; fun_prop
  have ha : Continuous qA := by unfold qA universalQ; fun_prop
  have hb : Continuous qB := by unfold qB universalQ; fun_prop
  have hc : Continuous qC := by unfold qC universalQ; fun_prop
  have hm := universal_moment_integrable u
  have hma : IntegrableOn (momentDensity qA u) (Ioi u) := polynomial_exponential_moment (-2) u 2
  have hmb : IntegrableOn (momentDensity qB u) (Ioi u) := polynomial_exponential_moment 2 u 4
  have hmc : IntegrableOn (momentDensity qC u) (Ioi u) := polynomial_exponential_moment (-(4/3)) u 3
  obtain ⟨hy0,hby0,hU,hbU,_,_,_,_,_⟩ := actual_coefficients hq0 ha hb hm hma hmb
  obtain ⟨C0,_,hC0⟩ := hby0 u
  obtain ⟨C1,_,hC1⟩ := hbU u
  have hsq (s : ℝ) (hs : u ≤ s) : |(y0 s)^2| ≤ C0^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC0 s hs) _
  have hIB0 : IntegrableOn (fun s => qA s*y0 s*U s) (Ioi u) :=
    integrable_bounded_mul (ha.mul hy0) hU ((rayVolterra_factors ha hy0 hma hC0).2 u) hC1
  have hIB1 : IntegrableOn (fun s => qB s*(y0 s)^2) (Ioi u) :=
    integrable_bounded_mul hb (hy0.pow 2) (moment_implies_integrable hb hmb) hsq
  have hIC : IntegrableOn (fun s => qC s*(y0 s)^2) (Ioi u) :=
    integrable_bounded_mul hc (hy0.pow 2) (moment_implies_integrable hc hmc) hsq
  constructor
  · rw [potential_decomposition]
    unfold rayTail
    rw [show (fun s => a*qA s*(y0 s)^2) = (fun s => a*(qA s*(y0 s)^2)) by funext s; ring]
    rw [integral_const_mul]
  · rw [dimensionless_response_one,potential_decomposition,second_potential_decomposition]
    unfold rayTail
    have he : (fun s => a*qA s*y0 s*(a*U s)+(a^2*qB s+a*c*qC s)*(y0 s)^2) =
        (fun s => a^2*(qA s*y0 s*U s+qB s*(y0 s)^2)+(a*c)*(qC s*(y0 s)^2)) := by
      funext s
      ring
    change (∫ s in Ioi u, a*qA s*y0 s*(a*U s)+(a^2*qB s+a*c*qC s)*(y0 s)^2)=_
    rw [he]
    have hi := integral_add ((hIB0.add hIB1).const_mul (a^2)) (hIC.const_mul (a*c))
    simp only [Pi.add_apply] at hi
    rw [hi,integral_const_mul,integral_const_mul]

/-- The dimensionless root correction is a sum of exact integrals,
with no numerical evaluation or Bessel-function import. -/
theorem dimensionless_root_integrals (p u : ℝ) (hz : terminalSolution universalQ u=0)
    (hd : terminalVelocity universalQ u≠0) :
    let a := curvature p
    let c := curvatureNext p
    let d := terminalVelocity universalQ u
    let y0 := coefficientZero universalQ
    let y1 := coefficientOne universalQ (firstPotential p)
    let y2 := coefficientTwo universalQ (firstPotential p) (secondPotential p)
    let I_A := rayTail (fun s => qA s*(y0 s)^2) u
    let I_B := rayTail (fun s => qA s*y0 s*responseU s+qB s*(y0 s)^2) u
    let I_C := rayTail (fun s => qC s*(y0 s)^2) u
    (-y1 u/d = a*I_A/d^2) ∧
    -(deriv y1 u*(-y1 u/d)+y2 u)/d =
      a^2*(I_B/d^2-deriv responseU u*I_A/d^3)+a*c*I_C/d^2 := by
  dsimp only
  obtain ⟨h1,h2⟩ := root_integral_coefficients p u hz hd
  obtain ⟨hA,hB⟩ := dimensionless_integral_split p u
  have hder : deriv (coefficientOne universalQ (firstPotential p)) u =
      curvature p*deriv responseU u := by
    rw [dimensionless_response_one]
    exact ((responseU_differentiable u).hasDerivAt.const_mul (curvature p)).deriv
  rw [hA] at h1
  rw [hA,hB,hder] at h2
  refine ⟨h1,?_⟩
  rw [hder]
  calc
    _ = _ := h2
    _ = _ := by ring

#print axioms root_integral_coefficients
#print axioms dimensionless_integral_split
#print axioms dimensionless_root_integrals

end Svyable.AgingSpring
