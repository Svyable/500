/-
Copyright 2026 Sven Hardy Benson
Licensed under the Apache License, Version 2.0.
Actual physical weighted majorants and uniform response.
-/
module
public import PhysicalTaylorBounds

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Svyable.AgingSpring

open Set MeasureTheory

/-- Polynomial times universal exponential has a finite weighted
moment on every finite-start ray. -/
theorem polynomial_exponential_moment (c a : ℝ) (n : Nat) :
    IntegrableOn (momentDensity (fun u => c*u^n*universalQ u) a) (Ioi a) := by
  have hcont : Continuous (fun u : ℝ => c*u^n*universalQ u) := by
    unfold universalQ; fun_prop
  have hMcont := momentDensity_continuous hcont a
  have hGamma : IntegrableOn (fun u : ℝ => u^(n+1)*Real.exp (-2*u)) (Ioi 0) := by
    simpa only [Real.rpow_natCast,Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=((n+1:Nat):ℝ)) (b:=2)
        (by linarith [show 0 ≤ ((n+1:Nat):ℝ) by positivity]) (by norm_num) (by norm_num)
  have htail : IntegrableOn (momentDensity (fun u => c*u^n*universalQ u) a) (Ioi (max a 1)) := by
    have hdom := (hGamma.mono_set (Ioi_subset_Ioi (zero_le_one.trans (le_max_right a 1)))).const_mul ((1+|a|)*|c|)
    apply hdom.mono' hMcont.aestronglyMeasurable
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    exact ae_of_all _ (fun u hu => by
      have hua := (le_max_left a 1).trans hu.le
      have hu1 := (le_max_right a 1).trans hu.le
      have hu0 := zero_le_one.trans hu1
      have hwt : u-a ≤ (1+|a|)*u := by nlinarith [neg_le_abs a,mul_nonneg (abs_nonneg a) (sub_nonneg.mpr hu1)]
      change ‖(u-a)*|c*u^n*universalQ u|‖ ≤ _
      unfold universalQ
      rw [Real.norm_eq_abs,abs_mul,abs_abs,abs_of_nonneg (sub_nonneg.mpr hua),
        abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hu0 _),abs_of_nonneg (Real.exp_pos _).le]
      calc
        _ ≤ ((1+|a|)*u)*(|c| * u^n*Real.exp (-2*u)) :=
          mul_le_mul_of_nonneg_right hwt (by positivity)
        _ = _ := by rw [pow_succ]; ring)
  exact integrable_ray_all hMcont htail a

#print axioms polynomial_exponential_moment

theorem firstPotential_moment (p a : ℝ) :
    IntegrableOn (momentDensity (firstPotential p) a) (Ioi a) := by
  have he : firstPotential p = fun u => (-2*(p-1)/p)*u^2*universalQ u := by
    funext u
    unfold firstPotential exponentA
    ring
  rw [he]
  exact polynomial_exponential_moment _ _ _

/-- Weighted moment subadditivity directly under the integral. -/
theorem momentDensity_add_integrable {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {a : ℝ} (hMf : IntegrableOn (momentDensity f a) (Ioi a))
    (hMg : IntegrableOn (momentDensity g a) (Ioi a)) :
    IntegrableOn (momentDensity (fun u => f u+g u) a) (Ioi a) := by
  apply (hMf.add hMg).mono' (momentDensity_continuous (hf.add hg) a).aestronglyMeasurable
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  exact ae_of_all _ (fun u hu => by
    unfold momentDensity
    rw [Real.norm_eq_abs,abs_mul,abs_abs,abs_of_nonneg (sub_nonneg.mpr hu.le),Pi.add_apply]
    exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) (sub_nonneg.mpr hu.le)).trans_eq (by simp only [Pi.add_apply]; ring))

theorem secondPotential_moment (p a : ℝ) :
    IntegrableOn (momentDensity (secondPotential p) a) (Ioi a) := by
  let c := (2*(p-1)/p)^2/2
  let d := -(4/3)*(p-1)*(p-2)/p^2
  let f := fun u => c*u^4*universalQ u
  let g := fun u => d*u^3*universalQ u
  have he : secondPotential p = fun u => f u+g u := by
    funext u
    unfold secondPotential exponentA exponentB f g c d
    ring
  rw [he]
  have hf : Continuous f := by unfold f universalQ; fun_prop
  have hg : Continuous g := by unfold g universalQ; fun_prop
  exact momentDensity_add_integrable hf hg (polynomial_exponential_moment c a 4)
    (polynomial_exponential_moment d a 3)

#print axioms firstPotential_moment
#print axioms momentDensity_add_integrable
#print axioms secondPotential_moment

/-- Exact physical response expansion, uniformly on every finite-start
ray, once the explicit Lagrange-envelope theorem has been established. -/
theorem physical_response_expansion {p : ℝ} (hp : 0<p) (a : ℝ) :
    ∃ H>0, H ≤ 1 ∧ ∃ C ≥ 0,
      ∀ h u : ℝ, 0<h → h ≤ H → a ≤ u →
        |physicalResponseApprox h (coefficientZero universalQ)
          (coefficientOne universalQ (firstPotential p))
          (coefficientTwo universalQ (firstPotential p) (secondPotential p)) u -
          terminalSolution (physicalQ p h) u| ≤ C*h^3 := by
  let q0 := universalQ
  let q1 := firstPotential p
  let q2 := secondPotential p
  let y0 := coefficientZero q0
  let y1 := coefficientOne q0 q1
  let y2 := coefficientTwo q0 q1 q2
  have hq0 : Continuous q0 := by unfold q0 universalQ; fun_prop
  have hq1 : Continuous q1 := by unfold q1 firstPotential exponentA universalQ; fun_prop
  have hq2 : Continuous q2 := by unfold q2 secondPotential exponentA exponentB universalQ; fun_prop
  have hm0 : IntegrableOn (momentDensity q0 a) (Ioi a) := universal_moment_integrable a
  have hm1 : IntegrableOn (momentDensity q1 a) (Ioi a) := firstPotential_moment p a
  have hm2 : IntegrableOn (momentDensity q2 a) (Ioi a) := secondPotential_moment p a
  obtain ⟨hy0,hb0,hy1,hb1,hy2,hb2,he0,he1,he2⟩ := actual_coefficients hq0 hq1 hq2 hm0 hm1 hm2
  obtain ⟨C0,hC0,hby0⟩ := hb0 a
  obtain ⟨C1,hC1,hby1⟩ := hb1 a
  obtain ⟨C2,hC2,hby2⟩ := hb2 a
  obtain ⟨H,hH,hH1,E,hE,hrem⟩ := physical_taylor_weighted hp a
  let M0 := rayMoment q0 a a
  let M1 := rayMoment q1 a a
  let M2 := rayMoment q2 a a
  have hM0 : 0 ≤ M0 := setIntegral_nonneg measurableSet_Ioi (fun u hu => mul_nonneg (sub_nonneg.mpr hu.le) (abs_nonneg _))
  have hM1 : 0 ≤ M1 := setIntegral_nonneg measurableSet_Ioi (fun u hu => mul_nonneg (sub_nonneg.mpr hu.le) (abs_nonneg _))
  have hM2 : 0 ≤ M2 := setIntegral_nonneg measurableSet_Ioi (fun u hu => mul_nonneg (sub_nonneg.mpr hu.le) (abs_nonneg _))
  let M := M0+M1+M2+E
  let B := C2*M1+C1*M2+C2*M2+(C0+C1+C2)*E
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨H,hH,hH1,B*Real.exp M,by positivity,?_⟩
  intro h u hh hhH hu
  let Q := physicalQ p h
  let D := physicalRemainder p h
  have hh1 := hhH.trans hH1
  have hh2 : h^2 ≤ 1 := by nlinarith [mul_nonneg hh.le (sub_nonneg.mpr hh1)]
  have hh3 : h^3 ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg h) (sub_nonneg.mpr hh1)]
  have hh4 : h^4 ≤ h^3 := by nlinarith [mul_nonneg (show 0 ≤ h^3 by positivity) (sub_nonneg.mpr hh1)]
  have hQ : Continuous Q := physicalQ_continuous p h hp
  have hD : Continuous D := hQ.sub ((hq0.add (continuous_const.mul hq1)).add (continuous_const.mul hq2))
  have hmQ := physicalQ_moment hp hh.le hh1 a
  obtain ⟨hmD,hMD⟩ := hrem h hh hhH
  change rayMoment D a a ≤ E*h^3 at hMD
  have hdecomp : Q = fun s => q0 s+h*q1 s+h^2*q2 s+D s := by
    funext s
    unfold D physicalRemainder physicalPolynomial q0 q1 q2 Q
    ring
  have hMQ : rayMoment Q a a ≤ M := by
    have hsum : IntegrableOn (fun s => momentDensity q0 a s+momentDensity q1 a s+
      momentDensity q2 a s+momentDensity D a s) (Ioi a) := ((hm0.add hm1).add hm2).add hmD
    have hdom (s : ℝ) (hs : s∈Ioi a) :
        momentDensity Q a s ≤ momentDensity q0 a s+momentDensity q1 a s+
          momentDensity q2 a s+momentDensity D a s := by
      have habs : |Q s| ≤ |q0 s|+|q1 s|+|q2 s|+|D s| := by
        rw [hdecomp]
        calc
          _ ≤ |q0 s+h*q1 s+h^2*q2 s|+|D s| := abs_add_le _ _
          _ ≤ |q0 s+h*q1 s|+|h^2*q2 s|+|D s| := add_le_add (abs_add_le _ _) le_rfl
          _ ≤ |q0 s|+|h*q1 s|+|h^2*q2 s|+|D s| := by linarith [abs_add_le (q0 s) (h*q1 s)]
          _ ≤ _ := by
            rw [abs_mul,abs_mul,abs_of_nonneg hh.le,abs_of_nonneg (sq_nonneg h)]
            nlinarith [mul_le_mul_of_nonneg_right hh1 (abs_nonneg (q1 s)),mul_le_mul_of_nonneg_right hh2 (abs_nonneg (q2 s))]
      unfold momentDensity
      exact (mul_le_mul_of_nonneg_left habs (sub_nonneg.mpr hs.le)).trans_eq (by ring)
    have hI := setIntegral_mono_on hmQ hsum measurableSet_Ioi hdom
    have hi1 := integral_add ((hm0.add hm1).add hm2) hmD
    have hi2 := integral_add (hm0.add hm1) hm2
    have hi3 := integral_add hm0 hm1
    simp only [Pi.add_apply] at hi1 hi2 hi3
    rw [hi1,hi2,hi3] at hI
    change rayMoment Q a a ≤ M0+M1+M2+rayMoment D a a at hI
    dsimp only [M]
    nlinarith [mul_le_mul_of_nonneg_left hh3 hE]
  have hMQ' : rayMoment Q a u ≤ M := by
    have hpos (s : ℝ) (hs : a ≤ s) : 0 ≤ momentDensity Q a s :=
      mul_nonneg (sub_nonneg.mpr hs) (abs_nonneg _)
    exact (rayTail_le (momentDensity_continuous hQ a) hmQ hpos hu).trans hMQ
  have hErr := actual_second_order_error hQ hq0 hq1 hq2 hD hy0 hy1 hy2 continuous_const
    hmQ hm0 hm1 hm2 hmD hb0 hb1 hb2 bounded_one h hdecomp he0 he1 he2
    hC0 hC1 hC2 hby0 hby1 hby2 hu
  change ‖physicalResponseApprox h y0 y1 y2 u-terminalSolution Q u‖ ≤ (|h|^3*(C2*M1+C1*M2)+|h|^4*C2*M2+
      (C0+|h| * C1+|h|^2*C2)*rayMoment D a a)*Real.exp (rayMoment Q a u) at hErr
  rw [Real.norm_eq_abs,abs_of_nonneg hh.le] at hErr
  have hMDpos : 0 ≤ rayMoment D a a := setIntegral_nonneg measurableSet_Ioi (fun s hs => mul_nonneg (sub_nonneg.mpr hs.le) (abs_nonneg _))
  have hprice : C0+h*C1+h^2*C2 ≤ C0+C1+C2 := by nlinarith [mul_le_mul_of_nonneg_right hh1 hC1,mul_le_mul_of_nonneg_right hh2 hC2]
  have hsum : h^3*(C2*M1+C1*M2)+h^4*C2*M2+
      (C0+h*C1+h^2*C2)*rayMoment D a a ≤ h^3*B := by
    dsimp only [B]
    have hlast := mul_le_mul hprice hMD hMDpos (by positivity : 0 ≤ C0+C1+C2)
    nlinarith [mul_le_mul_of_nonneg_right hh4 (mul_nonneg hC2 hM2)]
  change |physicalResponseApprox h y0 y1 y2 u-terminalSolution Q u| ≤ (B*Real.exp M)*h^3
  calc
    _ ≤ _ := hErr
    _ ≤ (h^3*B)*Real.exp M :=
      mul_le_mul hsum (Real.exp_le_exp.mpr hMQ') (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

#print axioms physical_response_expansion

end Svyable.AgingSpring
