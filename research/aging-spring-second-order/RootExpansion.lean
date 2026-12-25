/-
Copyright 2026 Sven Hardy Benson
Licensed under the Apache License, Version 2.0.
Root pricing by a finite sequence of exact mean-value estimates.
-/
module
public import PhysicalRoot

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Svyable.AgingSpring
open Set MeasureTheory

/-- No global derivative bound is needed: charge the symmetric
interval of radius |x−a| only. -/
theorem radial_mvt {f df : ℝ → ℝ} (hder : ∀ t, HasDerivAt f (df t) t)
    {a x C : ℝ}
    (hb : ∀ t, |t-a| ≤ |x-a| → |df t| ≤ C) :
    |f x-f a| ≤ C*|x-a| := by
  let r := |x-a|
  let I := Icc (a-r) (a+r)
  have haI : a∈I := ⟨by dsimp [r]; linarith [abs_nonneg (x-a)],by dsimp [r]; linarith [abs_nonneg (x-a)]⟩
  have hxI : x∈I := by
    have h := abs_le.mp (le_rfl : |x-a| ≤ |x-a|)
    exact ⟨by dsimp [r]; linarith [h.1],by dsimp [r]; linarith [h.2]⟩
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (f:=f) (s:=I) (fun t _ => (hder t).differentiableAt)
    (fun t ht => by
      rw [(hder t).deriv,Real.norm_eq_abs]
      exact hb t (abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩))
    (convex_Icc _ _) haI hxI
  simpa only [Real.norm_eq_abs] using h

/-- Three radial mean-value estimates give exactly the local cubic
price needed at a zero of y''+Qy=0. -/
theorem zero_ode_taylor {y dy Q : ℝ → ℝ} {a R L M : ℝ}
    (hder : ∀ t, HasDerivAt y (dy t) t)
    (hder2 : ∀ t, HasDerivAt dy (-Q t*y t) t)
    (hy : y a=0) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hdy : ∀ t, |t-a| ≤ R → |dy t| ≤ L)
    (hQ : ∀ t, |t-a| ≤ R → |Q t| ≤ M)
    {x : ℝ} (hx : |x-a| ≤ R) :
    |y x-dy a*(x-a)| ≤ M*L*|x-a|^3 := by
  have hfirst (t : ℝ) (ht : |t-a| ≤ R) : |y t| ≤ L*|t-a| := by
    have h := radial_mvt hder (a:=a) (x:=t) (C:=L) (fun s hs => hdy s (hs.trans ht))
    simpa only [hy,sub_zero] using h
  have hsecond (t : ℝ) (ht : |t-a| ≤ R) : |dy t-dy a| ≤ M*L*|t-a|^2 := by
    have h := radial_mvt hder2 (a:=a) (x:=t) (C:=M*L*|t-a|)
      (fun s hs => by
        rw [abs_mul,abs_neg]
        calc
          _ ≤ M*(L*|s-a|) := mul_le_mul (hQ s (hs.trans ht)) (hfirst s (hs.trans ht))
            (abs_nonneg _) hM
          _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hs (mul_nonneg hM hL)])
    convert h using 1
    ring
  let f := fun t => y t-dy a*(t-a)
  have hf (t : ℝ) : HasDerivAt f (dy t-dy a) t := by
    unfold f
    convert (hder t).sub (((hasDerivAt_id t).sub_const a).const_mul (dy a)) using 1
    · funext z; rfl
    · simp
  have h := radial_mvt hf (a:=a) (x:=x) (C:=M*L*|x-a|^2) (fun t ht =>
    (hsecond t (ht.trans hx)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht _) (mul_nonneg hM hL)))
  unfold f at h
  simp only [hy,sub_self,mul_zero,sub_zero] at h
  convert h using 1
  ring

theorem first_order_response_taylor {y dy ddy : ℝ → ℝ} {a R M : ℝ}
    (hder : ∀ t, HasDerivAt y (dy t) t)
    (hder2 : ∀ t, HasDerivAt dy (ddy t) t)
    (hM : 0 ≤ M) (hb : ∀ t, |t-a| ≤ R → |ddy t| ≤ M)
    {x : ℝ} (hx : |x-a| ≤ R) :
    |y x-y a-dy a*(x-a)| ≤ M*|x-a|^2 := by
  let f := fun t => y t-dy a*(t-a)
  have hf (t : ℝ) : HasDerivAt f (dy t-dy a) t := by
    unfold f
    convert (hder t).sub (((hasDerivAt_id t).sub_const a).const_mul (dy a)) using 1
    · funext z; rfl
    · simp
  have hfirst (t : ℝ) (ht : |t-a| ≤ R) : |dy t-dy a| ≤ M*|t-a| :=
    radial_mvt hder2 (a:=a) (x:=t) (C:=M) (fun s hs => hb s (hs.trans ht))
  have h := radial_mvt hf (a:=a) (x:=x) (C:=M*|x-a|)
    (fun t ht => (hfirst t (ht.trans hx)).trans (mul_le_mul_of_nonneg_left ht hM))
  unfold f at h
  simp only [sub_self,mul_zero,sub_zero] at h
  rw [show y x-y a-dy a*(x-a)=(y x-dy a*(x-a))-y a by ring]
  exact h.trans_eq (by ring)

/-- Root residual is converted to displacement with the exact
second-order coefficients; no implicit function theorem is presumed. -/
theorem root_price {h δ d b c0 c2 E : ℝ} (hh : 0 < h) (hd : 0 < d)
    (_hE : 0 ≤ E) (hsmall : |h*b| ≤ d/2)
    (hres : |d*δ+h*c0+h*b*δ+h^2*c2| ≤ E*h^3) :
    |δ-(h*(-c0/d)+h^2*(-(b*(-c0/d)+c2)/d))| ≤ (2*(E+|b*(-(b*(-c0/d)+c2)/d)|)/d)*h^3 := by
  let r1 := -c0/d
  let r2 := -(b*r1+c2)/d
  have hr1 : d*r1+c0=0 := by dsimp [r1]; field_simp; ring
  have hr2 : d*r2+b*r1+c2=0 := by dsimp only [r2]; field_simp; ring
  have hden : d/2 ≤ d+h*b := by linarith [neg_le_abs (h*b)]
  have hdenpos : 0 < d+h*b := (by positivity : 0<d/2).trans_le hden
  have he : (d+h*b)*(δ-(h*r1+h^2*r2)) =
      (d*δ+h*c0+h*b*δ+h^2*c2)-h^3*b*r2 := by
    linear_combination -h*hr1-h^2*hr2
  have ha : |d+h*b| * |δ-(h*r1+h^2*r2)| ≤ (E+|b*r2|)*h^3 := by
    rw [← abs_mul,he]
    calc
      _ ≤ |d*δ+h*c0+h*b*δ+h^2*c2|+|h^3*b*r2| := by
        simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (d*δ+h*c0+h*b*δ+h^2*c2) (-(h^3*b*r2))
      _ ≤ _ := by rw [abs_mul,abs_mul,abs_pow,abs_of_nonneg hh.le,abs_mul]; nlinarith
  rw [abs_of_pos hdenpos] at ha
  have hh' := (mul_le_mul_of_nonneg_right hden (abs_nonneg (δ-(h*r1+h^2*r2)))).trans ha
  change |δ-(h*r1+h^2*r2)| ≤ (2*(E+|b*r2|)/d)*h^3
  have hbound : |δ-(h*r1+h^2*r2)| ≤ (2*(E+|b*r2|)*h^3)/d := by
    apply (le_div_iff₀ hd).mpr
    nlinarith
  convert hbound using 1
  ring

#print axioms radial_mvt
#print axioms zero_ode_taylor
#print axioms first_order_response_taylor
#print axioms root_price

/-- Continuous compact-window values admit a nonnegative uniform price. -/
theorem compact_abs_price {f : ℝ → ℝ} (hf : Continuous f) (a : ℝ) :
    ∃ C ≥ 0, ∀ t, |t-a| ≤ 1 → |f t| ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=a-1) (b:=a+1)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro t ht
  have hh := abs_le.mp ht
  have hv := hC t ⟨by linarith [hh.1],by linarith [hh.2]⟩
  exact ((by simpa only [Real.norm_eq_abs] using hv : |f t| ≤ C)).trans (le_max_left _ _)

/-- Actual physical last-zero expansion. The coefficients are the
values of the constructed, actual Volterra responses and their
derivative at the universal simple zero. The error is genuinely
uniform O(h³), and the selected zero is the last one on the physical ray. -/
set_option maxHeartbeats 2000000 in
theorem physical_last_zero_expansion {p : ℝ} (hp : 0<p) :
    ∃ u0 : ℝ, terminalSolution universalQ u0=0 ∧
      0<terminalVelocity universalQ u0 ∧
      ∃ r1 r2 : ℝ,
        r1 = -coefficientOne universalQ (firstPotential p) u0 / terminalVelocity universalQ u0 ∧
        r2 = -(deriv (coefficientOne universalQ (firstPotential p)) u0*r1+
           coefficientTwo universalQ (firstPotential p) (secondPotential p) u0) /
           terminalVelocity universalQ u0 ∧
        ∃ H>0, H ≤ 1 ∧ ∃ E ≥ 0,
          ∀ h : ℝ, 0<h → h ≤ H →
            ∃ u : ℝ, 0<1+2*h*u/p ∧ terminalSolution (physicalQ p h) u=0 ∧
              (∀ t>u, 0<terminalSolution (physicalQ p h) t) ∧
              |u-u0-(h*r1+h^2*r2)| ≤ E*h^3 := by
  obtain ⟨x,hx,u0,hu0,hzero,hvel,hpos⟩ := universal_last_zero
  let q0 := universalQ
  let q1 := firstPotential p
  let q2 := secondPotential p
  let y0 := coefficientZero q0
  let y1 := coefficientOne q0 q1
  let y2 := coefficientTwo q0 q1 q2
  let dy0 := terminalVelocity q0
  let dy1 := fun u => rayTail (fun s => q0 s*y1 s) u+rayTail (fun s => q1 s*y0 s) u
  let dy2 := fun u => rayTail (fun s => q0 s*y2 s) u+rayTail (fun s => q1 s*y1 s) u+
    rayTail (fun s => q2 s*y0 s) u
  let d := dy0 u0
  have hd : 0<d := by dsimp only [d,dy0,q0]; linarith [hx.1]
  let a0 := u0-1
  have hq0 : Continuous q0 := by unfold q0 universalQ; fun_prop
  have hq1 : Continuous q1 := by unfold q1 firstPotential exponentA universalQ; fun_prop
  have hq2 : Continuous q2 := by unfold q2 secondPotential exponentA exponentB universalQ; fun_prop
  have hm0 : IntegrableOn (momentDensity q0 a0) (Ioi a0) := universal_moment_integrable a0
  have hm1 : IntegrableOn (momentDensity q1 a0) (Ioi a0) := firstPotential_moment p a0
  have hm2 : IntegrableOn (momentDensity q2 a0) (Ioi a0) := secondPotential_moment p a0
  obtain ⟨hy0,hb0,hy1,hb1,hy2,hb2,_,_,_⟩ := actual_coefficients hq0 hq1 hq2 hm0 hm1 hm2
  have hd0 (t : ℝ) : HasDerivAt y0 (dy0 t) t := (terminalSolution_ode hq0 hm0 t).1
  have hd0' (t : ℝ) : HasDerivAt dy0 (-q0 t*y0 t) t := (terminalSolution_ode hq0 hm0 t).2
  have hd1 (t : ℝ) : HasDerivAt y1 (dy1 t) t := (physical_coefficient_derivatives p t).1
  have hd1' (t : ℝ) : HasDerivAt dy1 (-(q0 t*y1 t+q1 t*y0 t)) t := (physical_coefficient_derivatives p t).2.1
  have hd2 (t : ℝ) : HasDerivAt y2 (dy2 t) t := (physical_coefficient_derivatives p t).2.2
  have hc0 : Continuous dy0 := continuous_iff_continuousAt.mpr (fun t => (hd0' t).continuousAt)
  obtain ⟨D0,hD0,hB0⟩ := hb0 a0
  obtain ⟨D1,hD1,hB1⟩ := hb1 a0
  obtain ⟨D2,hD2,hB2⟩ := hb2 a0
  have hTail02 := (rayVolterra_factors hq0 hy2 hm0 hB2).2
  have hTail11 := (rayVolterra_factors hq1 hy1 hm1 hB1).2
  have hTail20 := (rayVolterra_factors hq2 hy0 hm2 hB0).2
  have hc2 : Continuous dy2 := continuous_iff_continuousAt.mpr (fun t =>
    (((rayTail_hasDerivAt (hq0.mul hy2) (hTail02 a0) t).add
      (rayTail_hasDerivAt (hq1.mul hy1) (hTail11 a0) t)).add
      (rayTail_hasDerivAt (hq2.mul hy0) (hTail20 a0) t)).continuousAt)
  obtain ⟨L,hL,hLb⟩ := compact_abs_price hc0 u0
  obtain ⟨M,hM,hMb⟩ := compact_abs_price hq0 u0
  obtain ⟨A1,hA1,hA1b⟩ := compact_abs_price ((hq0.mul hy1).add (hq1.mul hy0)).neg u0
  obtain ⟨A2,hA2,hA2b⟩ := compact_abs_price hc2 u0
  obtain ⟨ε,hε,hεb⟩ := Metric.continuousAt_iff.mp (hc0.continuousAt (x:=u0)) (d/2) (by positivity)
  let R := min 1 (ε/2)
  have hR : 0<R := lt_min zero_lt_one (by positivity)
  have hR1 : R ≤ 1 := min_le_left _ _
  have hlow (t : ℝ) (ht : |t-u0| ≤ R) : d/2 ≤ dy0 t := by
    have heps : dist t u0<ε := by
      rw [Real.dist_eq]
      have hh := ht.trans (min_le_right 1 (ε/2))
      linarith
    have hh := hεb heps
    rw [Real.dist_eq] at hh
    change |dy0 t-d|<d/2 at hh
    linarith [(abs_lt.mp hh).1]
  let a := u0-R
  let b := u0+R
  let I := Icc a b
  have ha0 : a0 ≤ a := by dsimp [a0,a]; linarith
  have hab : a<b := by dsimp [a,b]; linarith
  have huI : u0∈I := ⟨by dsimp [a]; linarith,by dsimp [b]; linarith⟩
  have hI (t : ℝ) (ht : t∈I) : |t-u0| ≤ R := by
    change u0-R ≤ t ∧ t ≤ u0+R at ht
    exact abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hslope := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv
    (f:=y0) hy0.continuousOn (fun t _ => (hd0 t).differentiableAt.differentiableWithinAt)
    (C:=d/2) (fun t ht => by rw [(hd0 t).deriv]; exact hlow t (hI t (interior_subset ht)))
  have haI : a∈I := ⟨le_rfl,hab.le⟩
  have hbI : b∈I := ⟨hab.le,le_rfl⟩
  have hleft : y0 a<0 := by
    have hh := hslope a haI u0 huI huI.1
    change y0 u0=0 at hzero
    rw [hzero] at hh
    have ht : 0<d/2*(u0-a) := mul_pos (by positivity) (by dsimp [a]; linarith)
    linarith
  have hright : 0<y0 b := by
    have hh := hslope u0 huI b hbI huI.2
    change y0 u0=0 at hzero
    rw [hzero] at hh
    have ht : 0<d/2*(b-u0) := by dsimp [b]; ring_nf; positivity
    linarith
  have hxpos : 0<x := zero_lt_one.trans hx.1
  have hxscale : Real.exp (-2*u0)/4=x := by
    rw [hu0,show -2*(-Real.log (4*x)/2)=Real.log (4*x) by ring,Real.exp_log (by positivity : 0<4*x)]
    ring
  have hscale : Real.exp (-2*b)/4 ≤ 3/2 :=
    (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by dsimp [b]; linarith : -2*b ≤ -2*u0)) (by norm_num)).trans
      (by rw [hxscale]; exact hx.2.le)
  obtain ⟨H0,hH0,hH01,hLast⟩ := physical_last_zero_bracket hp hab hleft hright hscale
  obtain ⟨H1,hH1,hH11,C,hC,hExpansion⟩ := physical_response_expansion hp a0
  let e := dy1 u0
  let r1 := -y1 u0/d
  let r2 := -(e*r1+y2 u0)/d
  have he : deriv y1 u0=e := (hd1 u0).deriv
  let B := 2*(C+D1+D2)/d
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let E0 := C+M*L*B^3+A1*B^2+A2*B
  have hE0 : 0 ≤ E0 := by dsimp [E0]; positivity
  let U := 1+|a0|
  have hU : 0<U := by dsimp [U]; positivity
  let H := min H0 (min H1 (min (d/(2*(1+|e|))) (p/(4*U))))
  have hH : 0<H := lt_min hH0 (lt_min hH1 (lt_min (by positivity) (by positivity)))
  let E := 2*(E0+|e*r2|)/d
  refine ⟨u0,hzero,hd,r1,r2,rfl,?_,H,hH,(min_le_left _ _).trans hH01,E,by dsimp [E]; positivity,?_⟩
  · change r2 = -(deriv y1 u0*r1+y2 u0)/d
    rw [he]
  intro h hh hhH
  have hhH0 : h ≤ H0 := hhH.trans (min_le_left _ _)
  have hhH1 : h ≤ H1 := hhH.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hh1 := hhH0.trans hH01
  have hh2 : h^2 ≤ h := by nlinarith [mul_nonneg hh.le (sub_nonneg.mpr hh1)]
  have hh3 : h^3 ≤ h := by nlinarith [mul_nonneg (sq_nonneg h) (sub_nonneg.mpr hh1)]
  obtain ⟨u,hu,hz,hafter⟩ := hLast h hh hhH0
  have hu0' : a0 ≤ u := ha0.trans hu.1.le
  let δ := u-u0
  have hδR : |δ| ≤ R := hI u ⟨hu.1.le,hu.2.le⟩
  have hslope' : d/2*|δ| ≤ |y0 u| := by
    by_cases h : u0 ≤ u
    · have hs := hslope u0 huI u ⟨hu.1.le,hu.2.le⟩ h
      change y0 u0=0 at hzero
      rw [hzero,sub_zero] at hs
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact hs.trans (le_abs_self _)
    · have hs := hslope u ⟨hu.1.le,hu.2.le⟩ u0 huI (le_of_not_ge h)
      change y0 u0=0 at hzero
      rw [hzero,zero_sub] at hs
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]
      have ht : d/2*(-δ) ≤ -y0 u := by dsimp [δ]; linarith
      exact ht.trans (neg_le_abs _)
  have hE' := hExpansion h u hh hhH1 hu0'
  change |physicalResponseApprox h y0 y1 y2 u-terminalSolution (physicalQ p h) u| ≤ C*h^3 at hE'
  rw [hz,sub_zero] at hE'
  let Y := physicalResponseApprox h y0 y1 y2 u
  have hY : |Y| ≤ C*h^3 := hE'
  have hy0small : |y0 u| ≤ (C+D1+D2)*h := by
    have heq : y0 u=Y-(h*y1 u+h^2*y2 u) := by unfold Y physicalResponseApprox; ring
    rw [heq,sub_eq_add_neg]
    calc
      _ ≤ |Y|+|-(h*y1 u+h^2*y2 u)| := abs_add_le _ _
      _ ≤ C*h^3+(h*D1+h^2*D2) := by
        rw [abs_neg]
        refine add_le_add hY ((abs_add_le _ _).trans ?_)
        rw [abs_mul,abs_mul,abs_of_nonneg hh.le,abs_of_nonneg (sq_nonneg h)]
        exact add_le_add (mul_le_mul_of_nonneg_left (hB1 u hu0') hh.le)
          (mul_le_mul_of_nonneg_left (hB2 u hu0') (sq_nonneg h))
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hh3 hC,mul_le_mul_of_nonneg_right hh2 hD2]
  have hδ : |δ| ≤ B*h := by
    have htemp := hslope'.trans hy0small
    have htemp' : |δ| ≤ (2*(C+D1+D2)*h)/d := by
      apply (le_div_iff₀ hd).mpr
      nlinarith only [htemp]
    calc
      _ ≤ _ := htemp'
      _ = B*h := by unfold B; ring
  have h0t : |y0 u-d*δ| ≤ M*L*|δ|^3 :=
    zero_ode_taylor (R:=1) hd0 hd0' hzero hL hM hLb hMb (hδR.trans hR1)
  have h1t : |y1 u-y1 u0-e*δ| ≤ A1*|δ|^2 :=
    first_order_response_taylor (R:=1) hd1 hd1' hA1 hA1b (hδR.trans hR1)
  have h2t : |y2 u-y2 u0| ≤ A2*|δ| :=
    radial_mvt hd2 (fun t ht => hA2b t (ht.trans (hδR.trans hR1)))
  let T := d*δ+h*y1 u0+h*e*δ+h^2*y2 u0
  have hres : |T| ≤ E0*h^3 := by
    have heq : T=Y-(y0 u-d*δ)-h*(y1 u-y1 u0-e*δ)-h^2*(y2 u-y2 u0) := by
      unfold T Y physicalResponseApprox
      ring
    rw [heq]
    calc
      _ ≤ |Y-(y0 u-d*δ)-h*(y1 u-y1 u0-e*δ)|+|h^2*(y2 u-y2 u0)| := by
        simpa only [sub_eq_add_neg,abs_neg] using abs_add_le
          (Y-(y0 u-d*δ)-h*(y1 u-y1 u0-e*δ)) (-(h^2*(y2 u-y2 u0)))
      _ ≤ |Y-(y0 u-d*δ)|+|h*(y1 u-y1 u0-e*δ)|+|h^2*(y2 u-y2 u0)| := by
        apply add_le_add _ le_rfl
        simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (Y-(y0 u-d*δ)) (-(h*(y1 u-y1 u0-e*δ)))
      _ ≤ |Y|+|y0 u-d*δ|+|h*(y1 u-y1 u0-e*δ)|+|h^2*(y2 u-y2 u0)| := by
        apply add_le_add _ le_rfl
        apply add_le_add _ le_rfl
        simpa only [sub_eq_add_neg,abs_neg] using abs_add_le Y (-(y0 u-d*δ))
      _ ≤ C*h^3+M*L*|δ|^3+h*(A1*|δ|^2)+h^2*(A2*|δ|) := by
        rw [abs_mul,abs_mul,abs_of_nonneg hh.le,abs_of_nonneg (sq_nonneg h)]
        exact add_le_add (add_le_add (add_le_add hY h0t) (mul_le_mul_of_nonneg_left h1t hh.le))
          (mul_le_mul_of_nonneg_left h2t (sq_nonneg h))
      _ ≤ C*h^3+M*L*(B*h)^3+h*(A1*(B*h)^2)+h^2*(A2*(B*h)) := by
        gcongr
      _ = E0*h^3 := by unfold E0; ring
  have hsmall : |h*e| ≤ d/2 := by
    have hHsmall := hhH.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have ht := (le_div_iff₀ (show 0<2*(1+|e|) by positivity)).mp hHsmall
    rw [abs_mul,abs_of_nonneg hh.le]
    nlinarith
  have hroot := root_price (δ:=δ) (b:=e) (c0:=y1 u0) (c2:=y2 u0) hh hd hE0 hsmall hres
  have hHbase := hhH.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hb' := (le_div_iff₀ (show 0<4*U by positivity)).mp hHbase
  have hlow' : -U ≤ u := by dsimp [U]; linarith [neg_le_abs a0]
  have hm := mul_le_mul_of_nonneg_left hlow' (show 0 ≤ 2*h by positivity)
  have hbase : 0<1+2*h*u/p := by
    have hb'' : -(1/2) ≤ 2*h*u/p := (le_div_iff₀ hp).mpr (by nlinarith)
    linarith
  exact ⟨u,hbase,hz,hafter,hroot⟩

#print axioms compact_abs_price
#print axioms physical_last_zero_expansion

end Svyable.AgingSpring
