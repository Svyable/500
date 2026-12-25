/-
Copyright 2026 Sven Hardy Benson
Licensed under the Apache License, Version 2.0.
Uniform perturbation and last-zero selection.
-/
module
public import UniversalRoot
public import PhysicalExpansion

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Svyable.AgingSpring
open Set MeasureTheory

/-- A last zero follows from a strict left sign, a uniformly positive
right ray, and continuity. No unproved monotonicity of the perturbed
profile is imposed. -/
theorem last_zero_of_strict_bracket {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ}
    (hab : a<b) (ha : g a<0) (hb : ∀ t ≥ b, 0<g t) :
    ∃ u ∈ Ioo a b, g u=0 ∧ ∀ t>u, 0<g t := by
  let Z := Icc a b ∩ g ⁻¹' {0}
  have hZ : IsCompact Z := isCompact_Icc.inter_right (isClosed_singleton.preimage hg)
  have hZnonempty : Z.Nonempty := by
    obtain ⟨x,hx,hzero⟩ := intermediate_value_Icc hab.le hg.continuousOn
      (show 0 ∈ Icc (g a) (g b) from ⟨ha.le,(hb b le_rfl).le⟩)
    exact ⟨x,hx,hzero⟩
  obtain ⟨u,hu⟩ := hZ.exists_isGreatest hZnonempty
  have huab : u∈Icc a b := hu.1.1
  have hzero : g u=0 := hu.1.2
  have hua : a<u := lt_of_le_of_ne huab.1 (by
    intro he
    rw [←he] at hzero
    linarith)
  have hub : u<b := lt_of_le_of_ne huab.2 (by
    intro he
    rw [he] at hzero
    linarith [hb b le_rfl])
  refine ⟨u,⟨hua,hub⟩,hzero,?_⟩
  intro t ht
  by_cases htb : b ≤ t
  · exact hb t htb
  · by_contra! hneg
    obtain ⟨x,hx,hx0⟩ := intermediate_value_Icc (le_of_not_ge htb) hg.continuousOn
      (show 0∈Icc (g t) (g b) from ⟨hneg,(hb b le_rfl).le⟩)
    have hxZ : x∈Z := ⟨⟨hua.le.trans (ht.le.trans hx.1),hx.2⟩,hx0⟩
    exact (not_lt_of_ge (hu.2 hxZ)) (ht.trans_le hx.1)

/-- The Bessel-free universal profile is increasing on the entire
last-zero ray, so one right bracket protects the entire infinite tail. -/
theorem universal_terminal_mono_from {x a : ℝ} (hx : x∈Icc 0 (3/2))
    (ha : Real.exp (-2*a)/4 ≤ x) :
    MonotoneOn (terminalSolution universalQ) (Ici a) := by
  intro s hs t ht hst
  have hxs : Real.exp (-2*s)/4 ≤ x :=
    (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [show a ≤ s from hs] : -2*s ≤ -2*a)) (by norm_num)).trans ha
  have hxt : Real.exp (-2*t)/4 ≤ Real.exp (-2*s)/4 :=
    div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  rw [universal_terminal_series,universal_terminal_series]
  exact universalSeries_strictAnti.antitoneOn
    ⟨by positivity,hxt.trans (hxs.trans hx.2)⟩ ⟨by positivity,hxs.trans hx.2⟩ hxt

/-- Actual physical last zero, when the certified uniform response
expansion has made the universal bracket stable. The statement keeps
each quantitative cutoff explicit instead of presuming smooth root
selection. -/
theorem physical_last_zero_bracket {p : ℝ} (hp : 0<p) {a b : ℝ}
    (hab : a<b) (hleft : terminalSolution universalQ a<0)
    (hright : 0<terminalSolution universalQ b)
    (hscale : Real.exp (-2*b)/4 ≤ 3/2) :
    ∃ H>0, H ≤ 1 ∧ ∀ h : ℝ, 0<h → h ≤ H →
      ∃ u∈Ioo a b, terminalSolution (physicalQ p h) u=0 ∧
        ∀ t>u, 0<terminalSolution (physicalQ p h) t := by
  obtain ⟨H,hH,hH1,C,hC,hExpansion⟩ := physical_response_expansion hp a
  have hq0 : Continuous universalQ := by unfold universalQ; fun_prop
  have hq1 : Continuous (firstPotential p) := by unfold firstPotential exponentA universalQ; fun_prop
  have hq2 : Continuous (secondPotential p) := by unfold secondPotential exponentA exponentB universalQ; fun_prop
  obtain ⟨_,_,_,hb1,_,hb2,_,_,_⟩ := actual_coefficients hq0 hq1 hq2
    (universal_moment_integrable a) (firstPotential_moment p a) (secondPotential_moment p a)
  obtain ⟨C1,hC1,h1⟩ := hb1 a
  obtain ⟨C2,hC2,h2⟩ := hb2 a
  let δ := min (-(terminalSolution universalQ a)) (terminalSolution universalQ b)
  have hδ : 0<δ := lt_min (neg_pos.mpr hleft) hright
  let B := C+C1+C2+1
  have hB : 0<B := by dsimp [B]; linarith
  let H' := min H (δ/(2*B))
  have hH' : 0<H' := lt_min hH (by positivity)
  refine ⟨H',hH',(min_le_left _ _).trans hH1,?_⟩
  intro h hh hhH
  have hhH' : h ≤ H := hhH.trans (min_le_left _ _)
  have hh1 := hhH'.trans hH1
  have hBprice : h*B ≤ δ/2 := by
    have hh' := hhH.trans (min_le_right _ _)
    have ht := (le_div_iff₀ (show 0<2*B by positivity)).mp hh'
    linarith
  have hh2 : h^2 ≤ h := by nlinarith [mul_nonneg hh.le (sub_nonneg.mpr hh1)]
  have hh3 : h^3 ≤ h := by nlinarith [mul_nonneg (sq_nonneg h) (sub_nonneg.mpr hh1)]
  have hclose (t : ℝ) (ht : a ≤ t) :
      |terminalSolution (physicalQ p h) t-terminalSolution universalQ t| ≤ δ/2 := by
    have hE := hExpansion h t hh hhH' ht
    let y := physicalResponseApprox h (coefficientZero universalQ)
      (coefficientOne universalQ (firstPotential p))
      (coefficientTwo universalQ (firstPotential p) (secondPotential p)) t
    have hE' : |terminalSolution (physicalQ p h) t-y| ≤ C*h^3 := by
      rw [abs_sub_comm]; exact hE
    have hY : |y-terminalSolution universalQ t| ≤ h*C1+h^2*C2 := by
      unfold y physicalResponseApprox coefficientZero
      rw [show terminalSolution universalQ t+h*coefficientOne universalQ (firstPotential p) t+
          h^2*coefficientTwo universalQ (firstPotential p) (secondPotential p) t-terminalSolution universalQ t =
          h*coefficientOne universalQ (firstPotential p) t+
          h^2*coefficientTwo universalQ (firstPotential p) (secondPotential p) t by ring]
      exact (abs_add_le _ _).trans (by
        rw [abs_mul,abs_mul,abs_of_nonneg hh.le,abs_of_nonneg (sq_nonneg h)]
        exact add_le_add (mul_le_mul_of_nonneg_left (h1 t ht) hh.le)
          (mul_le_mul_of_nonneg_left (h2 t ht) (sq_nonneg h)))
    calc
      _ = |(terminalSolution (physicalQ p h) t-y)+(y-terminalSolution universalQ t)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ C*h^3+(h*C1+h^2*C2) := add_le_add hE' hY
      _ ≤ h*B := by dsimp only [B]; nlinarith [mul_le_mul_of_nonneg_left hh3 hC,mul_le_mul_of_nonneg_right hh2 hC2]
      _ ≤ _ := hBprice
  have hcont := terminalSolution_continuous (physicalQ_continuous p h hp) (physicalQ_moment hp hh.le hh1 a)
  apply last_zero_of_strict_bracket hcont hab
  · have hm := abs_le.mp (hclose a le_rfl)
    have hd := min_le_left (-(terminalSolution universalQ a)) (terminalSolution universalQ b)
    change δ ≤ -(terminalSolution universalQ a) at hd
    linarith [hm.2]
  · intro t ht
    have hm := abs_le.mp (hclose t (hab.le.trans ht))
    have hmono := universal_terminal_mono_from (x:=3/2) (a:=b) (by norm_num) hscale
    have hpos := hmono (show b∈Ici b from le_rfl) (show t∈Ici b from ht) ht
    have hd : δ ≤ terminalSolution universalQ b := min_le_right _ _
    linarith [hm.1]

#print axioms last_zero_of_strict_bracket
#print axioms universal_terminal_mono_from
#print axioms physical_last_zero_bracket

/-- Actual derivative equations for first and second physical response
coefficients. These are differentiations of the certified integrals. -/
theorem physical_coefficient_derivatives (p : ℝ) :
    let q0 := universalQ
    let q1 := firstPotential p
    let q2 := secondPotential p
    let y0 := coefficientZero q0
    let y1 := coefficientOne q0 q1
    let y2 := coefficientTwo q0 q1 q2
    let dy1 := fun u => rayTail (fun s => q0 s*y1 s) u+rayTail (fun s => q1 s*y0 s) u
    let dy2 := fun u => rayTail (fun s => q0 s*y2 s) u+rayTail (fun s => q1 s*y1 s) u+
      rayTail (fun s => q2 s*y0 s) u
    ∀ u, HasDerivAt y1 (dy1 u) u ∧ HasDerivAt dy1 (-(q0 u*y1 u+q1 u*y0 u)) u ∧
      HasDerivAt y2 (dy2 u) u := by
  dsimp only
  let q0 := universalQ
  let q1 := firstPotential p
  let q2 := secondPotential p
  let y0 := coefficientZero q0
  let y1 := coefficientOne q0 q1
  let y2 := coefficientTwo q0 q1 q2
  have hq0 : Continuous q0 := by unfold q0 universalQ; fun_prop
  have hq1 : Continuous q1 := by unfold q1 firstPotential exponentA universalQ; fun_prop
  have hq2 : Continuous q2 := by unfold q2 secondPotential exponentA exponentB universalQ; fun_prop
  have hm0 : IntegrableOn (momentDensity q0 0) (Ioi 0) := universal_moment_integrable 0
  have hm1 : IntegrableOn (momentDensity q1 0) (Ioi 0) := firstPotential_moment p 0
  have hm2 : IntegrableOn (momentDensity q2 0) (Ioi 0) := secondPotential_moment p 0
  obtain ⟨hy0,hb0,hy1,hb1,hy2,hb2,he0,he1,he2⟩ := actual_coefficients hq0 hq1 hq2 hm0 hm1 hm2
  have e1 : y1 = fun x => -rayVolterra q0 y1 x-rayVolterra q1 y0 x := by funext x; linarith [he1 x]
  have e2 : y2 = fun x => -rayVolterra q0 y2 x-rayVolterra q1 y1 x-rayVolterra q2 y0 x := by funext x; linarith [he2 x]
  obtain ⟨C0,_,hC0⟩ := hb0 0
  obtain ⟨C1,_,hC1⟩ := hb1 0
  have hTail01 := (rayVolterra_factors hq0 hy1 hm0 hC1).2
  have hTail10 := (rayVolterra_factors hq1 hy0 hm1 hC0).2
  intro u
  change HasDerivAt y1 (rayTail (fun s => q0 s*y1 s) u+rayTail (fun s => q1 s*y0 s) u) u ∧
    HasDerivAt (fun x => rayTail (fun s => q0 s*y1 s) x+rayTail (fun s => q1 s*y0 s) x)
      (-(q0 u*y1 u+q1 u*y0 u)) u ∧
    HasDerivAt y2 (rayTail (fun s => q0 s*y2 s) u+rayTail (fun s => q1 s*y1 s) u+
      rayTail (fun s => q2 s*y0 s) u) u
  constructor
  · have hd := (rayVolterra_derivative hq0 hy1 hm0 hb1 u).neg.sub
      (rayVolterra_derivative hq1 hy0 hm1 hb0 u)
    change HasDerivAt (fun x => -rayVolterra q0 y1 x-rayVolterra q1 y0 x)
      (-(-rayTail (fun s => q0 s*y1 s) u)-(-rayTail (fun s => q1 s*y0 s) u)) u at hd
    rw [← e1] at hd
    simpa only [neg_neg,sub_neg_eq_add] using hd
  constructor
  · convert (rayTail_hasDerivAt (hq0.mul hy1) (hTail01 0) u).add
      (rayTail_hasDerivAt (hq1.mul hy0) (hTail10 0) u) using 1
    simp only [Pi.mul_apply]
    ring
  · have hd := ((rayVolterra_derivative hq0 hy2 hm0 hb2 u).neg.sub
      (rayVolterra_derivative hq1 hy1 hm1 hb1 u)).sub
      (rayVolterra_derivative hq2 hy0 hm2 hb0 u)
    change HasDerivAt (fun x => -rayVolterra q0 y2 x-rayVolterra q1 y1 x-rayVolterra q2 y0 x)
      (-(-rayTail (fun s => q0 s*y2 s) u)-(-rayTail (fun s => q1 s*y1 s) u)-(-rayTail (fun s => q2 s*y0 s) u)) u at hd
    rw [← e2] at hd
    simpa only [neg_neg,sub_neg_eq_add] using hd

#print axioms physical_coefficient_derivatives

/-- The physical family really has a last zero for every sufficiently
small positive h. Both strict bracket signs are supplied by the
universal series, not by an external Bessel theorem. -/
theorem physical_last_zero_exists {p : ℝ} (hp : 0<p) :
    ∃ H>0, H ≤ 1 ∧ ∀ h : ℝ, 0<h → h ≤ H →
      ∃ u : ℝ, 0<1+2*h*u/p ∧ terminalSolution (physicalQ p h) u=0 ∧
        ∀ t>u, 0<terminalSolution (physicalQ p h) t := by
  obtain ⟨x,hx,hz,_,_,_⟩ := universal_first_zero
  let xL := (x+3/2)/2
  let xR := (x+1)/2
  let a := -Real.log (4*xL)/2
  let b := -Real.log (4*xR)/2
  have hxL : x < xL := by dsimp [xL]; linarith [hx.2]
  have hxL' : xL ≤ 3/2 := by dsimp [xL]; linarith [hx.2]
  have hxR : xR < x := by dsimp [xR]; linarith [hx.1]
  have hxR' : 0<xR := by dsimp [xR]; linarith [hx.1]
  have hxL0 : 0<xL := hxR'.trans (hxR.trans hxL)
  have hab : a<b := by
    dsimp only [a,b]
    have hlog := Real.log_lt_log (by positivity : 0<4*xR)
      (show 4*xR<4*xL by linarith)
    linarith
  have ha : Real.exp (-2*a)/4=xL := by
    dsimp only [a]
    rw [show -2*(-Real.log (4*xL)/2)=Real.log (4*xL) by ring,Real.exp_log (by positivity)]
    ring
  have hb : Real.exp (-2*b)/4=xR := by
    dsimp only [b]
    rw [show -2*(-Real.log (4*xR)/2)=Real.log (4*xR) by ring,Real.exp_log (by positivity)]
    ring
  have hx0 : x ∈ Icc 0 (3/2) := ⟨by linarith [hx.1],hx.2.le⟩
  have hL : terminalSolution universalQ a<0 := by
    rw [universal_terminal_series,ha,←hz]
    exact universalSeries_strictAnti hx0 ⟨hxL0.le,hxL'⟩ hxL
  have hR : 0<terminalSolution universalQ b := by
    rw [universal_terminal_series,hb,←hz]
    exact universalSeries_strictAnti ⟨hxR'.le,hxR.le.trans hx.2.le⟩ hx0 hxR
  obtain ⟨H,hH,hH1,hLast⟩ := physical_last_zero_bracket hp hab hL hR (by rw [hb]; linarith)
  let U := 1+|a|
  have hU : 0<U := by dsimp [U]; positivity
  let H' := min H (p/(4*U))
  refine ⟨H',lt_min hH (by positivity),(min_le_left _ _).trans hH1,?_⟩
  intro h hh hhH
  obtain ⟨u,huab,hu,hpos⟩ := hLast h hh (hhH.trans (min_le_left _ _))
  have hlow : -U ≤ u := by dsimp [U]; linarith [neg_le_abs a,huab.1]
  have hbound := (le_div_iff₀ (show 0<4*U by positivity)).mp (hhH.trans (min_le_right H (p/(4*U))))
  have hmul := mul_le_mul_of_nonneg_left hlow (show 0 ≤ 2*h by positivity)
  have hbase : 0<1+2*h*u/p := by
    have hh' : -(1/2) ≤ 2*h*u/p := (le_div_iff₀ hp).mpr (by nlinarith)
    linarith
  exact ⟨u,hbase,hu,hpos⟩

#print axioms physical_last_zero_exists

end Svyable.AgingSpring
