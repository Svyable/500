/-
Copyright 2026 Sven Hardy Benson
Licensed under the Apache License, Version 2.0.
Actual stretched-exponential normalized profile on the half-line.
The tail envelope is uniform for 0≤h≤1 and fixed p>0.
-/
module
public import VolterraCertificate
public import UniversalProfile

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Svyable.AgingSpring

open MeasureTheory Set Filter
open scoped Topology Interval

noncomputable def physicalExponent (p h u : ℝ) : ℝ :=
  ((1+2*h*u/p)^p-1)/h

noncomputable def physicalQ (p h u : ℝ) : ℝ :=
  if h = 0 then Real.exp (-2*u) else Real.exp (-physicalExponent p h u)

theorem physicalQ_pos (p h u : ℝ) : 0 < physicalQ p h u := by
  unfold physicalQ
  split <;> exact Real.exp_pos _

theorem physicalQ_continuous (p h : ℝ) (hp : 0 < p) : Continuous (physicalQ p h) := by
  by_cases hz : h = 0
  · have he : physicalQ p h = fun u => Real.exp (-2*u) :=
      funext (fun u => by simp [physicalQ,hz])
    rw [he]
    exact Real.continuous_exp.comp (continuous_const.mul continuous_id)
  · have he : physicalQ p h = fun u => Real.exp (-physicalExponent p h u) :=
      funext (fun u => by simp [physicalQ,hz])
    rw [he]
    have hb : Continuous (fun u : ℝ => 1+2*h*u/p) :=
      continuous_const.add ((continuous_const.mul continuous_id).div_const p)
    exact Real.continuous_exp.comp
      ((((Real.continuous_rpow_const hp.le).comp hb).sub continuous_const).div_const h).neg

/-- A one-point mean-value representation removes every apparent
singularity of the physical exponent on the positive ray. -/
theorem physicalExponent_mvt {p h u : ℝ} (hp : 0 < p) (hh : 0 < h) (hu : 0 < u) :
    ∃ ξ ∈ Ioo 1 (1+2*h*u/p), physicalExponent p h u = 2*u*ξ^(p-1) := by
  let t := 2*h*u/p
  have ht : 0 < t := by dsimp [t]; positivity
  have hcont : ContinuousOn (fun x : ℝ => x^p) (Icc 1 (1+t)) :=
    (Real.continuous_rpow_const hp.le).continuousOn
  have hdiff : DifferentiableOn ℝ (fun x : ℝ => x^p) (Ioo 1 (1+t)) := by
    intro x hx
    exact (Real.hasDerivAt_rpow_const (p := p)
      (Or.inl (ne_of_gt (zero_lt_one.trans hx.1)))).differentiableAt.differentiableWithinAt
  obtain ⟨ξ,hξ,he⟩ := exists_deriv_eq_slope (fun x : ℝ => x^p)
    (show (1:ℝ) < 1+t by linarith) hcont hdiff
  rw [(Real.hasDerivAt_rpow_const (p := p)
    (Or.inl (ne_of_gt (zero_lt_one.trans hξ.1)))).deriv,
    Real.one_rpow, show (1+t)-1=t by ring] at he
  have hmul := (eq_div_iff (ne_of_gt ht)).mp he
  refine ⟨ξ,hξ,?_⟩
  change ((1+t)^p-1)/h = _
  rw [← hmul]
  dsimp only [t]
  field_simp

noncomputable def tailPower (p : ℝ) : ℝ := min 1 p
noncomputable def tailCoef (p : ℝ) : ℝ :=
  if 1 ≤ p then 2 else 2*(1+2/p)^(p-1)

theorem tailPower_pos {p : ℝ} (hp : 0 < p) : 0 < tailPower p :=
  lt_min zero_lt_one hp

theorem tailCoef_pos {p : ℝ} (hp : 0 < p) : 0 < tailCoef p := by
  unfold tailCoef
  split
  · norm_num
  · exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)

/-- Uniform tail bound on the actual p,h family, including h=0.
The case p<1 uses MVT and decreasing negative-exponent powers,
rather than extrapolating a local Taylor polynomial into the tail. -/
theorem physicalQ_tail_bound {p h u : ℝ} (hp : 0 < p) (hh0 : 0 ≤ h)
    (hh1 : h ≤ 1) (hu : 1 ≤ u) :
    physicalQ p h u ≤ Real.exp (-tailCoef p * u^(tailPower p)) := by
  have hu0 := zero_lt_one.trans_le hu
  by_cases hp1 : 1 ≤ p
  · have hpow : tailPower p = 1 := min_eq_left hp1
    have hc : tailCoef p = 2 := by simp [tailCoef,hp1]
    rw [hc,hpow,Real.rpow_one]
    by_cases hz : h = 0
    · simp [physicalQ,hz]
    · obtain ⟨ξ,hξ,he⟩ := physicalExponent_mvt hp (lt_of_le_of_ne hh0 (Ne.symm hz)) hu0
      have hξpow : 1 ≤ ξ^(p-1) := Real.one_le_rpow hξ.1.le (sub_nonneg.mpr hp1)
      have hge : 2*u ≤ physicalExponent p h u := by
        rw [he]
        calc
          2*u = (2*u)*1 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hξpow (by positivity)
      simp [physicalQ,hz]
      exact Real.exp_le_exp.mpr (by linarith)
  · have hple : p ≤ 1 := le_of_not_ge hp1
    have hpow : tailPower p = p := min_eq_right hple
    have hc : tailCoef p = 2*(1+2/p)^(p-1) := by simp [tailCoef,hp1]
    rw [hc,hpow]
    by_cases hz : h = 0
    · have hx : (1+2/p)^(p-1) ≤ 1 := by
        have hh := Real.rpow_le_rpow_of_nonpos zero_lt_one
          (show (1:ℝ) ≤ 1+2/p from le_add_of_nonneg_right (div_nonneg (by norm_num) hp.le)) (sub_nonpos.mpr hple)
        simpa only [Real.one_rpow] using hh
      have hy : u^p ≤ u := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hu hple
      have hge : 2*(1+2/p)^(p-1)*u^p ≤ 2*u := by
        calc
          _ ≤ 2*1*u^p := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hx (by norm_num)) (Real.rpow_nonneg hu0.le _)
          _ ≤ 2*u := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hy (by norm_num : (0:ℝ)≤2)
      simp [physicalQ,hz]
      exact Real.exp_le_exp.mpr (by linarith)
    · obtain ⟨ξ,hξ,he⟩ := physicalExponent_mvt hp (lt_of_le_of_ne hh0 (Ne.symm hz)) hu0
      have ht : 2*h*u/p ≤ 2*u/p := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (show 2*h ≤ 2 by linarith) hu0.le) hp.le
      have hx : ξ ≤ (1+2/p)*u := by
        calc
          ξ ≤ 1+2*h*u/p := hξ.2.le
          _ ≤ 1+2*u/p := by linarith
          _ ≤ _ := by
            have hdiff : (1+2/p)*u - (1+2*u/p) = u-1 := by ring
            linarith
      have hξpow := Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans hξ.1) hx
        (sub_nonpos.mpr hple)
      have hmul : 2*u*((1+2/p)*u)^(p-1) = 2*(1+2/p)^(p-1)*u^p := by
        rw [Real.mul_rpow (by positivity) hu0.le]
        have hpower : u^(p-1)*u = u^p := by
          rw [← Real.rpow_add_one (ne_of_gt hu0), sub_add_cancel]
        rw [← hpower]
        ring
      have hge : 2*(1+2/p)^(p-1)*u^p ≤ physicalExponent p h u := by
        rw [← hmul,he]
        exact mul_le_mul_of_nonneg_left hξpow (by positivity)
      simp [physicalQ,hz]
      exact Real.exp_le_exp.mpr (by linarith)

/-- The actual normalized profile has the weighted half-line moment
needed by the certified Volterra construction, for every fixed positive
p and 0≤h≤1. No asymptotic Taylor premise. -/
theorem physicalQ_moment {p h : ℝ} (hp : 0 < p) (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (a : ℝ) : IntegrableOn (momentDensity (physicalQ p h) a) (Ioi a) := by
  let c := tailCoef p
  let r := tailPower p
  let b := max a 1
  have hI : IntegrableOn (fun s : ℝ => s * Real.exp (-c*s^r)) (Ioi 0) := by
    simpa only [Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := r) (s := 1) (b := c)
        (by norm_num) (tailPower_pos hp) (tailCoef_pos hp)
  have hD : IntegrableOn (fun s => (1+|a|)*(s*Real.exp (-c*s^r))) (Ioi b) :=
    (hI.mono_set (Ioi_subset_Ioi (zero_le_one.trans (le_max_right a 1)))).const_mul _
  have hcont := momentDensity_continuous (physicalQ_continuous p h hp) a
  have htail : IntegrableOn (momentDensity (physicalQ p h) a) (Ioi b) := by
    apply hD.mono' hcont.aestronglyMeasurable
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    exact ae_of_all _ (fun s hs => by
      have hsa : a ≤ s := (le_max_left a 1).trans hs.le
      have hs1 : 1 ≤ s := (le_max_right a 1).trans hs.le
      have hQp := physicalQ_pos p h s
      have henv := physicalQ_tail_bound hp hh0 hh1 hs1
      change ‖(s-a) * |physicalQ p h s|‖ ≤ _
      rw [Real.norm_eq_abs,abs_of_pos hQp,abs_mul,abs_of_nonneg (sub_nonneg.mpr hsa),
        abs_of_pos hQp]
      have hwt : s-a ≤ (1+|a|)*s := by
        nlinarith [neg_le_abs a,mul_nonneg (abs_nonneg a) (sub_nonneg.mpr hs1)]
      calc
        _ ≤ ((1+|a|)*s)*Real.exp (-c*s^r) :=
          mul_le_mul hwt henv hQp.le (by positivity)
        _ = _ := by ring)
  exact integrable_ray_all hcont htail a

/-- The actual physical normalized terminal solution exists, solves
the ODE, and has both required terminal limits. This is a construction
for every parameter in the stated range, not an asymptotic claim. -/
theorem physical_terminal_solution {p h : ℝ} (hp : 0 < p) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    (∀ u, HasDerivAt (terminalSolution (physicalQ p h)) (terminalVelocity (physicalQ p h) u) u ∧
      HasDerivAt (terminalVelocity (physicalQ p h))
        (-physicalQ p h u*terminalSolution (physicalQ p h) u) u) ∧
    Tendsto (terminalSolution (physicalQ p h)) atTop (𝓝 1) ∧
    Tendsto (terminalVelocity (physicalQ p h)) atTop (𝓝 0) := by
  have hQ := physicalQ_continuous p h hp
  have hm := physicalQ_moment hp hh0 hh1 0
  exact ⟨terminalSolution_ode hQ hm,terminalSolution_tendsto_one hQ hm,
    terminalVelocity_tendsto_zero _⟩

#print axioms physicalExponent_mvt
#print axioms physicalQ_tail_bound
#print axioms physicalQ_moment
#print axioms physical_terminal_solution

end Svyable.AgingSpring
