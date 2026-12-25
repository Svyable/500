/-
Copyright 2026 Sven Hardy Benson
Licensed under the Apache License, Version 2.0.
Universal exponential profile, directly from the actual improper integral.
The polynomial-exponential recurrence is established in Long Paper I §6;
we use no external Bessel library. No priority claim for this classical case.
-/
module
public import VolterraSolution

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Svyable.AgingSpring

open MeasureTheory Set Filter NormedSpace
open scoped Topology

noncomputable def universalQ (u : ℝ) : ℝ := Real.exp (-2*u)

/-- Exact improper exponential kernel moment at every positive rate.
Integrability is proved by the nonnegative FTC, not assumed. -/
theorem exponential_kernel_integral (r u : ℝ) (hr : 0 < r) :
    IntegrableOn (fun s => (s-u)*Real.exp (-r*s)) (Ioi u) ∧
      (∫ s in Ioi u, (s-u)*Real.exp (-r*s)) = Real.exp (-r*u)/r^2 := by
  let F : ℝ → ℝ := fun s =>
    -(1/r)*(s*Real.exp (-r*s)) + (u/r-1/r^2)*Real.exp (-r*s)
  have hd (s : ℝ) : HasDerivAt F ((s-u)*Real.exp (-r*s)) s := by
    have hE := ((hasDerivAt_id s).const_mul (-r)).exp
    have hD := ((hasDerivAt_id s).mul hE).const_mul (-(1/r))
    have hG := hE.const_mul (u/r-1/r^2)
    convert hD.add hG using 1
    · rfl
    · simp only [id_eq]
      field_simp
      ring
  have hE0 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 r hr
  have hE1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 r hr
  simp only [Real.rpow_zero,one_mul] at hE0
  simp only [Real.rpow_one] at hE1
  have hlim : Tendsto F atTop (𝓝 0) := by
    simpa only [F,mul_zero,add_zero] using
      (hE1.const_mul (-(1/r))).add (hE0.const_mul (u/r-1/r^2))
  have hp (s : ℝ) (hs : s ∈ Ioi u) : 0 ≤ (s-u)*Real.exp (-r*s) :=
    mul_nonneg (sub_nonneg.mpr hs.le) (Real.exp_pos _).le
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' (fun s _ => hd s) hp hlim,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun s _ => hd s) hp hlim]
  unfold F
  field_simp
  ring

theorem universal_moment_integrable (u : ℝ) :
    IntegrableOn (momentDensity universalQ u) (Ioi u) := by
  have he : momentDensity universalQ u = (fun s => (s-u)*Real.exp (-2*s)) := by
    funext s
    simp [momentDensity,universalQ,abs_of_pos (Real.exp_pos _)]
  rw [he]
  exact (exponential_kernel_integral 2 u (by norm_num)).1

theorem universal_moment (u : ℝ) :
    rayMoment universalQ u u = Real.exp (-2*u)/4 := by
  unfold rayMoment rayTail
  simpa [momentDensity,universalQ,abs_of_pos (Real.exp_pos _),show (2:ℝ)^2=4 by norm_num] using
    (exponential_kernel_integral 2 u (by norm_num)).2

/-- The genuine exponential monomial client of the Volterra integral.
Each application raises the rate by 2 and pays the exact square. -/
theorem universal_step_exp (n : Nat) (c u : ℝ) :
    rayVolterra universalQ (fun s => c*Real.exp (-(2*(n:ℝ))*s)) u =
      c*Real.exp (-(2*((n+1 : Nat):ℝ))*u)/(4*((n+1 : Nat):ℝ)^2) := by
  unfold rayVolterra universalQ
  have he : (fun s : ℝ => (s-u)*Real.exp (-2*s)*(c*Real.exp (-(2*(n:ℝ))*s))) =
      (fun s => c*((s-u)*Real.exp (-(2*((n+1 : Nat):ℝ))*s))) := by
    funext s
    calc
      _ = c*((s-u)*(Real.exp (-2*s)*Real.exp (-(2*(n:ℝ))*s))) := by ring
      _ = _ := by
        rw [← Real.exp_add, show -2*s + -(2*(n:ℝ))*s = -(2*((n+1 : Nat):ℝ))*s by
          push_cast; ring]
  rw [he,integral_const_mul,
    (exponential_kernel_integral (2*((n+1 : Nat):ℝ)) u (by positivity)).2]
  ring

theorem universal_iterate (n : Nat) (u : ℝ) :
    rayIterate universalQ (fun _ => 1) n u =
      Real.exp (-(2*(n:ℝ))*u)/(4^n*(n.factorial:ℝ)^2) := by
  induction n generalizing u with
  | zero => simp [rayIterate]
  | succ n ih =>
    have he : rayIterate universalQ (fun _ => 1) n =
        (fun s => (1/(4^n*(n.factorial:ℝ)^2))*Real.exp (-(2*(n:ℝ))*s)) := by
      funext s
      rw [ih s]
      ring
    rw [rayIterate,he,universal_step_exp]
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    field_simp
    ring

/-- Exact Bessel-library-free representation. This equality is with the
constructed actual Volterra terminal branch, not a named special function. -/
noncomputable def universalSeries (x : ℝ) : ℝ :=
  ∑' n : Nat, (-1 : ℝ)^n*x^n/(n.factorial:ℝ)^2

theorem universal_terminal_series (u : ℝ) :
    terminalSolution universalQ u = universalSeries (Real.exp (-2*u)/4) := by
  unfold terminalSolution rayResponse universalSeries
  congr 1
  funext n
  unfold responseTerm
  rw [universal_iterate,div_pow,← Real.exp_nat_mul]
  rw [show (n:ℝ)*(-2*u) = -(2*(n:ℝ))*u by ring]
  ring

#print axioms exponential_kernel_integral
#print axioms universal_moment_integrable
#print axioms universal_moment
#print axioms universal_step_exp
#print axioms universal_iterate
#print axioms universal_terminal_series

end Svyable.AgingSpring
