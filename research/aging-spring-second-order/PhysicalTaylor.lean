/-
Copyright 2026 Sven Hardy Benson
Licensed under the Apache License, Version 2.0.
Exact physical Taylor coefficients and Lagrange remainders.
Long and Leander earlier analyses are credited; no priority claim
for the Taylor/Volterra mechanism itself.
-/
module
public import AgingProfile
public import VolterraSensitivity

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Svyable.AgingSpring

open Set MeasureTheory

/-- Exact third Taylor polynomial for positive real powers with a
fourth-derivative Lagrange point on the entire connecting segment. -/
theorem rpow_taylor_three (p x : ℝ) (hx : 0 < x) (hne : x ≠ 1) :
    ∃ ξ ∈ uIoo 1 x, x^p =
      1+p*(x-1)+p*(p-1)*(x-1)^2/2+p*(p-1)*(p-2)*(x-1)^3/6+
        p*(p-1)*(p-2)*(p-3)*ξ^(p-4)*(x-1)^4/24 := by
  have hne' : (1:ℝ) ≠ x := Ne.symm hne
  have hcd : ContDiffOn ℝ 4 (fun t : ℝ => t^p) (uIcc 1 x) := by
    intro t ht
    have htp : 0 < t := (lt_min zero_lt_one hx).trans_le ht.1
    exact (Real.contDiffAt_rpow_const (Or.inl (ne_of_gt htp))).contDiffWithinAt
  have hk (k : Nat) : iteratedDerivWithin k (fun t : ℝ => t^p) (uIcc 1 x) 1 =
      (descPochhammer ℝ k).eval p := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne')
      (Real.contDiffAt_rpow_const (Or.inl one_ne_zero)) left_mem_uIcc,
      iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const, Real.one_rpow,mul_one]
  have hpoly : taylorWithinEval (fun t : ℝ => t^p) 3 (uIcc 1 x) 1 x =
      1+p*(x-1)+p*(p-1)*(x-1)^2/2+p*(p-1)*(p-2)*(x-1)^3/6 := by
    rw [taylor_within_apply]
    simp_rw [hk,smul_eq_mul]
    norm_num [Finset.sum_range_succ,descPochhammer_succ_right] <;> ring
  obtain ⟨ξ,hξ,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=3) hne' hcd
  refine ⟨ξ,hξ,?_⟩
  rw [hpoly,iteratedDeriv_eq_iterate,Real.iter_deriv_rpow_const] at he
  norm_num [descPochhammer_succ_right] at he
  linarith

/-- Exact quadratic exponential polynomial with a cubic remainder. -/
theorem exp_taylor_two (x : ℝ) :
    ∃ ξ ∈ uIcc 0 x, Real.exp x = 1+x+x^2/2+Real.exp ξ*x^3/6 := by
  by_cases h : x = 0
  · subst x
    exact ⟨0,left_mem_uIcc,by norm_num⟩
  have hne : (0:ℝ) ≠ x := Ne.symm h
  have hk (k : Nat) :
      iteratedDerivWithin k Real.exp (uIcc 0 x) 0 = 1 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
      Real.contDiff_exp.contDiffAt left_mem_uIcc,iteratedDeriv_eq_iterate,
      Real.iter_deriv_exp,Real.exp_zero]
  have hpoly : taylorWithinEval Real.exp 2 (uIcc 0 x) 0 x = 1+x+x^2/2 := by
    rw [taylor_within_apply]
    simp_rw [hk,smul_eq_mul]
    norm_num [Finset.sum_range_succ]
    ring
  obtain ⟨ξ,hξ,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=2) hne
    Real.contDiff_exp.contDiffOn
  refine ⟨ξ,⟨hξ.1.le,hξ.2.le⟩,?_⟩
  rw [hpoly,iteratedDeriv_eq_iterate,Real.iter_deriv_exp] at he
  norm_num at he
  linarith

noncomputable def exponentA (p u : ℝ) : ℝ := 2*(p-1)/p*u^2
noncomputable def exponentB (p u : ℝ) : ℝ := (4/3)*(p-1)*(p-2)/p^2*u^3
noncomputable def exponentR (p u ξ : ℝ) : ℝ :=
  (2/3)*(p-1)*(p-2)*(p-3)/p^3*u^4*ξ^(p-4)

noncomputable def firstPotential (p u : ℝ) : ℝ :=
  -exponentA p u * universalQ u

noncomputable def secondPotential (p u : ℝ) : ℝ :=
  ((exponentA p u)^2/2-exponentB p u)*universalQ u

noncomputable def physicalPolynomial (p h u : ℝ) : ℝ :=
  universalQ u+h*firstPotential p u+h^2*secondPotential p u

noncomputable def physicalRemainder (p h u : ℝ) : ℝ :=
  physicalQ p h u - physicalPolynomial p h u

/-- Actual physical exponent, exact second-order terms and genuine
Lagrange remainder. Works for negative u too while the base is positive. -/
theorem exponent_taylor_exact {p h u : ℝ} (hp : 0 < p) (hh : 0 < h)
    (hbase : 0 < 1+2*h*u/p) :
    ∃ ξ ∈ uIcc 1 (1+2*h*u/p),
      physicalExponent p h u = 2*u+h*exponentA p u+h^2*exponentB p u+
        h^3*exponentR p u ξ := by
  by_cases hz : u = 0
  · subst u
    refine ⟨1,left_mem_uIcc,?_⟩
    simp [physicalExponent,exponentA,exponentB,exponentR]
  have hne : 1+2*h*u/p ≠ 1 := by
    intro he
    have ht : 2*h*u/p = 0 := by linarith
    exact (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hh.ne') hz) hp.ne') ht
  obtain ⟨ξ,hξ,he⟩ := rpow_taylor_three p _ hbase hne
  refine ⟨ξ,⟨hξ.1.le,hξ.2.le⟩,?_⟩
  unfold physicalExponent exponentA exponentB exponentR
  rw [he]
  field_simp <;> ring

/-- Exact coefficient and remainder composition at the physical
stiffness itself. No local asymptotic equivalence is assumed. -/
theorem physical_taylor_exact {p h u : ℝ} (hp : 0 < p) (hh : 0 < h)
    (hbase : 0 < 1+2*h*u/p) :
    ∃ ξ ∈ uIcc 1 (1+2*h*u/p),
      ∃ η ∈ uIcc 0 (-(physicalExponent p h u-2*u)),
        physicalRemainder p h u =
          universalQ u * (-h^3*exponentR p u ξ +
            ((physicalExponent p h u-2*u)^2-h^2*(exponentA p u)^2)/2) +
          Real.exp (-2*u+η)*(-(physicalExponent p h u-2*u))^3/6 := by
  obtain ⟨ξ,hξ,hExp⟩ := exponent_taylor_exact hp hh hbase
  let d := physicalExponent p h u-2*u
  obtain ⟨η,hη,he⟩ := exp_taylor_two (-d)
  refine ⟨ξ,hξ,η,hη,?_⟩
  have hq : physicalQ p h u = universalQ u * Real.exp (-d) := by
    simp only [physicalQ,hh.ne',if_false,universalQ]
    rw [← Real.exp_add]
    congr 1
    dsimp only [d]
    ring
  have hd : d = h*exponentA p u+h^2*exponentB p u+h^3*exponentR p u ξ := by
    dsimp only [d]
    rw [hExp]
    ring
  unfold physicalRemainder physicalPolynomial firstPotential secondPotential
  rw [hq,he,Real.exp_add]
  change _ = universalQ u * (-h^3*exponentR p u ξ +
    (d^2-h^2*(exponentA p u)^2)/2) + universalQ u*Real.exp η*(-d)^3/6
  rw [hd]
  ring

#print axioms rpow_taylor_three
#print axioms exp_taylor_two
#print axioms exponent_taylor_exact
#print axioms physical_taylor_exact

/-- The exact Lagrange point is priced on its own segment rather than
extrapolating a local Taylor estimate over the whole ray. -/
theorem physical_taylor_pointwise {p h u : ℝ} (hp : 0 < p) (hh : 0 < h)
    (hh1 : h ≤ 1) (hbase : 0 < 1+2*h*u/p) :
    ∃ ξ ∈ uIcc 1 (1+2*h*u/p),
      |physicalRemainder p h u| ≤ h^3 * max (universalQ u) (physicalQ p h u) *
        ((|exponentA p u|+|exponentB p u|+|exponentR p u ξ|) +
          (|exponentA p u|+|exponentB p u|+|exponentR p u ξ|)^2 +
          (|exponentA p u|+|exponentB p u|+|exponentR p u ξ|)^3/6) := by
  obtain ⟨ξ,hξ,hExp⟩ := exponent_taylor_exact hp hh hbase
  let d := physicalExponent p h u-2*u
  let A := exponentA p u
  let B := exponentB p u
  let R := exponentR p u ξ
  let S := |A|+|B|+|R|
  let Q := max (universalQ u) (physicalQ p h u)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hq0 : 0 ≤ universalQ u := by unfold universalQ; positivity
  have hQ : 0 ≤ Q := hq0.trans (le_max_left _ _)
  have hh2 : h^2 ≤ h := by nlinarith [mul_nonneg hh.le (sub_nonneg.mpr hh1)]
  have hh3 : h^3 ≤ h^2 := by nlinarith [mul_nonneg (sq_nonneg h) (sub_nonneg.mpr hh1)]
  have hd : d = h*A+h^2*B+h^3*R := by
    dsimp only [d,A,B,R]
    rw [hExp]
    ring
  have h1 : |d-h*A| ≤ h^2*S := by
    rw [hd,show h*A+h^2*B+h^3*R-h*A = h^2*B+h^3*R by ring]
    calc
      _ ≤ |h^2*B|+|h^3*R| := abs_add_le _ _
      _ = h^2*|B|+h^3*|R| := by rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤h^2),abs_of_nonneg (by positivity : 0≤h^3)]
      _ ≤ _ := by dsimp only [S]; nlinarith [mul_le_mul_of_nonneg_right hh3 (abs_nonneg R),mul_nonneg (sq_nonneg h) (abs_nonneg A)]
  have h2 : |d| ≤ h*S := by
    rw [hd]
    calc
      _ ≤ |h*A+h^2*B|+|h^3*R| := abs_add_le _ _
      _ ≤ |h*A|+|h^2*B|+|h^3*R| := add_le_add_right (abs_add_le _ _) _
      _ = h*|A|+h^2*|B|+h^3*|R| := by rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hh.le,abs_of_nonneg (by positivity : 0≤h^2),abs_of_nonneg (by positivity : 0≤h^3)]
      _ ≤ _ := by dsimp only [S]; nlinarith [mul_le_mul_of_nonneg_right hh2 (abs_nonneg B),mul_le_mul_of_nonneg_right (hh3.trans hh2) (abs_nonneg R)]
  have h3 : |d+h*A| ≤ 2*h*S := by
    calc
      _ ≤ |d|+|h*A| := abs_add_le _ _
      _ ≤ h*S+h*|A| := by rw [abs_mul,abs_of_nonneg hh.le]; linarith
      _ ≤ _ := by dsimp only [S]; nlinarith [mul_nonneg hh.le (abs_nonneg B),mul_nonneg hh.le (abs_nonneg R)]
  have h4 : |d^2-h^2*A^2| ≤ 2*h^3*S^2 := by
    rw [show d^2-h^2*A^2=(d-h*A)*(d+h*A) by ring,abs_mul]
    calc
      _ ≤ (h^2*S)*(2*h*S) := mul_le_mul h1 h3 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have h5 : |d|^3 ≤ h^3*S^3 := by
    convert pow_le_pow_left₀ (abs_nonneg d) h2 3 using 1 <;> ring
  obtain ⟨η,hη,he⟩ := exp_taylor_two (-d)
  have hq : physicalQ p h u = universalQ u * Real.exp (-d) := by
    simp only [physicalQ,hh.ne',if_false,universalQ]
    rw [← Real.exp_add]
    congr 1
    dsimp only [d]
    ring
  have hηQ : Real.exp (-2*u+η) ≤ Q := by
    by_cases ht : η ≤ 0
    · exact (Real.exp_le_exp.mpr (by linarith : -2*u+η ≤ -2*u)).trans (le_max_left _ _)
    · have hη' : η ≤ -d := by
        have hu := hη.2
        rw [max_eq_right (show 0 ≤ -d by
          by_contra! hn
          rw [max_eq_left hn.le] at hu
          exact ht hu)] at hu
        exact hu
      have hEq : Real.exp (-2*u+-d) = physicalQ p h u := by rw [hq,universalQ,Real.exp_add]
      calc
        _ ≤ Real.exp (-2*u+-d) := Real.exp_le_exp.mpr (by linarith)
        _ = physicalQ p h u := hEq
        _ ≤ Q := le_max_right _ _
  have hRem : physicalRemainder p h u =
      universalQ u * (-h^3*R + (d^2-h^2*A^2)/2) + Real.exp (-2*u+η)*(-d)^3/6 := by
    unfold physicalRemainder physicalPolynomial firstPotential secondPotential
    rw [hq,he,Real.exp_add]
    change _ = universalQ u * (-h^3*R + (d^2-h^2*A^2)/2) + universalQ u*Real.exp η*(-d)^3/6
    rw [hd]
    dsimp only [A,B,R]
    ring
  have hR : |R| ≤ S := by dsimp [S]; linarith [abs_nonneg A, abs_nonneg B]
  have h6 : |-h^3*R + (d^2-h^2*A^2)/2| ≤ h^3*(S+S^2) := by
    calc
      _ ≤ |-h^3*R|+|(d^2-h^2*A^2)/2| := abs_add_le _ _
      _ = h^3*|R|+|d^2-h^2*A^2|/2 := by rw [abs_mul,abs_neg,abs_of_nonneg (by positivity : 0≤h^3),abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hR (by positivity : 0≤h^3)]
  refine ⟨ξ,hξ,?_⟩
  change |physicalRemainder p h u| ≤ h^3*Q*(S+S^2+S^3/6)
  rw [hRem]
  calc
    _ ≤ |universalQ u * (-h^3*R+(d^2-h^2*A^2)/2)| +
      |Real.exp (-2*u+η)*(-d)^3/6| := abs_add_le _ _
    _ = universalQ u * |-h^3*R+(d^2-h^2*A^2)/2| +
      Real.exp (-2*u+η)*|d|^3/6 := by
        rw [abs_mul,abs_of_nonneg hq0,abs_div,abs_mul,abs_of_nonneg (Real.exp_pos _).le,abs_pow,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤6)]
    _ ≤ Q*(h^3*(S+S^2)) + Q*(h^3*S^3)/6 := by
      apply add_le_add
      · exact mul_le_mul (le_max_left _ _) h6 (abs_nonneg _) hQ
      · exact div_le_div_of_nonneg_right (mul_le_mul hηQ h5 (by positivity) hQ) (by norm_num)
    _ = _ := by ring

#print axioms physical_taylor_pointwise


end Svyable.AgingSpring
