/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LicensedCost

/-!
# Dyadic cutoff for the licensed Romanoff proof

Use z = 2^(J/t), where J = floor(log₂ X), rather than a real root.
The sieve remainder is controlled by a purely natural-number exponential
inequality. Mertens II controls J times the sieve volume.
-/

@[expose] public noncomputable section

open Finset Filter
open scoped BigOperators Nat Topology Classical

namespace LicensedRomanoff

theorem volume_upper {W z : ℕ} (hW : 2 ≤ W) (hz : W ≤ z) :
    volume W z ≤ Real.exp (40 / Real.log W) * Real.log W / Real.log z := by
  have hLW : 0 < Real.log (W : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < W by omega))
  have hLz : 0 < Real.log (z : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  let P := (Ioc W z).filter Nat.Prime
  have hprod : volume W z ≤ ∏ p ∈ P, Real.exp (-(1 : ℝ) / p) := by
    unfold volume
    apply Finset.prod_le_prod₀
    · intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
      have hi : (1 : ℝ) / p ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      linarith
    · intro p _
      calc
        1 - 1/(p : ℝ) = -(1 : ℝ)/p + 1 := by ring
        _ ≤ _ := Real.add_one_le_exp _
  have hsum : Real.log (Real.log z / Real.log W) - 40 / Real.log W ≤
      ∑ p ∈ P, (1 : ℝ) / p := by
    have h := JSP000704.abs_mertens_second_Ioc_le hW hz
    have hh := (abs_le.mp h).1
    dsimp only [P]
    linarith
  calc
    _ ≤ ∏ p ∈ P, Real.exp (-(1 : ℝ) / p) := hprod
    _ = Real.exp (-(∑ p ∈ P, (1 : ℝ) / p)) := by
      rw [← Real.exp_sum, ← Finset.sum_neg_distrib]
      apply congrArg Real.exp
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ ≤ Real.exp (40 / Real.log W - Real.log (Real.log z / Real.log W)) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = _ := by
      rw [Real.exp_sub, Real.exp_log (by positivity)]
      field_simp
      <;> ring

/-- An elementary finite threshold for quadratic growth relative to 2^m. -/
theorem polynomial_le_exponential (m : ℕ) (hm : 16 ≤ m) :
    18*m^2 ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hstep : 18*(m+1)^2 ≤ 2*(18*m^2) := by nlinarith
    calc
      _ ≤ 2*(18*m^2) := hstep
      _ ≤ 2*2^m := Nat.mul_le_mul_left 2 ih
      _ = 2^(m+1) := by rw [pow_succ]; omega

theorem cutoff_remainder {J t b : ℕ} (hJ : 32 ≤ J)
    (ht : 32*(b+2) ≤ t) :
    (J : ℝ)^2 * remainder (2^(J/t)) b ≤ (2^J : ℕ) := by
  let m := J/2
  let z := 2^(J/t)
  have hm : 16 ≤ m := by dsimp [m]; omega
  have hJm : J ≤ 3*m := by dsimp [m]; omega
  have hz : 1 ≤ z := by
    have hzpos : 0 < z := by dsimp [z]; positivity
    omega
  have hdiv := Nat.div_mul_le_self J t
  have h2div : 2*((J/t)*(8*b+17)) ≤ J := by
    have hT : 2*(8*b+17) ≤ t := by omega
    have h := Nat.mul_le_mul_left (J/t) hT
    nlinarith
  have hzp : z^(8*b+17) ≤ 2^m := by
    dsimp only [z]
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by dsimp [m]; omega)
  have hr : remainder z b ≤ (2 : ℝ)*(2^m : ℕ) := by
    unfold remainder
    have hz' : (1 : ℝ) ≤ z := by exact_mod_cast hz
    have h := mul_le_mul_of_nonneg_right (show (z:ℝ)+1 ≤ 2*z by linarith)
      (show 0 ≤ (z:ℝ)^(8*b+16) by positivity)
    have hp : (z : ℝ)^(8*b+17) ≤ (2^m : ℕ) := by exact_mod_cast hzp
    rw [show 8*b+17 = (8*b+16)+1 by omega, pow_succ] at hp
    nlinarith
  have hpol := polynomial_le_exponential m hm
  have hJpol : 2*J^2 ≤ 2^m := by nlinarith
  have hJpolR : 2*(J:ℝ)^2 ≤ (2^m:ℕ) := by exact_mod_cast hJpol
  have hpow : (2^m : ℕ) * 2^m ≤ 2^J := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by dsimp [m]; omega)
  calc
    _ ≤ (J:ℝ)^2 * (2 * (2^m:ℕ)) := mul_le_mul_of_nonneg_left hr (sq_nonneg _)
    _ = (2*(J:ℝ)^2) * (2^m:ℕ) := by ring
    _ ≤ ((2^m:ℕ):ℝ) * (2^m:ℕ) := mul_le_mul_of_nonneg_right hJpolR (by positivity)
    _ ≤ _ := by exact_mod_cast hpow

theorem cutoff_volume {W J t : ℕ} (hW : 2 ≤ W) (ht : 0 < t)
    (hJ : 2*t ≤ J) (hz : W ≤ 2^(J/t)) :
    (J : ℝ) * volume W (2^(J/t)) ≤
      2 * (t : ℝ) * Real.exp (40 / Real.log W) * Real.log W / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLW : 0 < Real.log (W : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < W by omega))
  have hq : 1 ≤ J/t := (Nat.le_div_iff_mul_le ht).mpr (by omega)
  have hJq : J ≤ 2*t*(J/t) := by
    have h1 := Nat.div_add_mod J t
    have h2 := Nat.mod_lt J ht
    have h3 := Nat.mul_le_mul_left t hq
    nlinarith
  have hV := volume_upper hW hz
  push_cast at hV
  rw [Real.log_pow] at hV
  have hd : 0 < ((J/t:ℕ):ℝ)*Real.log 2 := by positivity
  have h1 := (le_div_iff₀ hd).mp hV
  have h2 := mul_le_mul_of_nonneg_right (show (J:ℝ) ≤ 2*(t:ℝ)*((J/t:ℕ):ℝ) by
    exact_mod_cast hJq)
    (show 0 ≤ volume W (2^(J/t))*Real.log 2 by
      exact mul_nonneg (volume_nonneg _ _) hlog2.le)
  apply (le_div_iff₀ hlog2).mpr
  nlinarith only [h2, mul_le_mul_of_nonneg_left h1
    (show 0 ≤ 2*(t:ℝ) by positivity)]

end LicensedRomanoff

#print axioms LicensedRomanoff.volume_upper
#print axioms LicensedRomanoff.cutoff_remainder
#print axioms LicensedRomanoff.cutoff_volume
