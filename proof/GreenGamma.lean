
/-
Erdős #241 — Green B3 bound: independent certification of the γ(p) > 1/7 piece.

Label: PURE Lean-certified analytic core piece + conditional interface.
NOT a complete B3 upper bound, NOT a priority claim.
Duplicate-check note: nil-commits/Arithmetica4 claims ((699/200)^(1/3)+ε)N^(1/3)
(zero-gap claimed, not independently verified by us); this is an independent
certification/audit of Green's constant route (Acta Arith. C.4 (2001), §5).
-/
module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

open Real intervalIntegral Set Filter Finset

namespace Green241

noncomputable section

/-- Green's test function, eq. (25): `p(x) = 5/2 - 40 (x - 1/2)^4`.
    Note the fourth power: the quadratic variant has integral `-5/6 ≠ 2`. -/
def p (x : ℝ) : ℝ := 5 / 2 - 40 * (x - 1 / 2) ^ 4

/-- Real amplitude: `amp r = ∫₀¹ p(x) cos(πr(x-1/2)) dx`, so that
    `p̃(πr) = e^{iπr/2} amp r` for Green's `p̃(λ) = ∫₀¹ p(x) e^{ixλ} dx`. -/
def amp (r : ℕ) : ℝ := ∫ x in (0:ℝ)..1, p x * cos (π * r * (x - 1 / 2))

/-- Green's Fourier transform on ℝ at `λ = πr`: `p̃(πr) = ∫₀¹ p(x) e^{iπr x} dx`. -/
def ptilde (r : ℕ) : ℂ :=
  ∫ x in (0:ℝ)..1, (p x : ℂ) * Complex.exp ((π * r * x : ℝ) * Complex.I)

theorem integral_p : ∫ x in (0:ℝ)..1, p x = 2 := by
  have hderiv : ∀ x ∈ Set.uIcc (0:ℝ) 1,
      HasDerivAt (fun x => 5/2 * x - 8 * (x - 1/2) ^ 5) (p x) x := by
    intro x _
    have hu : HasDerivAt (fun x : ℝ => x - 1/2) 1 x :=
      (hasDerivAt_id' x).sub_const (1/2 : ℝ)
    have h := ((hasDerivAt_id' x).const_mul (5/2 : ℝ)).sub ((hu.pow 5).const_mul 8)
    convert h using 1
    simp only [p]; ring
  have hcont : Continuous p := by unfold p; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable 0 1)]
  norm_num

theorem p_symm (x : ℝ) : p (1 - x) = p x := by
  simp only [p]
  ring_nf

theorem integral_p_sin (r : ℕ) :
    ∫ x in (0:ℝ)..1, p x * sin (π * r * (x - 1 / 2)) = 0 := by
  have h := intervalIntegral.integral_comp_sub_left
    (fun x => p x * sin (π * r * (x - 1 / 2))) (1 : ℝ) (a := 0) (b := 1)
  simp only [sub_zero, sub_self] at h
  have h2 : (∫ x in (0:ℝ)..1, p x * sin (π * r * (x - 1 / 2)))
      = - ∫ x in (0:ℝ)..1, p x * sin (π * r * (x - 1 / 2)) := by
    calc (∫ x in (0:ℝ)..1, p x * sin (π * r * (x - 1 / 2)))
        = ∫ x in (0:ℝ)..1, p (1 - x) * sin (π * r * (1 - x - 1 / 2)) := h.symm
      _ = ∫ x in (0:ℝ)..1, -(p x * sin (π * r * (x - 1 / 2))) := by
          apply intervalIntegral.integral_congr
          intro x _
          show p (1 - x) * sin (π * r * (1 - x - 1 / 2))
            = -(p x * sin (π * r * (x - 1 / 2)))
          rw [p_symm]
          have harg : π * r * (1 - x - 1 / 2) = -(π * r * (x - 1 / 2)) := by ring
          rw [harg, sin_neg]
          ring
      _ = - ∫ x in (0:ℝ)..1, p x * sin (π * r * (x - 1 / 2)) :=
          intervalIntegral.integral_neg
  linarith

theorem ptilde_eq (r : ℕ) :
    ptilde r = Complex.exp ((π * r / 2 : ℝ) * Complex.I) * (amp r : ℂ) := by
  have hcont_cos : Continuous (fun x => p x * cos (π * r * (x - 1 / 2))) := by
    unfold p; fun_prop
  have hcont_sin : Continuous (fun x => p x * sin (π * r * (x - 1 / 2))) := by
    unfold p; fun_prop
  have hint : ptilde r
      = Complex.exp ((π * r / 2 : ℝ) * Complex.I) *
        ∫ x in (0:ℝ)..1, ((p x * cos (π * r * (x - 1 / 2)) : ℝ) : ℂ)
          + Complex.I * ((p x * sin (π * r * (x - 1 / 2)) : ℝ) : ℂ) := by
    rw [ptilde, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    show (p x : ℂ) * Complex.exp ((π * r * x : ℝ) * Complex.I)
      = Complex.exp ((π * r / 2 : ℝ) * Complex.I) *
        (((p x * cos (π * r * (x - 1 / 2)) : ℝ) : ℂ)
          + Complex.I * ((p x * sin (π * r * (x - 1 / 2)) : ℝ) : ℂ))
    have hexp : Complex.exp ((π * r * x : ℝ) * Complex.I)
        = Complex.exp ((π * r / 2 : ℝ) * Complex.I) *
          (Real.cos (π * r * (x - 1 / 2)) + Real.sin (π * r * (x - 1 / 2)) * Complex.I) := by
      rw [← Complex.exp_ofReal_mul_I, ← Complex.exp_add]
      congr 1
      push_cast; ring
    rw [hexp]
    push_cast
    ring
  have hcont_cosC : Continuous
      (fun x => ((p x * cos (π * r * (x - 1 / 2)) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp hcont_cos
  have hcont_sinC : Continuous
      (fun x => Complex.I * ((p x * sin (π * r * (x - 1 / 2)) : ℝ) : ℂ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp hcont_sin)
  rw [hint, intervalIntegral.integral_add
    (hcont_cosC.intervalIntegrable 0 1) (hcont_sinC.intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, integral_p_sin]
  simp [amp]

theorem norm_ptilde (r : ℕ) : ‖ptilde r‖ = |amp r| := by
  rw [ptilde_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs]

/-- Antiderivative of `p(x) cos(πr(x-1/2))` (for `r ≠ 0`). -/
def anti (r : ℕ) (x : ℝ) : ℝ :=
  (5 / (2 * (π * r)) - 960 / (π * r) ^ 5 + 480 * (x - 1/2) ^ 2 / (π * r) ^ 3
    - 40 * (x - 1/2) ^ 4 / (π * r)) * sin (π * r * (x - 1/2))
  + (960 * (x - 1/2) / (π * r) ^ 4 - 160 * (x - 1/2) ^ 3 / (π * r) ^ 2)
    * cos (π * r * (x - 1/2))

set_option maxHeartbeats 1600000 in
theorem hasDerivAt_anti {r : ℕ} (hr : r ≠ 0) (x : ℝ) :
    HasDerivAt (anti r) (p x * cos (π * r * (x - 1 / 2))) x := by
  have hk : (π * (r : ℝ)) ≠ 0 := by
    apply mul_ne_zero Real.pi_ne_zero
    exact_mod_cast hr
  have hu : HasDerivAt (fun x : ℝ => x - 1/2) 1 x := (hasDerivAt_id' x).sub_const (1/2 : ℝ)
  have hsin : HasDerivAt (fun x : ℝ => sin (π * r * (x - 1/2)))
      (cos (π * r * (x - 1/2)) * (π * r)) x := by
    have h := (Real.hasDerivAt_sin (π * r * (x - 1/2))).comp x (hu.const_mul (π * r))
    convert h using 1
    · ext y; simp only [Function.comp_apply]
    · ring
  have hcos : HasDerivAt (fun x : ℝ => cos (π * r * (x - 1/2)))
      (-sin (π * r * (x - 1/2)) * (π * r)) x := by
    have h := (Real.hasDerivAt_cos (π * r * (x - 1/2))).comp x (hu.const_mul (π * r))
    convert h using 1
    · ext y; simp only [Function.comp_apply]
    · ring
  have hP : HasDerivAt
      (fun x : ℝ => 5 / (2 * (π * r)) - 960 / (π * r) ^ 5
        + 480 * (x - 1/2) ^ 2 / (π * r) ^ 3 - 40 * (x - 1/2) ^ 4 / (π * r))
      (480 * (2 * (x - 1/2)) / (π * r) ^ 3 - 40 * (4 * (x - 1/2) ^ 3) / (π * r)) x := by
    have h1 := ((hu.pow 2).const_mul 480).div_const ((π * r) ^ 3)
    have h2 := ((hu.pow 4).const_mul 40).div_const (π * r)
    have h := ((hasDerivAt_const x (5 / (2 * (π * r)) - 960 / (π * r) ^ 5)).add h1).sub h2
    convert h using 1
    simp
  have hQ : HasDerivAt
      (fun x : ℝ => 960 * (x - 1/2) / (π * r) ^ 4 - 160 * (x - 1/2) ^ 3 / (π * r) ^ 2)
      (960 / (π * r) ^ 4 - 160 * (3 * (x - 1/2) ^ 2) / (π * r) ^ 2) x := by
    have h1 := (hu.const_mul 960).div_const ((π * r) ^ 4)
    have h2 := ((hu.pow 3).const_mul 160).div_const ((π * r) ^ 2)
    have h := h1.sub h2
    convert h using 1
    simp
  have h := (hP.mul hsin).add (hQ.mul hcos)
  convert h using 1
  · ext y; simp only [anti, Pi.add_apply, Pi.mul_apply]
  · simp only [p]
    field_simp
    ring

theorem amp_eq {r : ℕ} (hr : r ≠ 0) :
    amp r = 2 * ((120 / (π * r) ^ 3 - 960 / (π * r) ^ 5) * sin (π * r / 2)
      + (480 / (π * r) ^ 4 - 20 / (π * r) ^ 2) * cos (π * r / 2)) := by
  have hk : (π * (r : ℝ)) ≠ 0 :=
    mul_ne_zero Real.pi_ne_zero (by exact_mod_cast hr)
  have hcont : Continuous (fun x => p x * cos (π * r * (x - 1 / 2))) := by
    unfold p; fun_prop
  rw [amp, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_anti hr x) (hcont.intervalIntegrable 0 1)]
  have h1 : π * (r : ℝ) * (1 - 1/2) = π * r / 2 := by ring
  have h0 : π * (r : ℝ) * (0 - 1/2) = -(π * r / 2) := by ring
  simp only [anti, h1, h0, sin_neg, cos_neg]
  field_simp
  ring

theorem abs_amp_even {m : ℕ} (hm : 1 ≤ m) :
    |amp (2 * m)| = 40 / (π ^ 2 * (2 * m) ^ 2) - 960 / (π ^ 4 * (2 * m) ^ 4) := by
  have hr : (2 * m) ≠ 0 := by omega
  rw [amp_eq hr]
  have hsin : sin (π * (2 * m : ℕ) / 2) = 0 := by
    have : π * ((2 * m : ℕ) : ℝ) / 2 = m * π := by push_cast; ring
    rw [this, Real.sin_nat_mul_pi]
  have hcos : cos (π * (2 * m : ℕ) / 2) = (-1) ^ m := by
    have : π * ((2 * m : ℕ) : ℝ) / 2 = m * π := by push_cast; ring
    rw [this, Real.cos_nat_mul_pi]
  rw [hsin, hcos]
  have hpos : (0:ℝ) < 40 / (π ^ 2 * (2 * m) ^ 2) - 960 / (π ^ 4 * (2 * m) ^ 4) := by
    have hpi : (3.141592 : ℝ) < π := Real.pi_gt_d6
    have hm2 : (2:ℝ) ≤ 2 * m := by exact_mod_cast (by omega : 2 ≤ 2 * m)
    rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]
    have key : (24 : ℝ) < π ^ 2 * (2 * (m : ℝ)) ^ 2 := by
      nlinarith [hpi, hm2, Real.pi_pos, sq_nonneg (π - 3.141592),
        mul_pos Real.pi_pos (show (0:ℝ) < (m : ℝ) by exact_mod_cast hm)]
    have hmul := mul_lt_mul_of_pos_right key
      (show (0:ℝ) < 40 * (π ^ 2 * (2 * (m : ℝ)) ^ 2) by positivity)
    nlinarith [hmul]
  have heq : 2 * ((120 / (π * (2 * m : ℕ)) ^ 3 - 960 / (π * (2 * m : ℕ)) ^ 5) * 0
      + (480 / (π * (2 * m : ℕ)) ^ 4 - 20 / (π * (2 * m : ℕ)) ^ 2) * (-1) ^ m)
      = (-1) ^ m * (-(40 / (π ^ 2 * (2 * m) ^ 2) - 960 / (π ^ 4 * (2 * m) ^ 4))) := by
    push_cast
    field_simp
    ring
  rw [heq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_neg, abs_of_pos hpos]

theorem abs_amp_odd (m : ℕ) :
    |amp (2 * m + 1)| = 240 / (π ^ 3 * (2 * m + 1) ^ 3)
      - 1920 / (π ^ 5 * (2 * m + 1) ^ 5) := by
  have hr : (2 * m + 1) ≠ 0 := by omega
  rw [amp_eq hr]
  have harg : π * ((2 * m + 1 : ℕ) : ℝ) / 2 = m * π + π / 2 := by push_cast; ring
  have hsin : sin (π * (2 * m + 1 : ℕ) / 2) = (-1) ^ m := by
    rw [harg, Real.sin_add, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hcos : cos (π * (2 * m + 1 : ℕ) / 2) = 0 := by
    rw [harg, Real.cos_add, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  rw [hsin, hcos]
  have hpos : (0:ℝ) < 240 / (π ^ 3 * (2 * m + 1) ^ 3)
      - 1920 / (π ^ 5 * (2 * m + 1) ^ 5) := by
    have hpi : (3.141592 : ℝ) < π := Real.pi_gt_d6
    have hm1 : (1:ℝ) ≤ 2 * m + 1 := by exact_mod_cast (by omega : 1 ≤ 2 * m + 1)
    rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]
    have key : (8 : ℝ) < π ^ 2 * (2 * (m : ℝ) + 1) ^ 2 := by
      nlinarith [hpi, hm1, Real.pi_pos, sq_nonneg (π - 3.141592)]
    have hmul := mul_lt_mul_of_pos_right key
      (show (0:ℝ) < 240 * (π ^ 3 * (2 * (m : ℝ) + 1) ^ 3) by positivity)
    nlinarith [hmul]
  have heq : 2 * ((120 / (π * (2 * m + 1 : ℕ)) ^ 3 - 960 / (π * (2 * m + 1 : ℕ)) ^ 5)
        * (-1) ^ m
      + (480 / (π * (2 * m + 1 : ℕ)) ^ 4 - 20 / (π * (2 * m + 1 : ℕ)) ^ 2) * 0)
      = (-1) ^ m * (240 / (π ^ 3 * (2 * m + 1) ^ 3)
        - 1920 / (π ^ 5 * (2 * m + 1) ^ 5)) := by
    push_cast
    field_simp
    ring
  rw [heq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hpos]

/-- Green eq. (26), even case, as a statement about `‖p̃(πr)‖`. -/
theorem norm_ptilde_even {m : ℕ} (hm : 1 ≤ m) :
    ‖ptilde (2 * m)‖ = 40 / (π ^ 2 * (2 * m) ^ 2) - 960 / (π ^ 4 * (2 * m) ^ 4) := by
  rw [norm_ptilde, abs_amp_even hm]

/-- Green eq. (26), odd case. -/
theorem norm_ptilde_odd (m : ℕ) :
    ‖ptilde (2 * m + 1)‖ = 240 / (π ^ 3 * (2 * m + 1) ^ 3)
      - 1920 / (π ^ 5 * (2 * m + 1) ^ 5) := by
  rw [norm_ptilde, abs_amp_odd m]

/- Coefficient bounds from `3.141592 < π < 3.141593` (Mathlib `Real.pi_gt_d6/lt_d6`). -/
theorem coeff_even1 : 40 / π ^ 2 ≤ 405285 / 100000 := by
  have h : (3.141592 : ℝ) < π := Real.pi_gt_d6
  rw [div_le_iff₀ (by positivity)]
  nlinarith [pow_lt_pow_left₀ h (by norm_num : (0:ℝ) ≤ 3.141592) (by norm_num : 2 ≠ 0)]

theorem coeff_even2 : 985533 / 100000 ≤ 960 / π ^ 4 := by
  have h : π < (3.141593 : ℝ) := Real.pi_lt_d6
  rw [le_div_iff₀ (by positivity)]
  nlinarith [pow_lt_pow_left₀ h Real.pi_pos.le (by norm_num : 4 ≠ 0), Real.pi_pos]

theorem coeff_odd1 : 240 / π ^ 3 ≤ 774040 / 100000 := by
  have h : (3.141592 : ℝ) < π := Real.pi_gt_d6
  rw [div_le_iff₀ (by positivity)]
  nlinarith [pow_lt_pow_left₀ h (by norm_num : (0:ℝ) ≤ 3.141592) (by norm_num : 3 ≠ 0)]

theorem coeff_odd2 : 627410 / 100000 ≤ 1920 / π ^ 5 := by
  have h : π < (3.141593 : ℝ) := Real.pi_lt_d6
  rw [le_div_iff₀ (by positivity)]
  nlinarith [pow_lt_pow_left₀ h Real.pi_pos.le (by norm_num : 5 ≠ 0), Real.pi_pos]

/-- Rational upper bound for `|amp r|`, `r ≥ 1`. -/
def Aupper (r : ℕ) : ℝ :=
  if r % 2 = 0 then 405285 / (100000 * r ^ 2) - 985533 / (100000 * r ^ 4)
  else 774040 / (100000 * r ^ 3) - 627410 / (100000 * r ^ 5)

theorem abs_amp_le_Aupper {r : ℕ} (hr : 1 ≤ r) : |amp r| ≤ Aupper r := by
  rcases Nat.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : 1 ≤ m := by omega
    rw [show m + m = 2 * m from by ring, abs_amp_even hm]
    have hev : (2 * m) % 2 = 0 := by omega
    rw [Aupper]
    split_ifs
    have h1 : 40 / (π ^ 2 * (2 * m : ℕ) ^ 2) ≤ 405285 / (100000 * (2 * m : ℕ) ^ 2) := by
      have e1 : (40:ℝ) / (π ^ 2 * (2 * m : ℕ) ^ 2) = (40 / π ^ 2) / (2 * m : ℕ) ^ 2 := by ring
      have e2 : (405285:ℝ) / (100000 * (2 * m : ℕ) ^ 2)
          = (405285 / 100000) / (2 * m : ℕ) ^ 2 := by ring
      rw [e1, e2, div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < ((2 * m : ℕ) : ℝ) ^ 2)]
      exact coeff_even1
    have h2 : 985533 / (100000 * (2 * m : ℕ) ^ 4) ≤ 960 / (π ^ 4 * (2 * m : ℕ) ^ 4) := by
      have e1 : (960:ℝ) / (π ^ 4 * (2 * m : ℕ) ^ 4) = (960 / π ^ 4) / (2 * m : ℕ) ^ 4 := by ring
      have e2 : (985533:ℝ) / (100000 * (2 * m : ℕ) ^ 4)
          = (985533 / 100000) / (2 * m : ℕ) ^ 4 := by ring
      rw [e1, e2, div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < ((2 * m : ℕ) : ℝ) ^ 4)]
      exact coeff_even2
    push_cast at h1 h2 ⊢
    linarith
  · rw [abs_amp_odd m]
    have hodd : ¬ (2 * m + 1) % 2 = 0 := by omega
    rw [Aupper]
    split_ifs with hcon
    · exact absurd hcon hodd
    have h1 : 240 / (π ^ 3 * (2 * m + 1 : ℕ) ^ 3)
        ≤ 774040 / (100000 * (2 * m + 1 : ℕ) ^ 3) := by
      have e1 : (240:ℝ) / (π ^ 3 * (2 * m + 1 : ℕ) ^ 3)
          = (240 / π ^ 3) / (2 * m + 1 : ℕ) ^ 3 := by ring
      have e2 : (774040:ℝ) / (100000 * (2 * m + 1 : ℕ) ^ 3)
          = (774040 / 100000) / (2 * m + 1 : ℕ) ^ 3 := by ring
      rw [e1, e2, div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < ((2 * m + 1 : ℕ) : ℝ) ^ 3)]
      exact coeff_odd1
    have h2 : 627410 / (100000 * (2 * m + 1 : ℕ) ^ 5)
        ≤ 1920 / (π ^ 5 * (2 * m + 1 : ℕ) ^ 5) := by
      have e1 : (1920:ℝ) / (π ^ 5 * (2 * m + 1 : ℕ) ^ 5)
          = (1920 / π ^ 5) / (2 * m + 1 : ℕ) ^ 5 := by ring
      have e2 : (627410:ℝ) / (100000 * (2 * m + 1 : ℕ) ^ 5)
          = (627410 / 100000) / (2 * m + 1 : ℕ) ^ 5 := by ring
      rw [e1, e2, div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < ((2 * m + 1 : ℕ) : ℝ) ^ 5)]
      exact coeff_odd2
    push_cast at h1 h2 ⊢
    linarith

/-- `a^(4/3) ≤ q` from `a ≤ A`, `A^4 ≤ q^3`, all nonnegative. -/
theorem rpow43_le {a A q : ℝ} (ha : 0 ≤ a) (hA : a ≤ A) (hq : 0 ≤ q)
    (h : A ^ 4 ≤ q ^ 3) : a ^ (4 / 3 : ℝ) ≤ q := by
  have h3 : (a ^ (4 / 3 : ℝ)) ^ 3 ≤ q ^ 3 := by
    have he : (a ^ (4 / 3 : ℝ)) ^ 3 = a ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
      norm_num
    rw [he]
    exact le_trans (pow_le_pow_left₀ ha hA 4) h
  exact le_of_pow_le_pow_left₀ (by norm_num) hq h3

/-- Term of Green's series, indexed from `r = 1`: `T n = |amp (n+1)|^(4/3)`. -/
def T (n : ℕ) : ℝ := |amp (n + 1)| ^ (4 / 3 : ℝ)

theorem T_nonneg (n : ℕ) : 0 ≤ T n := Real.rpow_nonneg (abs_nonneg _) _

/-- Odd/even pair `pair k = T (2k) + T (2k+1)` (i.e. `r = 2k+1, 2k+2`). -/
def pair (k : ℕ) : ℝ := T (2 * k) + T (2 * k + 1)

theorem pair_nonneg (k : ℕ) : 0 ≤ pair k := add_nonneg (T_nonneg _) (T_nonneg _)

/-- Green's series `S = Σ_{r≥1} |p̃(πr)|^(4/3)`, summed in odd/even pairs. -/
def S : ℝ := ∑' k, pair k

/-- `γ(p) = 2 S^{-3}` (Green, Theorem 6). -/
def gamma : ℝ := 2 / S ^ 3

theorem term_bound (r : ℕ) (q : ℝ) (hr : 1 ≤ r) (hq : 0 ≤ q)
    (h : Aupper r ^ 4 ≤ q ^ 3) : |amp r| ^ (4 / 3 : ℝ) ≤ q :=
  rpow43_le (abs_nonneg _) (abs_amp_le_Aupper hr) hq h

theorem finite_sum_le : ∑ k ∈ Finset.range 30, pair k ≤ 2407577 / 1000000 := by
  have ht1 : T 0 ≤ 1665830/1000000 := term_bound 1 (1665830/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht2 : T 1 ≤ 292029/1000000 := term_bound 2 (292029/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht3 : T 2 ≤ 166680/1000000 := term_bound 3 (166680/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht4 : T 3 ≤ 128646/1000000 := term_bound 4 (128646/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht5 : T 4 ≤ 23446/1000000 := term_bound 5 (23446/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht6 : T 5 ≤ 49520/1000000 := term_bound 6 (49520/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht7 : T 6 ≤ 6237/1000000 := term_bound 7 (6237/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht8 : T 7 ≤ 23971/1000000 := term_bound 8 (23971/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht9 : T 8 ≤ 2303/1000000 := term_bound 9 (2303/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht10 : T 9 ≤ 13472/1000000 := term_bound 10 (13472/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht11 : T 10 ≤ 1037/1000000 := term_bound 11 (1037/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht12 : T 11 ≤ 8369/1000000 := term_bound 12 (8369/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht13 : T 12 ≤ 533/1000000 := term_bound 13 (533/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht14 : T 13 ≤ 5582/1000000 := term_bound 14 (5582/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht15 : T 14 ≤ 301/1000000 := term_bound 15 (301/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht16 : T 15 ≤ 3925/1000000 := term_bound 16 (3925/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht17 : T 16 ≤ 183/1000000 := term_bound 17 (183/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht18 : T 17 ≤ 2875/1000000 := term_bound 18 (2875/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht19 : T 18 ≤ 118/1000000 := term_bound 19 (118/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht20 : T 19 ≤ 2175/1000000 := term_bound 20 (2175/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht21 : T 20 ≤ 79/1000000 := term_bound 21 (79/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht22 : T 21 ≤ 1690/1000000 := term_bound 22 (1690/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht23 : T 22 ≤ 55/1000000 := term_bound 23 (55/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht24 : T 23 ≤ 1341/1000000 := term_bound 24 (1341/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht25 : T 24 ≤ 40/1000000 := term_bound 25 (40/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht26 : T 25 ≤ 1084/1000000 := term_bound 26 (1084/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht27 : T 26 ≤ 29/1000000 := term_bound 27 (29/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht28 : T 27 ≤ 891/1000000 := term_bound 28 (891/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht29 : T 28 ≤ 22/1000000 := term_bound 29 (22/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht30 : T 29 ≤ 741/1000000 := term_bound 30 (741/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht31 : T 30 ≤ 17/1000000 := term_bound 31 (17/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht32 : T 31 ≤ 625/1000000 := term_bound 32 (625/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht33 : T 32 ≤ 13/1000000 := term_bound 33 (13/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht34 : T 33 ≤ 532/1000000 := term_bound 34 (532/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht35 : T 34 ≤ 11/1000000 := term_bound 35 (11/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht36 : T 35 ≤ 457/1000000 := term_bound 36 (457/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht37 : T 36 ≤ 9/1000000 := term_bound 37 (9/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht38 : T 37 ≤ 396/1000000 := term_bound 38 (396/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht39 : T 38 ≤ 7/1000000 := term_bound 39 (7/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht40 : T 39 ≤ 345/1000000 := term_bound 40 (345/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht41 : T 40 ≤ 6/1000000 := term_bound 41 (6/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht42 : T 41 ≤ 303/1000000 := term_bound 42 (303/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht43 : T 42 ≤ 5/1000000 := term_bound 43 (5/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht44 : T 43 ≤ 268/1000000 := term_bound 44 (268/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht45 : T 44 ≤ 4/1000000 := term_bound 45 (4/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht46 : T 45 ≤ 238/1000000 := term_bound 46 (238/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht47 : T 46 ≤ 4/1000000 := term_bound 47 (4/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht48 : T 47 ≤ 213/1000000 := term_bound 48 (213/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht49 : T 48 ≤ 3/1000000 := term_bound 49 (3/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht50 : T 49 ≤ 191/1000000 := term_bound 50 (191/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht51 : T 50 ≤ 3/1000000 := term_bound 51 (3/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht52 : T 51 ≤ 172/1000000 := term_bound 52 (172/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht53 : T 52 ≤ 2/1000000 := term_bound 53 (2/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht54 : T 53 ≤ 155/1000000 := term_bound 54 (155/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht55 : T 54 ≤ 2/1000000 := term_bound 55 (2/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht56 : T 55 ≤ 141/1000000 := term_bound 56 (141/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht57 : T 56 ≤ 2/1000000 := term_bound 57 (2/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht58 : T 57 ≤ 129/1000000 := term_bound 58 (129/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht59 : T 58 ≤ 2/1000000 := term_bound 59 (2/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have ht60 : T 59 ≤ 118/1000000 := term_bound 60 (118/1000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  norm_num [Finset.sum_range_succ, pair]
  linarith [ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11, ht12, ht13, ht14, ht15, ht16, ht17, ht18, ht19, ht20, ht21, ht22, ht23, ht24, ht25, ht26, ht27, ht28, ht29, ht30, ht31, ht32, ht33, ht34, ht35, ht36, ht37, ht38, ht39, ht40, ht41, ht42, ht43, ht44, ht45, ht46, ht47, ht48, ht49, ht50, ht51, ht52, ht53, ht54, ht55, ht56, ht57, ht58, ht59, ht60]

/-- Tail pair bound for `k ≥ 30`: `pair k ≤ 1.05 k^(-8/3)`. -/
theorem pair_le {k : ℕ} (hk : 30 ≤ k) :
    pair k ≤ (105 / 100) * (k : ℝ) ^ (-(8 / 3) : ℝ) := by
  have hkR : (30 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  -- odd term r = 2k+1: |amp r| ≤ (7741/1000)/r^3, term ≤ (31/2)/r^4
  have hodd_amp : |amp (2 * k + 1)| ≤ (7741 / 1000) / (2 * k + 1 : ℕ) ^ 3 := by
    rw [abs_amp_odd k]
    have h1 : 240 / (π ^ 3 * (2 * k + 1 : ℕ) ^ 3)
        ≤ (7741 / 1000) / (2 * k + 1 : ℕ) ^ 3 := by
      have e1 : (240:ℝ) / (π ^ 3 * (2 * k + 1 : ℕ) ^ 3)
          = (240 / π ^ 3) / (2 * k + 1 : ℕ) ^ 3 := by ring
      rw [e1, div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < ((2 * k + 1 : ℕ) : ℝ) ^ 3)]
      linarith [coeff_odd1]
    have h2 : (0:ℝ) ≤ 1920 / (π ^ 5 * (2 * k + 1 : ℕ) ^ 5) := by positivity
    push_cast at h1 h2 ⊢
    linarith
  have hodd : T (2 * k) ≤ (31 / 2) / (2 * k + 1 : ℕ) ^ 4 := by
    have hT : T (2 * k) = |amp (2 * k + 1)| ^ (4 / 3 : ℝ) := rfl
    rw [hT]
    apply rpow43_le (abs_nonneg _) hodd_amp (by positivity)
    have e1 : ((7741 / 1000) / ((2 * k + 1 : ℕ) : ℝ) ^ 3) ^ 4
        = (7741 / 1000) ^ 4 / ((2 * k + 1 : ℕ) : ℝ) ^ 12 := by ring
    have e2 : ((31 / 2) / ((2 * k + 1 : ℕ) : ℝ) ^ 4) ^ 3
        = (31 / 2) ^ 3 / ((2 * k + 1 : ℕ) : ℝ) ^ 12 := by ring
    rw [e1, e2, div_le_div_iff_of_pos_right (by positivity)]
    norm_num
  -- even term r = 2k+2: |amp r| ≤ (4053/1000)/r^2, term ≤ (13/2) r^(-8/3)
  have heven_amp : |amp (2 * k + 2)| ≤ (4053 / 1000) / (2 * k + 2 : ℕ) ^ 2 := by
    have h2k : 2 * k + 2 = 2 * (k + 1) := by ring
    rw [h2k, abs_amp_even (by omega : 1 ≤ k + 1)]
    have h1 : 40 / (π ^ 2 * (2 * (k + 1) : ℕ) ^ 2)
        ≤ (4053 / 1000) / (2 * (k + 1) : ℕ) ^ 2 := by
      have e1 : (40:ℝ) / (π ^ 2 * (2 * (k + 1) : ℕ) ^ 2)
          = (40 / π ^ 2) / (2 * (k + 1) : ℕ) ^ 2 := by ring
      rw [e1, div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < ((2 * (k + 1) : ℕ) : ℝ) ^ 2)]
      linarith [coeff_even1]
    have h2 : (0:ℝ) ≤ 960 / (π ^ 4 * (2 * (k + 1) : ℕ) ^ 4) := by positivity
    have hcast : ((2 * (k + 1) : ℕ) : ℝ) = ((2 * k + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast] at h1
    push_cast at h1 h2 ⊢
    have hkk : (2 : ℝ) * ((k : ℝ) + 1) = 2 * k + 2 := by ring
    rw [hkk] at h2 ⊢
    linarith
  have heven : T (2 * k + 1) ≤ (13 / 2) * ((2 * k + 2 : ℕ) : ℝ) ^ (-(8 / 3) : ℝ) := by
    have hT : T (2 * k + 1) = |amp (2 * k + 2)| ^ (4 / 3 : ℝ) := by
      rfl
    rw [hT]
    apply rpow43_le (abs_nonneg _) heven_amp (by positivity)
    have hrpos : (0:ℝ) < ((2 * k + 2 : ℕ) : ℝ) := by positivity
    have hcube : ((13 / 2) * ((2 * k + 2 : ℕ) : ℝ) ^ (-(8 / 3) : ℝ)) ^ 3
        = (13 / 2) ^ 3 / ((2 * k + 2 : ℕ) : ℝ) ^ 8 := by
      rw [mul_pow]
      have hc : (((2 * k + 2 : ℕ) : ℝ) ^ (-(8 / 3) : ℝ)) ^ 3
          = (((2 * k + 2 : ℕ) : ℝ) ^ 8)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hrpos.le]
        norm_num [Real.rpow_neg hrpos.le, Real.rpow_natCast]
      rw [hc]
      ring
    rw [hcube]
    have e1 : ((4053 / 1000) / ((2 * k + 2 : ℕ) : ℝ) ^ 2) ^ 4
        = (4053 / 1000) ^ 4 / ((2 * k + 2 : ℕ) : ℝ) ^ 8 := by ring
    rw [e1, div_le_div_iff_of_pos_right (by positivity)]
    norm_num
  -- combine: even ≤ (65/63) k^(-8/3), odd ≤ (31/2976) k^(-8/3)
  have h2pow : (63 / 10 : ℝ) ≤ (2 : ℝ) ^ (8 / 3 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0)
      (Real.rpow_nonneg (by norm_num) _)
    have hc : ((2 : ℝ) ^ (8 / 3 : ℝ)) ^ 3 = 256 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      norm_num [Real.rpow_natCast]
    rw [hc]; norm_num
  have hk43 : (93 : ℝ) ≤ (k : ℝ) ^ (4 / 3 : ℝ) := by
    have h30 : (30 : ℝ) ^ (4 / 3 : ℝ) ≤ (k : ℝ) ^ (4 / 3 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hkR (by norm_num)
    have h93 : (93 : ℝ) ≤ (30 : ℝ) ^ (4 / 3 : ℝ) := by
      apply le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0)
        (Real.rpow_nonneg (by norm_num) _)
      have hc : ((30 : ℝ) ^ (4 / 3 : ℝ)) ^ 3 = 810000 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 30)]
        norm_num [Real.rpow_natCast]
      rw [hc]; norm_num
    linarith
  have heven' : (13 / 2) * ((2 * k + 2 : ℕ) : ℝ) ^ (-(8 / 3) : ℝ)
      ≤ (65 / 63) * (k : ℝ) ^ (-(8 / 3) : ℝ) := by
    have hcast : ((2 * k + 2 : ℕ) : ℝ) = 2 * (k + 1) := by push_cast; ring
    have hle : (2 * ((k : ℝ) + 1)) ^ (-(8 / 3) : ℝ) ≤ (2 * k) ^ (-(8 / 3) : ℝ) := by
      apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by norm_num)
      linarith
    have hmul : (2 * (k : ℝ)) ^ (-(8 / 3) : ℝ)
        = (2 : ℝ) ^ (-(8 / 3) : ℝ) * (k : ℝ) ^ (-(8 / 3) : ℝ) :=
      Real.mul_rpow (by norm_num) hkpos.le
    have hinv : (2 : ℝ) ^ (-(8 / 3) : ℝ) ≤ 10 / 63 := by
      rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
      have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 63 / 10) h2pow
      norm_num at h
      linarith [h]
    have hk83 : (0:ℝ) ≤ (k : ℝ) ^ (-(8 / 3) : ℝ) := Real.rpow_nonneg hkpos.le _
    rw [hcast]
    calc (13 / 2) * (2 * ((k : ℝ) + 1)) ^ (-(8 / 3) : ℝ)
        ≤ (13 / 2) * (2 * k) ^ (-(8 / 3) : ℝ) := by
          apply mul_le_mul_of_nonneg_left hle (by norm_num)
      _ = (13 / 2) * ((2 : ℝ) ^ (-(8 / 3) : ℝ) * (k : ℝ) ^ (-(8 / 3) : ℝ)) := by rw [hmul]
      _ ≤ (65 / 63) * (k : ℝ) ^ (-(8 / 3) : ℝ) := by
          have := mul_le_mul_of_nonneg_right hinv hk83
          nlinarith [this, hk83]
  have hodd' : (31 / 2) / (2 * k + 1 : ℕ) ^ 4
      ≤ (31 / 2976) * (k : ℝ) ^ (-(8 / 3) : ℝ) := by
    have hcast : ((2 * k + 1 : ℕ) : ℝ) ≥ 2 * k := by push_cast; linarith
    have hpow : (16 : ℝ) * (k : ℝ) ^ 4 ≤ ((2 * k + 1 : ℕ) : ℝ) ^ 4 := by
      have := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 2 * k) hcast 4
      nlinarith [this]
    have hk4 : (93 : ℝ) * (k : ℝ) ^ (8 / 3 : ℝ) ≤ (k : ℝ) ^ 4 := by
      have he : (k : ℝ) ^ 4 = (k : ℝ) ^ (8 / 3 : ℝ) * (k : ℝ) ^ (4 / 3 : ℝ) := by
        rw [← Real.rpow_add hkpos]
        norm_num [Real.rpow_natCast]
      rw [he]
      calc (93 : ℝ) * (k : ℝ) ^ (8 / 3 : ℝ)
          ≤ (k : ℝ) ^ (4 / 3 : ℝ) * (k : ℝ) ^ (8 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right hk43 (Real.rpow_nonneg hkpos.le _)
        _ = (k : ℝ) ^ (8 / 3 : ℝ) * (k : ℝ) ^ (4 / 3 : ℝ) := mul_comm _ _
    rw [div_le_iff₀ (by positivity : (0:ℝ) < ((2 * k + 1 : ℕ) : ℝ) ^ 4)]
    have hk83 : (0:ℝ) < (k : ℝ) ^ (8 / 3 : ℝ) := Real.rpow_pos_of_pos hkpos _
    have hneg : (k : ℝ) ^ (-(8 / 3) : ℝ) = ((k : ℝ) ^ (8 / 3 : ℝ))⁻¹ := by
      rw [Real.rpow_neg hkpos.le]
    rw [hneg]
    have he : (31 / 2976) * ((k : ℝ) ^ (8 / 3 : ℝ))⁻¹ * ((2 * k + 1 : ℕ) : ℝ) ^ 4
        = ((31 / 2976) * ((2 * k + 1 : ℕ) : ℝ) ^ 4) / (k : ℝ) ^ (8 / 3 : ℝ) := by ring
    rw [he, le_div_iff₀ hk83]
    nlinarith [hpow, hk4, hk83,
      mul_le_mul_of_nonneg_left hk4 (by norm_num : (0:ℝ) ≤ 16)]
  have hk83nn : (0:ℝ) ≤ (k : ℝ) ^ (-(8 / 3) : ℝ) := Real.rpow_nonneg hkpos.le _
  unfold pair
  calc T (2 * k) + T (2 * k + 1)
      ≤ (31 / 2976) * (k : ℝ) ^ (-(8 / 3) : ℝ)
        + (65 / 63) * (k : ℝ) ^ (-(8 / 3) : ℝ) :=
        add_le_add (le_trans hodd hodd') (le_trans heven heven')
    _ ≤ (105 / 100) * (k : ℝ) ^ (-(8 / 3) : ℝ) := by
        have : (31 / 2976 : ℝ) + 65 / 63 ≤ 105 / 100 := by norm_num
        nlinarith [mul_le_mul_of_nonneg_right this hk83nn]

theorem summable_pair : Summable pair := by
  apply Summable.of_norm_bounded_eventually_nat
    (g := fun k : ℕ => (105 / 100) * (k : ℝ) ^ (-(8 / 3) : ℝ))
  · exact (summable_nat_rpow.mpr (by norm_num)).mul_left _
  · filter_upwards [eventually_ge_atTop 30] with k hk
    rw [Real.norm_of_nonneg (pair_nonneg k)]
    exact pair_le hk

theorem tail_le : ∑' k, pair (k + 30) ≤ (105 / 100) * (3 / 5) / 273 := by
  have h1 : ∑' k, pair (k + 30)
      ≤ ∑' k, (105 / 100) * ((k + 30 : ℕ) : ℝ) ^ (-(8 / 3) : ℝ) := by
    apply Summable.tsum_le_tsum
    · intro k
      have := pair_le (k := k + 30) (by omega)
      convert this using 2
    · exact summable_pair.comp_injective (add_left_injective 30)
    · exact ((summable_nat_rpow.mpr (by norm_num : (-(8/3) : ℝ) < -1)).mul_left _).comp_injective
        (add_left_injective 30)
  have h2 : ∑' k, ((k + 30 : ℕ) : ℝ) ^ (-(8 / 3) : ℝ) ≤ (3 / 5) / 273 := by
    have hanti : AntitoneOn (fun x : ℝ => x ^ (-(8 / 3) : ℝ)) (Ici (29 : ℝ)) := by
      intro x hx y hy hxy
      simp only [Set.mem_Ici] at hx hy
      exact Real.rpow_le_rpow_of_nonpos (by linarith) hxy (by norm_num)
    have hint := hanti.tsum_comp_add_le_integral 29
      (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num : (0:ℝ) < 29))
      (fun t ht => Real.rpow_nonneg (by simp only [Set.mem_Ioi] at ht; linarith) _)
    have hinteq : ∫ x in Ioi (29 : ℝ), x ^ (-(8 / 3) : ℝ)
        = (3 / 5) * (29 : ℝ) ^ (-(5 / 3) : ℝ) := by
      rw [integral_Ioi_rpow_of_lt (by norm_num) (by norm_num : (0:ℝ) < 29)]
      norm_num
      ring
    have h29 : (29 : ℝ) ^ (-(5 / 3) : ℝ) ≤ 1 / 273 := by
      rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 29)]
      have h273 : (273 : ℝ) ≤ (29 : ℝ) ^ (5 / 3 : ℝ) := by
        apply le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0)
          (Real.rpow_nonneg (by norm_num) _)
        have hc : ((29 : ℝ) ^ (5 / 3 : ℝ)) ^ 3 = 20511149 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 29)]
          norm_num [Real.rpow_natCast]
        rw [hc]; norm_num
      have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 273) h273
      simpa [one_div] using h
    calc ∑' k, ((k + 30 : ℕ) : ℝ) ^ (-(8 / 3) : ℝ)
        = ∑' k, (fun x : ℝ => x ^ (-(8 / 3) : ℝ)) ((k + 29 + 1 : ℕ) : ℝ) := by
          congr 1
      _ ≤ ∫ x in Ioi (29 : ℝ), x ^ (-(8 / 3) : ℝ) := hint
      _ = (3 / 5) * (29 : ℝ) ^ (-(5 / 3) : ℝ) := hinteq
      _ ≤ (3 / 5) / 273 := by
          have := mul_le_mul_of_nonneg_left h29 (by norm_num : (0:ℝ) ≤ 3 / 5)
          linarith [this]
  calc ∑' k, pair (k + 30)
      ≤ ∑' k, (105 / 100) * ((k + 30 : ℕ) : ℝ) ^ (-(8 / 3) : ℝ) := h1
    _ = (105 / 100) * ∑' k, ((k + 30 : ℕ) : ℝ) ^ (-(8 / 3) : ℝ) := tsum_mul_left
    _ ≤ (105 / 100) * (3 / 5) / 273 := by
        have := mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 105 / 100)
        linarith [this]

theorem S_le : S ≤ 2407577 / 1000000 + (105 / 100) * (3 / 5) / 273 := by
  have h := summable_pair.sum_add_tsum_nat_add 30
  rw [S, ← h]
  exact add_le_add finite_sum_le tail_le

theorem S_nonneg : 0 ≤ S := tsum_nonneg pair_nonneg

theorem S_pos : 0 < S := by
  have h := summable_pair.sum_add_tsum_nat_add 1
  rw [S, ← h]
  have hpair0 : 0 < pair 0 := by
    unfold pair T
    simp only [Nat.mul_zero, Nat.zero_add]
    have : |amp 1| = 240 / π ^ 3 - 1920 / π ^ 5 := by
      have := abs_amp_odd 0
      norm_num at this ⊢
      linarith [this]
    have hpos : (0:ℝ) < 240 / π ^ 3 - 1920 / π ^ 5 := by
      rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]
      have key : (8 : ℝ) < π ^ 2 := by nlinarith [Real.pi_gt_d6, Real.pi_pos]
      have hmul := mul_lt_mul_of_pos_right key
        (show (0:ℝ) < 240 * π ^ 3 by positivity)
      nlinarith [hmul]
    have hT0 : (0:ℝ) < |amp 1| ^ (4 / 3 : ℝ) :=
      Real.rpow_pos_of_pos (by rw [this]; exact hpos) _
    have hT1 : (0:ℝ) ≤ |amp (1 + 1)| ^ (4 / 3 : ℝ) := T_nonneg 1
    linarith
  have htail : 0 ≤ ∑' k, pair (k + 1) := tsum_nonneg (fun k => pair_nonneg _)
  simp only [Finset.sum_range_one] 
  linarith

/-- **Main certified result: `γ(p) > 1/7`** for Green's test function
    `p(x) = 5/2 - 40(x-1/2)^4` (Green eq. (27) computation, independently
    certified; numerically `γ(p) ≈ 0.1429630`, `1/γ(p) ≈ 6.99482`). -/
theorem gamma_gt : 1 / 7 < gamma := by
  have hS3 : S ^ 3 < 14 := by
    have hbound : S ≤ 2407577 / 1000000 + (105 / 100) * (3 / 5) / 273 := S_le
    have hnum : (2407577 / 1000000 + (105 / 100) * (3 / 5) / 273 : ℝ) ^ 3 < 14 := by
      norm_num
    exact lt_of_le_of_lt (pow_le_pow_left₀ S_nonneg hbound 3) hnum
  rw [gamma, lt_div_iff₀ (pow_pos S_pos 3)]
  nlinarith [hS3]

/- Constant map: `γ > 1/7` ⟹ M(f) constant `(1+γ)/2 > 4/7` (Thm 11/13),
   B3 constant `4/(1+γ) < 7/2` (Thm 17), B4 constant `8/(1+γ) < 7` (Thm 15). -/
theorem const_M : 4 / 7 < (1 + gamma) / 2 := by linarith [gamma_gt]

theorem const_B3 : 4 / (1 + gamma) < 7 / 2 := by
  rw [div_lt_iff₀ (by linarith [gamma_gt] : (0:ℝ) < 1 + gamma)]
  linarith [gamma_gt]

theorem const_B4 : 8 / (1 + gamma) < 7 := by
  rw [div_lt_iff₀ (by linarith [gamma_gt] : (0:ℝ) < 1 + gamma)]
  linarith [gamma_gt]

/-! ## Conditional interface: Green Theorems 6/12/11/13/17 (statement pinned,
    NOT proved). The `Z_{2N+v}` Fourier analysis is the residual wall. -/

/-- Hypothesis ledger for Theorem 6/12, abstracted over the low-frequency
    energy `E : ℕ → ℕ → ℕ → ℝ` (`E N v X = Σ_{0<|r|≤X} |f̂(r)|⁴` on `Z_{2N+v}`,
    for `f : {1..N} → ℝ` with `Σ f = N`; `f` itself is part of the ledger
    data, suppressed here). This is a *statement*, not a proved theorem. -/
def Thm6_statement (E : ℕ → ℕ → ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ N v X : ℕ, 0 < N → 0 < v → 0 < X →
    gamma * N ^ 4 * (1 - C * (v / N + N ^ 2 / (v ^ 2 * X) + X ^ 2 / N)) ≤ E N v X

/-- Theorem 12 is Theorem 6 with `γ(p) > 1/7` substituted (proved above):
    the interface implication is pure algebra once `Thm6_statement` is supplied. -/
theorem thm12_of_thm6 {E : ℕ → ℕ → ℕ → ℝ} {C : ℝ}
    (h6 : Thm6_statement E C) (N v X : ℕ) (hN : 0 < N) (hv : 0 < v) (hX : 0 < X)
    (hδ : (0:ℝ) ≤ 1 - C * (v / N + N ^ 2 / (v ^ 2 * X) + X ^ 2 / N)) :
    (1 / 7) * N ^ 4 * (1 - C * (v / N + N ^ 2 / (v ^ 2 * X) + X ^ 2 / N)) ≤ E N v X := by
  have h := h6 N v X hN hv hX
  have hN4 : (0:ℝ) ≤ N ^ 4 := by positivity
  have hle : (1 / 7) * N ^ 4 * (1 - C * (v / N + N ^ 2 / (v ^ 2 * X) + X ^ 2 / N))
      ≤ gamma * N ^ 4 * (1 - C * (v / N + N ^ 2 / (v ^ 2 * X) + X ^ 2 / N)) := by
    apply mul_le_mul_of_nonneg_right _ hδ
    exact mul_le_mul_of_nonneg_right gamma_gt.le hN4
  linarith

/-- Hypothesis ledger for the `M(f)` bound (Theorem 11): abstracted over
    `M : ℕ → ℝ`. Statement only. -/
def Thm11_statement (M : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ N : ℕ, 0 < N → ((1 + gamma) / 2) * N ^ 3 * (1 - C * N ^ (-(1/7) : ℝ)) ≤ M N

/-- Theorem 13 interface: `(4/7) N³` lower bound from Theorem 11 + `γ > 1/7`,
    for `N` large enough that the error factor is nonnegative. Algebra only. -/
theorem thm13_of_thm11 {M : ℕ → ℝ} {C : ℝ} (h11 : Thm11_statement M C)
    (N : ℕ) (hN : 0 < N) (hδ : (0:ℝ) ≤ 1 - C * N ^ (-(1/7) : ℝ)) :
    (4 / 7) * N ^ 3 * (1 - C * N ^ (-(1/7) : ℝ)) ≤ M N := by
  have h := h11 N hN
  have hN3 : (0:ℝ) ≤ N ^ 3 := by positivity
  have hle : (4 / 7) * N ^ 3 * (1 - C * N ^ (-(1/7) : ℝ))
      ≤ ((1 + gamma) / 2) * N ^ 3 * (1 - C * N ^ (-(1/7) : ℝ)) := by
    apply mul_le_mul_of_nonneg_right _ hδ
    exact mul_le_mul_of_nonneg_right const_M.le hN3
  linarith

/-- B3 interface (Theorem 17 shape): if the counting/Fourier argument supplies
    `m^3 ≤ (4/(1+γ)) * N * (1+δ)` then `m^3 < (7/2) * N * (1+δ)` for `δ ≥ 0`.
    The supplied inequality is the unproved ledger item. -/
theorem thm17_of_ledger {m N δ : ℝ} (hN : 0 ≤ N) (hδ : 0 ≤ δ)
    (h : m ^ 3 ≤ (4 / (1 + gamma)) * N * (1 + δ)) :
    m ^ 3 ≤ (7 / 2) * N * (1 + δ) := by
  have hle : (4 / (1 + gamma)) * N * (1 + δ) ≤ (7 / 2) * N * (1 + δ) := by
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    exact mul_le_mul_of_nonneg_right const_B3.le hN
  linarith

end

end Green241

#print axioms Green241.gamma_gt
#print axioms Green241.norm_ptilde_even
#print axioms Green241.norm_ptilde_odd
#print axioms Green241.integral_p
#print axioms Green241.const_B3
#print axioms Green241.thm12_of_thm6
#print axioms Green241.thm17_of_ledger
