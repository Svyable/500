module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.GRewrite
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.GCongr

@[expose] public section

namespace WirsingCubic

theorem linear_witness_error_bound {x p q C η H : ℝ}
    (hq : 0 < q) (hC : 0 < C) (hH : 0 < H) (hη : η < 1)
    (hv : |q*x-p| ≤ C*H^(-3 : ℝ)) (hs : q ≤ H^(1-η)) :
    |x-p/q| ≤ C*q^(-1-3/(1-η)) := by
  have hp : 0 < 1-η := by linarith
  have h := Real.rpow_le_rpow_of_nonpos hq hs
    (show -3/(1-η) ≤ 0 by exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hp.le)
  rw [← Real.rpow_mul hH.le, mul_div_cancel₀ _ hp.ne'] at h
  rw [show x-p/q = (q*x-p)/q by field_simp, abs_div, abs_of_pos hq,
      show (-1-3/(1-η)) = -3/(1-η) + (-1) by ring, Real.rpow_add hq, Real.rpow_neg_one,
      ← mul_assoc, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (hv.trans (mul_le_mul_of_nonneg_left h hC.le)) hq.le

def quadTaylorResultant (a b c d e f : ℝ) :=
  (a*f-c*d)^2 - (b*f-c*e)*(a*e-b*d)

theorem quadTaylorResultant_abs_le {a b c d e f E D H : ℝ}
    (ha : |a| ≤ E) (hd : |d| ≤ E) (hb : |b| ≤ D) (he : |e| ≤ D)
    (hc : |c| ≤ H) (hf : |f| ≤ H) :
    |quadTaylorResultant a b c d e f| ≤ 4*E^2*H^2 + 4*E*D^2*H := by
  have hE := (abs_nonneg _).trans ha
  have hD := (abs_nonneg _).trans hb
  have hH := (abs_nonneg _).trans hc
  unfold quadTaylorResultant
  grw [abs_sub, abs_pow, abs_mul, abs_sub, abs_sub, abs_sub]
  simp only [abs_mul]
  calc
    _ ≤ (E*H+H*E)^2 + (D*H+H*D)*(E*D+D*E) := by gcongr
    _ = _ := by ring

theorem quadTaylorResultant_eq_zero_of_int {r : ℤ} {a b c d e f C η H : ℝ}
    (hr : (r : ℝ) = quadTaylorResultant a b c d e f)
    (hH : 0 < H)
    (ha : |a| ≤ C*H^(-3 : ℝ)) (hd : |d| ≤ C*H^(-3 : ℝ))
    (hb : |b| ≤ H^(1-η)) (he : |e| ≤ H^(1-η)) (hc : |c| ≤ H) (hf : |f| ≤ H)
    (hs : 4*C^2*H^(-4 : ℝ) + 4*C*H^(-2*η) < 1) : r = 0 := by
  have h := quadTaylorResultant_abs_le ha hd hb he hc hf
  rw [← hr, Real.rpow_sub hH, Real.rpow_one, Real.rpow_neg hH.le,
    show (3 : ℝ) = ↑(3 : ℕ) by norm_num, Real.rpow_natCast] at h
  rw [Real.rpow_neg hH.le, show (4 : ℝ) = ↑(4 : ℕ) by norm_num, Real.rpow_natCast,
    show -2*η = -(η*↑(2 : ℕ)) by ring, Real.rpow_neg hH.le,
    Real.rpow_mul hH.le, Real.rpow_natCast] at hs
  by_contra hn
  have hl : (1 : ℝ) ≤ |(r : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  apply (not_lt_of_ge (hl.trans h))
  convert hs using 1
  field_simp
  ring

/-- Transfer through a shared linear factor by the determinant of its cofactors. -/
theorem shared_linear_transfer {r s t u L x E : ℝ} (h : 1 ≤ |r*u-t*s|)
    (hp : |L*(r*x+s)| ≤ E) (hq : |L*(t*x+u)| ≤ E) :
    |L| ≤ (|r|+|t|)*E := by
  calc
    _ ≤ |L| * |r*u-t*s| := le_mul_of_one_le_right (abs_nonneg _) h
    _ = |r*(L*(t*x+u))-t*(L*(r*x+s))| := by rw [← abs_mul]; congr 1; ring
    _ ≤ _ := by grw [abs_sub]; rw [abs_mul r, abs_mul t, add_mul]; gcongr

theorem quad_integral (a b c d e f : ℤ) (x : ℝ) :
    ∃ r : ℤ, (r : ℝ) = quadTaylorResultant (a+b*x+c*x^2) (b+2*c*x) c
      (d+e*x+f*x^2) (e+2*f*x) f := by
  refine ⟨(a*f-c*d)^2 - (b*f-c*e)*(a*e-b*d), ?_⟩
  unfold quadTaylorResultant
  push_cast
  ring

end WirsingCubic
