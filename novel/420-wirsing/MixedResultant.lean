module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.GRewrite
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.GCongr
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

namespace WirsingCubic

def mixedSylvester (a b c d e f g : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![a,b,c,0,0; 0,a,b,c,0; 0,0,a,b,c; d,e,f,g,0; 0,d,e,f,g]

set_option maxHeartbeats 1200000 in
theorem mixed_expansion (a b c d e f g : ℝ) :
    (mixedSylvester a b c d e f g).det =
    a^3*g^2 - a^2*b*f*g - 2*a^2*c*e*g + a^2*c*f^2 + a*b^2*e*g +
    3*a*b*c*d*g - a*b*c*e*f - 2*a*c^2*d*f + a*c^2*e^2 - b^3*d*g +
    b^2*c*d*f - b*c^2*d*e + c^3*d^2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [Fin.sum_univ_four, Matrix.det_succ_row_zero (n := 3), Matrix.det_fin_three,
    Matrix.submatrix_apply]
  norm_num [mixedSylvester, Fin.succAbove, Fin.lt_def]
  ring

set_option maxHeartbeats 800000 in
theorem mixedSylvester_det_abs_le {a b c d e f g E D K : ℝ}
    (ha : |a| ≤ E) (hd : |d| ≤ E) (hb : |b| ≤ D) (he : |e| ≤ D)
    (hc : |c| ≤ K) (hf : |f| ≤ K) (hg : |g| ≤ K) (hE : E ≤ K) (hD : D ≤ K) :
    |(mixedSylvester a b c d e f g).det| ≤ 6*E*D^2*K^2 + 11*E^2*K^3 := by
  have en := (abs_nonneg _).trans ha
  have dn := (abs_nonneg _).trans hb
  have kn := (abs_nonneg _).trans hc
  rw [mixed_expansion]
  grw [abs_add_le, abs_sub, abs_add_le, abs_sub, abs_add_le, abs_sub,
       abs_sub, abs_add_le, abs_add_le, abs_add_le, abs_sub, abs_sub]
  simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  calc
    _ ≤ E^3*K^2 + E^2*D*K*K + 2*E^2*K*D*K + E^2*K*K^2 + E*D^2*D*K +
      3*E*D*K*E*K + E*D*K*D*K + 2*E*K^2*E*K + E*K^2*D^2 + D^3*E*K +
      D^2*K*E*K + D*K^2*E*D + K^3*E^2 := by gcongr
    _ ≤ _ := by
      have h1 := mul_nonneg (sub_nonneg.mpr hE) (show 0 ≤ E^2*K^2 by positivity)
      have h2 := mul_nonneg (sub_nonneg.mpr hD) (show 0 ≤ E^2*K^2 by positivity)
      have h3 := mul_nonneg (sub_nonneg.mpr hD) (show 0 ≤ E*D^2*K by positivity)
      linarith

theorem mixed_vanish {r : ℤ} {a b c d e f g E D K : ℝ}
    (hr : (r : ℝ) = (mixedSylvester a b c d e f g).det)
    (ha : |a| ≤ E) (hd : |d| ≤ E) (hb : |b| ≤ D) (he : |e| ≤ D)
    (hc : |c| ≤ K) (hf : |f| ≤ K) (hg : |g| ≤ K) (hE : E ≤ K) (hD : D ≤ K)
    (hs : 6*E*D^2*K^2 + 11*E^2*K^3 < 1) : r = 0 := by
  by_contra hn
  have hl : (1 : ℝ) ≤ |(r : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  rw [hr] at hl
  exact (not_lt_of_ge (hl.trans (mixedSylvester_det_abs_le ha hd hb he hc hf hg hE hD))) hs

/- Translation preserves the determinant, giving its integral witness directly. -/
set_option maxHeartbeats 1000000 in
theorem mixed_integral (a b c d e f g : ℤ) (x : ℝ) :
    ∃ r : ℤ, (r : ℝ) = (mixedSylvester (a+b*x+c*x^2) (b+2*c*x) c
      (d+e*x+f*x^2+g*x^3) (e+2*f*x+3*g*x^2) (f+3*g*x) g).det := by
  refine ⟨a^3*g^2 - a^2*b*f*g - 2*a^2*c*e*g + a^2*c*f^2 + a*b^2*e*g +
    3*a*b*c*d*g - a*b*c*e*f - 2*a*c^2*d*f + a*c^2*e^2 - b^3*d*g +
    b^2*c*d*f - b*c^2*d*e + c^3*d^2, ?_⟩
  rw [mixed_expansion]
  push_cast
  ring

end WirsingCubic
