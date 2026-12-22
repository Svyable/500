module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.GRewrite
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.GCongr

@[expose] public section

namespace WirsingCubic

def cubicDisc (a b c g : ℝ) := b^2*c^2 - 4*a*c^3 - 4*b^3*g - 27*a^2*g^2 + 18*a*b*c*g
def taylorShift0 (u v w g x : ℝ) := u + v*x + w*x^2 + g*x^3
def taylorShift1 (v w g x : ℝ) := v + 2*w*x + 3*g*x^2
def taylorShift2 (w g x : ℝ) := w + 3*g*x

theorem cubicDisc_shift_invariant (u v w g x : ℝ) :
    cubicDisc (taylorShift0 u v w g x) (taylorShift1 v w g x) (taylorShift2 w g x) g =
      cubicDisc u v w g := by
  unfold cubicDisc taylorShift0 taylorShift1 taylorShift2
  ring

theorem cubicDisc_abs_le (a b c g : ℝ) :
    |cubicDisc a b c g| ≤ |b|^2* |c|^2 + 4* |a| * |c|^3 + 4* |b|^3* |g| +
      27* |a|^2* |g|^2 + 18* |a| * |b| * |c| * |g| := by
  unfold cubicDisc
  grw [abs_add_le, abs_sub, abs_sub, abs_sub]
  norm_num [abs_mul, abs_pow]

theorem small_inflection_slope_cube_floor {a b c g H : ℝ}
    (hd : 1 ≤ |cubicDisc a b c g|) (hg : |g| ≤ H)
    (ho : |b|^2* |c|^2 + 4* |a| * |c|^3 + 27* |a|^2* |g|^2 + 18* |a| * |b| * |c| * |g| ≤ 1/2) :
    1/8 ≤ |b|^3*H := by
  linarith [cubicDisc_abs_le a b c g, mul_le_mul_of_nonneg_left hg (show 0 ≤ |b|^3 by positivity)]

theorem small_inflection_slope_floor {b H : ℝ} (hH : 0 < H) (h : 1/8 ≤ |b|^3*H) :
    1/2 * H^(-(1/3 : ℝ)) ≤ |b| := by
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (abs_nonneg b)
  rw [mul_pow, ← Real.rpow_natCast (H^(-(1/3 : ℝ))), ← Real.rpow_mul hH.le]
  norm_num [Real.rpow_neg_one]
  rw [← div_eq_mul_inv, div_le_iff₀ hH]
  linarith

theorem mirror_slope_lower_bound_of_tight_value {a b c g H : ℝ}
    (hH : 1 ≤ H) (hd : 1 ≤ |cubicDisc a b c g|) (hg : |g| ≤ H) (hc : |c| ≤ H)
    (ho : 4* |a| * |c|^3 + 27* |a|^2* |g|^2 + 18* |a| * |b| * |c| * |g| ≤ 1/2) :
    1/4 ≤ |b| *H := by
  by_contra! h
  have h0 : 0 ≤ H := by linarith
  have hb : |b| ≤ 1/4 := by nlinarith [abs_nonneg b]
  have h1 : |b|^2* |c|^2 ≤ (1/4 : ℝ)^2 := by
    rw [← mul_pow]
    gcongr
    exact le_trans (mul_le_mul_of_nonneg_left hc (abs_nonneg b)) h.le
  have h2 : |b|^3* |g| ≤ (1/4 : ℝ)^2*(1/4) := by
    rw [show |b|^3* |g| = |b|^2*(|b| * |g|) by ring]
    exact mul_le_mul (by gcongr) ((mul_le_mul_of_nonneg_left hg (abs_nonneg b)).trans h.le)
      (by positivity) (by norm_num)
  linarith [cubicDisc_abs_le a b c g]

theorem rational_inflection_approx {w g x : ℝ} (hg : g ≠ 0) :
    |x - -w/(3*g)| = |taylorShift2 w g x|/(3* |g|) := by
  rw [show x - -w/(3*g) = taylorShift2 w g x/(3*g) by
    unfold taylorShift2; field_simp; ring, abs_div, abs_mul]
  norm_num

/-- A rational root at the inflection point is the only excluded case. -/
theorem inflection_product_floor (u v w g : ℤ) (x : ℝ) (hg : (g : ℝ) ≠ 0)
    (hr : taylorShift0 u v w g (-(w : ℝ)/(3*g)) ≠ 0)
    (ha : 27* |(g : ℝ)|^2* |taylorShift0 u v w g x| ≤ 1/4)
    (hc : |taylorShift2 w g x| ≤ 1/2) :
    1/18 ≤ |(g : ℝ)| * |taylorShift1 v w g x| * |taylorShift2 w g x| := by
  let j : ℤ := 27*g^2*u - 9*g*v*w + 2*w^3
  have hj : (j : ℝ) = 27*(g : ℝ)^2*taylorShift0 u v w g (-(w : ℝ)/(3*g)) := by
    unfold j taylorShift0
    push_cast
    field_simp
    ring
  have hn : j ≠ 0 := by
    intro he
    rw [he, Int.cast_zero] at hj
    exact (mul_ne_zero (by positivity) hr) hj.symm
  have h : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have he : (j : ℝ) = 27*(g : ℝ)^2*taylorShift0 u v w g x -
      9*g*taylorShift1 v w g x*taylorShift2 w g x + 2*taylorShift2 w g x^3 := by
    unfold j taylorShift0 taylorShift1 taylorShift2
    push_cast
    ring
  rw [he] at h
  grw [abs_add_le, abs_sub] at h
  norm_num [abs_mul, abs_pow] at h
  rw [sq_abs] at ha
  linarith [pow_le_pow_left₀ (abs_nonneg _) hc 3]

theorem rational_inflection_bound {w g x m δ H : ℝ}
    (hm : 0 < m) (hh : 0 < H) (hg : m*H ≤ |g|)
    (hc : |taylorShift2 w g x| ≤ H^(-3+δ)) :
    |x - -w/(3*g)| ≤ 1/(3*m)*H^(-4+δ) := by
  have h := (mul_pos hm hh).trans_le hg
  rw [rational_inflection_approx (abs_pos.mp h)]
  calc
    _ ≤ H^(-3+δ)/(3*(m*H)) := by gcongr
    _ = _ := by
      rw [show -4+δ = (-3+δ)-1 by ring, Real.rpow_sub hh, Real.rpow_one]
      ring

/-- No slope cap is required. Even fixed small curvature suffices. -/
theorem small_curvature_floor {a b c g H : ℝ} (hh : 1 ≤ H)
    (hd : 1 ≤ |cubicDisc a b c g|) (hg : |g| ≤ H)
    (ha : |a| *H ≤ 1/64) (hc : |c| ≤ 1/4) :
    1/2 * H^(-(1/3 : ℝ)) ≤ |b| := by
  apply small_inflection_slope_floor (by linarith)
  by_contra! small
  have hb : |b| ≤ 1 := by
    by_contra! big
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) big.le 3
    nlinarith [mul_le_mul h hh (by norm_num) (by positivity)]
  have ha' : |a| ≤ 1/64 := (le_mul_of_one_le_right (abs_nonneg _) hh).trans ha
  have hag := (mul_le_mul_of_nonneg_left hg (abs_nonneg a)).trans ha
  apply (not_le_of_gt small)
  apply small_inflection_slope_cube_floor hd hg
  rw [show 27* |a|^2* |g|^2 = 27*(|a| * |g|)^2 by ring,
    show 18* |a| * |b| * |c| * |g| = 18*(|a| * |g|)* |b| * |c| by ring]
  calc
    _ ≤ (1:ℝ)^2*(1/4)^2 + 4*(1/64)*(1/4)^3 + 27*(1/64)^2 + 18*(1/64)*1*(1/4) := by
      gcongr
    _ ≤ _ := by norm_num

end WirsingCubic
