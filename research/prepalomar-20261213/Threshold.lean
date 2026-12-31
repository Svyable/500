import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.Cast.Order

namespace PrePalomar

theorem threshold_coefficients (n : ℕ) (hn : 73 ≤ n) :
    2 * (n:ℚ) * (28/29:ℚ)^n + 256 * (15/16:ℚ)^n ≤ 68/5 ∧
    2 * (n:ℚ) * (29/30:ℚ)^n ≤ 123/10 := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    have big : (73:ℚ) ≤ n := by exact_mod_cast hn
    have step (r : ℚ) (hr : 0 ≤ r) (hl : r ≤ 29/30) :
        2 * (n + 1 : ℚ) * r^(n+1) ≤ 2 * (n:ℚ) * r^n := by
      rw [pow_succ]
      have he : ((n:ℚ) + 1) * r ≤ n := by
        linarith [mul_le_mul_of_nonneg_left hl (show (0:ℚ) ≤ n + 1 by linarith)]
      nlinarith only [mul_le_mul_of_nonneg_right he (pow_nonneg hr n)]
    have he : (15/16:ℚ)^(n+1) ≤ (15/16:ℚ)^n := by
      rw [pow_succ]
      nlinarith only [pow_nonneg (by norm_num : (0:ℚ) ≤ 15/16) n]
    rw [Nat.cast_add,Nat.cast_one]
    constructor
    · linarith only [step (28/29) (by norm_num) (by norm_num),he,ih.1]
    · exact (step (29/30) (by norm_num) le_rfl).trans ih.2

theorem leading_algebra (n m : ℚ) (hn : 73 ≤ n) (hm : 0 ≤ m)
    (hq : (n - 148/5) * m^2 + 197/10*m ≤ 32) : n*m^2 < 32 := by
  by_contra! bad
  have mp : 0 < m := by
    by_contra! h
    have z : m = 0 := le_antisymm h hm
    norm_num [z] at bad
  have h1 : (197/10:ℚ) * m ≤ 148/5*m^2 := by linarith only [hq,bad]
  have h2 : (197/10:ℚ) ≤ 148/5*m := by
    apply (mul_le_mul_iff_right₀ mp).mp
    nlinarith only [h1]
  have h3 : (197/296:ℚ) ≤ m := by linarith
  have h4 : (197/296:ℚ)^2 ≤ m^2 :=
    pow_le_pow_left₀ (by norm_num) h3 2
  have a1 := mul_le_mul (show (73 - 148/5:ℚ) ≤ n-148/5 by linarith)
    h4 (sq_nonneg (197/296:ℚ)) (show 0 ≤ n-148/5 by linarith)
  have b1 := mul_le_mul_of_nonneg_left h3 (show (0:ℚ) ≤ 197/10 by norm_num)
  linarith only [hq,a1,b1]

theorem finite_moment_threshold (n : ℕ) (m δ : ℚ) (hn : 73 ≤ n)
    (hm : 0 ≤ m) (hd : 0 ≤ δ)
    (h : ((n : ℚ) - 16) * m ^ 2 + 32 * m + δ ≤
      32 + 2 * n * ((28/29:ℚ)^n * m ^ 2 + (29/30:ℚ)^n * m) +
      256 * (15/16:ℚ)^n * m ^ 2) :
    (n:ℚ)*m^2 < 32 := by
  obtain ⟨ha,hb⟩ := threshold_coefficients n hn
  apply leading_algebra _ _ (by exact_mod_cast hn) hm
  nlinarith only [h,hd,mul_le_mul_of_nonneg_right ha (sq_nonneg m),
    mul_le_mul_of_nonneg_right hb hm]

end PrePalomar
#print axioms PrePalomar.finite_moment_threshold
