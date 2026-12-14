module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Card
import FiniteBound
import SizeMoment

public section

namespace Trifference

private theorem sizes {n : ℕ} (hn : 768 ≤ n) :
    27 ≤ Real.sqrt n ∧ 4 * Real.sqrt 2 ≤ 6 := by
  have hn' : (768 : ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · nlinarith [Real.sqrt_nonneg (n : ℝ), Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]
  · nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

private theorem sharpen (x m s r : ℝ) (hx : 768 ≤ x)
    (hs : 27 ≤ s) (hsq : s^2 = x) (hr : 0 ≤ r) (hr6 : r ≤ 6) (hrq : r^2 = 32)
    (q : x * (((x - 16) * m + 16)^2 - 32 * (x - 8)) ≤ 1) :
    s * (x * m + 16) ≤ r * (x + 12) := by
  have aux : s * ((x - 16) * m + 16) ≤ r * (x - 4) := by
    have sq : (s * ((x - 16) * m + 16))^2 ≤ (r * (x - 4))^2 := by
      rw [mul_pow, mul_pow r, hsq, hrq]
      linarith only [q]
    have pos := mul_nonneg hr (show 0 ≤ x - 4 by linarith)
    by_contra! gt
    exact (not_lt_of_ge sq) (pow_lt_pow_left₀ gt pos (by decide : 2 ≠ 0))
  apply (mul_le_mul_iff_right₀ (show 0 < x - 16 by linarith)).mp
  linarith only [mul_le_mul_of_nonneg_left aux (show 0 ≤ x by linarith), hs, hr6]

/-- An explicit remainder after the first two terms, with denominators cleared. -/
theorem explicit_bound (n : ℕ) (hn : 768 ≤ n) (C : Finset (Fin n → Fin 3))
    (h : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ y → x ≠ z → y ≠ z →
      ∃ i, x i ≠ y i ∧ x i ≠ z i ∧ y i ≠ z i) :
    Real.sqrt n * ((n : ℝ) * (C.card * (2/3:ℝ)^n) + 16) ≤
      4 * Real.sqrt 2 * ((n : ℝ) + 12) := by
  have q := Contact399.square_bound (C := C) h hn
  unfold Contact399.density at q
  have qr := (Rat.cast_le (K := ℝ)).mpr q
  push_cast at qr
  obtain ⟨hs, hr⟩ := sizes hn
  apply sharpen _ _ _ _ (by exact_mod_cast hn) hs
    (Real.sq_sqrt (Nat.cast_nonneg n)) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hr
  · rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  · exact qr

/-- Every trifferent code at length at least 768 lies strictly below the leading envelope. -/
theorem four_sqrt_two (n : ℕ) (hn : 768 ≤ n) (C : Finset (Fin n → Fin 3))
    (h : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ y → x ≠ z → y ≠ z →
      ∃ i, x i ≠ y i ∧ x i ≠ z i ∧ y i ≠ z i) :
    Real.sqrt n * (C.card * (2/3:ℝ)^n) < 4 * Real.sqrt 2 := by
  obtain ⟨hs, hr⟩ := sizes hn
  have hn' : (768 : ℝ) ≤ n := by exact_mod_cast hn
  apply (mul_lt_mul_iff_right₀ (show (0 : ℝ) < n by linarith)).mp
  linarith only [explicit_bound n hn C h, hs, hr]

/-- The strict leading envelope already holds from length 39. -/
theorem four_sqrt_two_from_39 (n : ℕ) (hn : 39 ≤ n) (C : Finset (Fin n → Fin 3))
    (h : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ y → x ≠ z → y ≠ z →
      ∃ i, x i ≠ y i ∧ x i ≠ z i ∧ y i ≠ z i) :
    Real.sqrt n * (C.card * (2/3:ℝ)^n) < 4 * Real.sqrt 2 := by
  exact four_sqrt_two_39 n hn C h

end Trifference
