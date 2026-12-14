module
public import Rescue
public import WallisBound

@[expose] public section
namespace Trifference.Rescue
open Finset Trifference.Uniform
open scoped Real

theorem boosted_corrected (m : ℕ) (hm : 2 ≤ m) :
    ∃ C : Finset (Codeword m), trifferent C ∧
      (25/24:ℝ)^2 * (π/2) * (81:ℝ)^m ≤ ((25:ℝ)^m + 4 - 3*9^m) * (C.card:ℝ)^2 := by
  obtain ⟨C,hc,h⟩ := rescue_product m hm
  refine ⟨C,hc,?_⟩
  let d := pivotDegree m
  have he : 2*(d:ℝ)+3*(9:ℝ)^m = 25^m+2 := by exact_mod_cast degree_eq m
  have ht : (25/24:ℝ) * (f d : ℝ) * (9:ℝ)^m ≤ C.card := by
    have hh : (↑((25/24:ℚ) * f d * (9:ℚ)^m) : ℝ) ≤ ↑(C.card:ℚ) := by exact_mod_cast h
    push_cast at hh
    exact hh
  have hp : 0 < (f d : ℝ) := by exact_mod_cast pos d
  have sq := pow_le_pow_left₀ (by positivity) ht 2
  rw [show (25:ℝ)^m + 4 - 3*9^m = 2*(d:ℝ)+2 by linarith only [he]]
  calc
    _ ≤ (25/24:ℝ)^2 * ((2*(d:ℝ)+2) * (f d : ℝ)^2) * (81:ℝ)^m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (wallis_lower d) (by positivity)) (by positivity)
    _ = (2*(d:ℝ)+2) * ((25/24:ℝ) * (f d : ℝ) * (9:ℝ)^m)^2 := by
      rw [mul_pow, ← pow_mul (9:ℝ), Nat.mul_comm m 2, pow_mul, show (9:ℝ)^2 = 81 by norm_num]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left sq (by positivity)

/-- Uniform coefficient for all positive block lengths. -/
theorem boosted_product (m : ℕ) (hm : 0 < m) :
    ∃ C : Finset (Codeword m), trifferent C ∧
      (25/24:ℝ) * Real.sqrt (π/2) * (9/5:ℝ)^m ≤ C.card := by
  by_cases h1 : m = 1
  · subst m
    obtain ⟨C,hc,h⟩ := uniform_product 1
    rw [show pivotDegree 1 = 0 by decide, f, pow_one, one_mul] at h
    have h9 : (9:ℝ) ≤ C.card := by exact_mod_cast h
    have q := wallis_lower 0
    norm_num [f] at q
    refine ⟨C,hc,le_trans ?_ h9⟩
    apply le_of_sq_le_sq _ (by positivity)
    rw [pow_one, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    linarith only [q]
  obtain ⟨C,hc,h⟩ := boosted_corrected m (by omega)
  refine ⟨C,hc,?_⟩
  have ha : (9:ℝ) ≤ 9^m := by
    simpa only [pow_one] using pow_le_pow_right₀ (show (1:ℝ) ≤ 9 by norm_num) hm
  have hb : (25:ℝ)^m + 4 - 3*9^m ≤ 25^m := by linarith
  have small := h.trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), mul_pow,
    ← pow_mul (9:ℝ), Nat.mul_comm m 2, pow_mul, show (9:ℝ)^2 = 81 by norm_num,
    ← pow_mul (5:ℝ), Nat.mul_comm m 2, pow_mul, show (5:ℝ)^2 = 25 by norm_num]
  rwa [mul_comm ((C.card:ℝ)^2)]

/-- Sharp squared coefficient for the improved unrounded formula. -/
theorem boosted_ceiling (c : ℝ) (M : ℕ)
    (h : ∀ m ≥ M, c ≤ (25:ℝ)^m * ((25/24:ℝ) * (f (pivotDegree m) : ℝ))^2) :
    c ≤ (25/24:ℝ)^2 * (π/2) := by
  rw [mul_comm, ← div_le_iff₀ (by positivity)]
  apply wallis_ceiling _ M
  intro m hm
  rw [div_le_iff₀ (by positivity)]
  have a := h m hm
  rw [mul_pow] at a
  linarith only [a]

end Trifference.Rescue
