module
public import Uniform
public import Mathlib.Analysis.Real.Pi.Wallis

@[expose] public section
namespace Trifference
open Finset Trifference.Uniform
open scoped Real

theorem wallis_eq (d : ℕ) :
    Real.Wallis.W d = (2*(d:ℝ)+1) * (f d : ℝ)^2 := by
  induction d with
  | zero => simp [Real.Wallis.W, f]
  | succ d ih =>
    rw [Real.Wallis.W_succ, ih, f]
    push_cast
    field_simp
    ring

theorem wallis_lower (d : ℕ) :
    π/2 ≤ (2*(d:ℝ)+2) * (f d : ℝ)^2 := by
  have h := Real.Wallis.le_W d
  rw [wallis_eq, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h
  apply le_of_mul_le_mul_left _ (show 0 < 2*(d:ℝ)+1 by positivity)
  linarith only [h]

/-- The correction keeps the exact effect of the three excluded diagonals. -/
theorem wallis_corrected (m : ℕ) :
    ∃ C : Finset (Codeword m), trifferent C ∧
      π/2 * (81:ℝ)^m ≤ ((25:ℝ)^m + 4 - 3*9^m) * (C.card:ℝ)^2 := by
  obtain ⟨C,hc,h⟩ := uniform_product m
  refine ⟨C,hc,?_⟩
  let d := pivotDegree m
  have he : 2*(d:ℝ)+3*(9:ℝ)^m = 25^m+2 := by exact_mod_cast degree_eq m
  have ht : (f d : ℝ) * (9:ℝ)^m ≤ C.card := by exact_mod_cast h
  have hp : 0 < (f d : ℝ) := by exact_mod_cast pos d
  have sq := pow_le_pow_left₀ (by positivity) ht 2
  rw [show (25:ℝ)^m + 4 - 3*9^m = 2*(d:ℝ)+2 by linarith only [he]]
  calc
    _ ≤ (2*(d:ℝ)+2) * (f d : ℝ)^2 * (81:ℝ)^m :=
      mul_le_mul_of_nonneg_right (wallis_lower d) (by positivity)
    _ = (2*(d:ℝ)+2) * ((f d : ℝ) * (9:ℝ)^m)^2 := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm m 2, pow_mul, show (9:ℝ)^2 = 81 by norm_num]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left sq (by positivity)

/-- Uniform coefficient for all positive block lengths. -/
theorem wallis_product (m : ℕ) (hm : 0 < m) :
    ∃ C : Finset (Codeword m), trifferent C ∧
      Real.sqrt (π/2) * (9/5:ℝ)^m ≤ C.card := by
  obtain ⟨C,hc,h⟩ := wallis_corrected m
  refine ⟨C,hc,?_⟩
  have ha : (9:ℝ) ≤ 9^m := by
    simpa only [pow_one] using pow_le_pow_right₀ (show (1:ℝ) ≤ 9 by norm_num) hm
  have hb : (25:ℝ)^m + 4 - 3*9^m ≤ 25^m := by linarith
  have small := h.trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow,
    ← pow_mul, Nat.mul_comm m 2, pow_mul, show (9:ℝ)^2 = 81 by norm_num,
    ← pow_mul (5:ℝ), Nat.mul_comm m 2, pow_mul, show (5:ℝ)^2 = 25 by norm_num]
  rwa [mul_comm ((C.card:ℝ)^2)]

open Filter
open scoped Topology

/-- An upper limit on what the unrounded degree estimate alone can certify.
This hypothesis compares against the formula, not against the extremal code. -/
theorem wallis_ceiling (c : ℝ) (M : ℕ)
    (h : ∀ m ≥ M, c ≤ (25:ℝ)^m * (f (pivotDegree m) : ℝ)^2) :
    c ≤ π/2 := by
  have hz : Tendsto (fun m : ℕ => (9/25:ℝ)^m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have ht : Tendsto (fun m : ℕ => (1 - 3*(9/25:ℝ)^m) * c) atTop (𝓝 c) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub
      (hz.const_mul 3)).mul_const c
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop 2] with m hm hm2
  let d := pivotDegree m
  have he : 2*(d:ℝ)+3*(9:ℝ)^m = 25^m+2 := by exact_mod_cast degree_eq m
  have hp : (0:ℝ) < 25^m := by positivity
  have hw := Real.Wallis.W_le d
  rw [wallis_eq] at hw
  have hl := mul_le_mul_of_nonneg_right
    (show (25:ℝ)^m - 3*9^m ≤ 2*(d:ℝ)+1 by linarith only [he]) (sq_nonneg (f d : ℝ))
  have hs : 0 ≤ (1 - 3*(9/25:ℝ)^m) := by
    have hx := pow_le_pow_of_le_one (show (0:ℝ) ≤ 9/25 by norm_num)
      (show (9/25:ℝ) ≤ 1 by norm_num) hm2
    linarith only [hx]
  refine le_trans (mul_le_mul_of_nonneg_left (h m hm) hs) ?_
  rw [← mul_assoc, div_pow, show (1 - 3*((9:ℝ)^m / 25^m))*25^m = 25^m-3*9^m by
    rw [sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hp.ne']]
  exact hl.trans hw

end Trifference
