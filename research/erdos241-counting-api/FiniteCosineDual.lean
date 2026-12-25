import WhiteTransfer
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

open Finset Real Filter
open scoped BigOperators

namespace White241Cosine
noncomputable section

/-- Shifted integer grid: indices 0,...,2L-1 have coordinates -L,...,L-1. -/
def C (L : ℕ) (a : ℝ) (i : ℕ) : ℝ := Real.cos (a * ((i : ℝ) - L))

/-- Telescoping the sine addition formula, so no DFT or limiting argument is needed. -/
theorem telescoping (a b : ℝ) (n : ℕ) :
    2 * Real.sin (a/2) * (∑ i ∈ range n, Real.cos (a*i-b)) =
      Real.sin (a*n-b-a/2) - Real.sin (-b-a/2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, Nat.cast_succ]
    have h : a * ((n:ℝ)+1) - b - a/2 = (a*n-b)+a/2 := by ring
    rw [h, show a*n-b-a/2 = (a*n-b)-a/2 by ring, Real.sin_add, Real.sin_sub]
    ring

theorem grid_sum (L : ℕ) (a : ℝ) :
    Real.sin (a/2) * (∑ i ∈ range (2*L), C L a i) =
      Real.sin (a*L) * Real.cos (a/2) := by
  have h := telescoping a (a*L) (2*L)
  simp only [Nat.cast_mul, Nat.cast_ofNat] at h
  have he : (∑ i ∈ range (2*L), Real.cos (a*i-a*L)) =
      ∑ i ∈ range (2*L), C L a i := by
    apply sum_congr rfl
    intro i _
    unfold C
    congr 1 <;> ring
  rw [he, show a*(2*(L:ℝ))-a*L-a/2 = a*L-a/2 by ring,
    show -(a*L)-a/2 = -(a*L+a/2) by ring,
    Real.sin_neg, Real.sin_sub, Real.sin_add] at h
  nlinarith

theorem grid_zero (L : ℕ) (a : ℝ)
    (hs : Real.sin (a*L) = 0) (hn : Real.sin (a/2) ≠ 0) :
    (∑ i ∈ range (2*L), C L a i) = 0 := by
  have h := grid_sum L a
  rw [hs, zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hn

def freq (L j : ℕ) : ℝ := Real.pi * (4*(j:ℝ)+3) / (2*L)

theorem freq_mul (L j : ℕ) (hL : 0 < L) :
    freq L j * L = (2*(j:ℝ)+1) * Real.pi + Real.pi/2 := by
  have h : (L:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hL)
  unfold freq
  field_simp
  ring

theorem freq_sin (L j : ℕ) (hL : 0 < L) :
    Real.sin (freq L j * L) = -1 := by
  rw [freq_mul L j hL, show (2*(j:ℝ)+1)*Real.pi+Real.pi/2 =
      Real.pi/2 + j*(2*Real.pi) + Real.pi by ring,
    Real.sin_add_pi, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]

theorem freq_pos (L j : ℕ) (hL : 0 < L) : 0 < freq L j := by
  unfold freq
  positivity

theorem freq_lt_pi (L j : ℕ) (hL : 1000 ≤ L) (hj : j < 60) :
    freq L j < Real.pi := by
  have h : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  unfold freq
  rw [div_lt_iff₀ (by positivity)]
  have hj' : (j:ℝ) < 60 := by exact_mod_cast hj
  have hL' : (1000:ℝ) ≤ L := by exact_mod_cast hL
  nlinarith [Real.pi_pos, mul_pos Real.pi_pos (show 0 < 2*(L:ℝ)-(4*j+3) by linarith)]

theorem sine_half_ne {a : ℝ} (ha : 0 < a) (hb : a < 2*Real.pi) :
    Real.sin (a/2) ≠ 0 :=
  ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

theorem grid_orth (L j k : ℕ) (hL : 1000 ≤ L) (hj : j < 60) (hk : k < 60) :
    (∑ i ∈ range (2*L), C L (freq L j) i * C L (freq L k) i) =
      if j=k then (L:ℝ) else 0 := by
  have hl : 0 < L := by omega
  have ha := freq_pos L j hl
  have hb := freq_pos L k hl
  have ha' := freq_lt_pi L j hL hj
  have hb' := freq_lt_pi L k hL hk
  have hs : Real.sin ((freq L j + freq L k)*L) = 0 := by
    rw [add_mul, freq_mul L j hl, freq_mul L k hl,
      show (2*(j:ℝ)+1)*Real.pi+Real.pi/2+
        ((2*(k:ℝ)+1)*Real.pi+Real.pi/2) = ((2*j+2*k+3:ℕ):ℝ)*Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi]
  have hplus := grid_zero L (freq L j + freq L k) hs
    (sine_half_ne (by linarith) (by linarith))
  have hprod : 2 * (∑ i ∈ range (2*L), C L (freq L j) i * C L (freq L k) i) =
      (∑ i ∈ range (2*L), C L (freq L j + freq L k) i) +
      ∑ i ∈ range (2*L), C L (freq L j - freq L k) i := by
    rw [← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro i _
    unfold C
    rw [add_mul, sub_mul, Real.cos_add, Real.cos_sub]
    ring
  rw [hplus, zero_add] at hprod
  by_cases h : j=k
  · subst k
    simp only [sub_self, C, zero_mul, Real.cos_zero, sum_const, card_range,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, mul_one] at hprod
    simp only [if_pos rfl]
    linarith
  · have hdiff : Real.sin ((freq L j-freq L k)*L) = 0 := by
      rw [sub_mul, freq_mul L j hl, freq_mul L k hl,
        show (2*(j:ℝ)+1)*Real.pi+Real.pi/2-
          ((2*(k:ℝ)+1)*Real.pi+Real.pi/2) =
            ((2*(j:ℤ)-2*k:ℤ):ℝ)*Real.pi by push_cast; ring,
        Real.sin_int_mul_pi]
    have hne : freq L j ≠ freq L k := by
      intro he
      have he' := congrArg (fun x : ℝ => x*(L:ℝ)) he
      rw [freq_mul L j hl, freq_mul L k hl] at he'
      have hcast : (j:ℝ) ≠ k := by exact_mod_cast h
      apply hcast
      have hzero : ((j:ℝ)-k)*Real.pi = 0 := by nlinarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right Real.pi_ne_zero)
    have hsn : Real.sin ((freq L j-freq L k)/2) ≠ 0 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [show (freq L j-freq L k)/2 = -((freq L k-freq L j)/2) by ring, Real.sin_neg]
        exact neg_ne_zero.mpr (sine_half_ne (by linarith) (by linarith))
      · exact sine_half_ne (by linarith) (by linarith)
    rw [grid_zero L _ hdiff hsn] at hprod
    simp [h]; linarith

/-- A deliberately small coefficient: no optimization or floating point needed. -/
def w (j : ℕ) : ℝ := 5 / (4*(4*(j:ℝ)+3))

theorem w_nonneg (j : ℕ) : 0 ≤ w j := by unfold w; positivity

/-- Elementary lower cotangent bound, from cos x≥1−x²/2 and sin x≤x. -/
theorem cot_lower (x : ℝ) (hx : 0 < x) (h1 : x < 1) :
    1/x-x/2 ≤ Real.cos x / Real.sin x := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hx (lt_trans (by linarith : x<1)
    (by linarith [Real.pi_gt_three]))
  have hsl := (Real.sin_lt hx).le
  have hs2 := Real.sin_pos_of_pos_of_lt_pi (show 0 < x/2 by positivity)
    (by linarith [Real.pi_gt_three])
  have hsin2 := (Real.sin_lt (show 0 < x/2 by positivity)).le
  have hcos : 1 - x^2/2 ≤ Real.cos x := by
    rw [show x = x/2+x/2 by ring, Real.cos_add]
    nlinarith [Real.sin_sq_add_cos_sq (x/2), sq_nonneg (Real.sin (x/2)),
      mul_nonneg (sub_nonneg.mpr hsin2) (add_nonneg hs2.le (show 0 ≤ x/2 by positivity))]
  have hcoef : 0 ≤ 1/x-x/2 := by
    rw [sub_nonneg, div_le_div_iff₀ (by positivity : 0 < (2:ℝ)) hx]
    nlinarith
  rw [le_div_iff₀ hs]
  calc (1/x-x/2)*Real.sin x ≤ (1/x-x/2)*x := mul_le_mul_of_nonneg_left hsl hcoef
    _ = 1-x^2/2 := by field_simp; ring
    _ ≤ Real.cos x := hcos

theorem grid_mean_bound (L j : ℕ) (hL : 1000 ≤ L) (hj : j<60) :
    (∑ i ∈ range (2*L), C L (freq L j) i) / L ≤
      -(14 / (11*(4*(j:ℝ)+3))) + (22/7)*(4*(j:ℝ)+3)/(8*(L:ℝ)^2) := by
  have hl : 0 < L := by omega
  have hlr : (0:ℝ) < L := by exact_mod_cast hl
  let x : ℝ := freq L j/2
  have hx : 0 < x := by unfold x; positivity [freq_pos L j hl]
  have hx1 : x < 1 := by
    have hj' : (j:ℝ) < 60 := by exact_mod_cast hj
    have hL' : (1000:ℝ) ≤ L := by exact_mod_cast hL
    have hp : Real.pi < 22/7 := by linarith [Real.pi_lt_d6]
    dsimp [x, freq]
    have hmul := mul_lt_mul_of_pos_right hp (show 0 < 4*(j:ℝ)+3 by positivity)
    rw [div_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx (by linarith [Real.pi_gt_three])
  have h := grid_sum L (freq L j)
  rw [freq_sin L j hl] at h
  change Real.sin x * _ = -1 * Real.cos x at h
  have hmean : (∑ i ∈ range (2*L), C L (freq L j) i) =
      -(Real.cos x / Real.sin x) := by
    rw [neg_div, eq_div_iff (ne_of_gt hs)]
    nlinarith
  rw [hmean]
  have hc := cot_lower x hx hx1
  have hp : Real.pi < 22/7 := by linarith [Real.pi_lt_d6]
  have rpos : 0 < (4*(j:ℝ)+3) := by positivity
  have h1 : 14/(11*(4*(j:ℝ)+3)) ≤ (1/x)/L := by
    rw [show (1/x)/L = 4/(Real.pi*(4*(j:ℝ)+3)) by
      dsimp [x, freq]; field_simp; ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_lt_mul_of_pos_right hp rpos]
  have h2 : (x/2)/L ≤ (22/7)*(4*(j:ℝ)+3)/(8*(L:ℝ)^2) := by
    rw [show (x/2)/L = Real.pi*(4*(j:ℝ)+3)/(8*(L:ℝ)^2) by
      dsimp [x, freq]; field_simp; ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hp.le rpos.le) (by positivity)
  have h3 := (div_le_div_iff_of_pos_right hlr).2 hc
  rw [sub_div] at h3
  linarith

end
end White241Cosine
