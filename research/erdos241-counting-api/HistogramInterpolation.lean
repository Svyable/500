import HistogramBridge

open MeasureTheory Set
open scoped BigOperators

namespace B3Histogram

noncomputable section

theorem integrable_box_product (a b w t : ℝ) :
    Integrable (fun y => box a w y * box b w (t-y)) volume := by
  rw [box_product, integrable_indicator_iff measurableSet_Icc]
  exact integrableOn_const (by simp [Real.volume_Icc])

/-- A finite collection of equal-width weighted cells. -/
def histogram {ι : Type*} [Fintype ι] (a H : ι → ℝ) (w : ℝ) (x : ℝ) : ℝ :=
  ∑ i, H i * box (a i) w x

/-- The complete finite autoconvolution is the sum of triangular hats.
No limiting or Fourier argument is needed. -/
theorem histogram_autoconv {ι : Type*} [Fintype ι] (a H : ι → ℝ) (w t : ℝ) :
    (∫ y, histogram a H w y * histogram a H w (t-y)) =
      ∑ i, ∑ j, (H i * H j) * max 0 (w - |t-(a i+a j+w)|) := by
  classical
  have hprod (i j : ι) : Integrable (fun y =>
      (H i*H j) * (box (a i) w y * box (a j) w (t-y))) volume :=
    (integrable_box_product (a i) (a j) w t).const_mul (H i*H j)
  have hp : (fun y => histogram a H w y * histogram a H w (t-y)) =
      fun y => ∑ i, ∑ j, (H i*H j) * (box (a i) w y * box (a j) w (t-y)) := by
    funext y
    unfold histogram
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hp, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hprod i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hprod i j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul, integral_box_product]

/-- Among the integer-center hats, only the two endpoints of the
containing unit cell contribute to the interpolation. -/
theorem hat_interpolation (m n : ℤ) (θ : ℝ) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) :
    max 0 (1 - |(n:ℝ)+θ-(m:ℝ)|) =
      if m=n then 1-θ else if m=n+1 then θ else 0 := by
  by_cases h : m=n
  · subst m
    rw [ite_eq_left rfl, show (n:ℝ)+θ-(n:ℝ)=θ by ring, abs_of_nonneg h₀,
      max_eq_right (by linarith)]
  · rw [ite_eq_right h]
    by_cases h' : m=n+1
    · rw [ite_eq_left h', h', Int.cast_add, Int.cast_one,
        show (n:ℝ)+θ-((n:ℝ)+1)=θ-1 by ring, abs_of_nonpos (by linarith)]
      have hmax : 0 ≤ 1-( -(θ-1)) := by linarith
      rw [max_eq_right hmax]
      ring
    · rw [ite_eq_right h']
      rcases (show m+1 ≤ n ∨ n+2 ≤ m by omega) with hleft | hright
      · have hc : (m:ℝ)+1 ≤ n := by exact_mod_cast hleft
        rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]
      · have hc : (n:ℝ)+2 ≤ m := by exact_mod_cast hright
        rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]

/-- The exact weighted coefficient at one integer knot. -/
def knot {ι : Type*} [Fintype ι] (loc : ι → ℤ) (weight : ι → ℝ) (n : ℤ) : ℝ :=
  ∑ i, if loc i=n then weight i else 0

/-- Grouping the hat sum into neighboring knots gives exact interpolation,
including repeated knot locations and signed weights. -/
theorem sum_hats_interpolation {ι : Type*} [Fintype ι] (loc : ι → ℤ)
    (weight : ι → ℝ) (n : ℤ) (θ : ℝ) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) :
    (∑ i, weight i * max 0 (1-|(n:ℝ)+θ-(loc i:ℝ)|)) =
      (1-θ)*knot loc weight n + θ*knot loc weight (n+1) := by
  classical
  calc
    _ = ∑ i, ((1-θ)*(if loc i=n then weight i else 0) +
         θ*(if loc i=n+1 then weight i else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hat_interpolation _ _ _ h₀ h₁]
      by_cases h : loc i=n
      · have h' : loc i ≠ n+1 := by omega
        simp [h,mul_comm]
      · by_cases h' : loc i=n+1
        · simp [h',mul_comm]
        · simp [h,h']
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl

end
end B3Histogram

#print axioms B3Histogram.histogram_autoconv
#print axioms B3Histogram.hat_interpolation
#print axioms B3Histogram.sum_hats_interpolation
