import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

open MeasureTheory Set
open scoped BigOperators

namespace B3Histogram

noncomputable section

/-- Unit-height closed cell; endpoints have measure zero. -/
def box (a w : ℝ) : ℝ → ℝ := (Icc a (a+w)).indicator 1

/-- Intersection of the two contributing translated cells. -/
theorem box_product (a b w t : ℝ) :
    (fun y => box a w y * box b w (t-y)) =
      (Icc (max a (t-b-w)) (min (a+w) (t-b))).indicator 1 := by
  have hs : {y : ℝ | y ∈ Icc a (a+w) ∧ t-y ∈ Icc b (b+w)} =
      Icc (max a (t-b-w)) (min (a+w) (t-b)) := by
    ext y
    simp only [mem_ofPred_eq, mem_Icc, max_le_iff, le_min_iff]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
      exact ⟨⟨h₁,by linarith⟩,h₂,by linarith⟩
    · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
      exact ⟨⟨h₁,h₃⟩,by linarith,by linarith⟩
  rw [← hs]
  funext y
  simp only [box]
  by_cases h₁ : y ∈ Icc a (a+w) <;> by_cases h₂ : t-y ∈ Icc b (b+w)
  · rw [Set.indicator_of_mem h₁, Set.indicator_of_mem h₂,
      Set.indicator_of_mem (show y ∈ {y : ℝ | y ∈ Icc a (a+w) ∧
        t-y ∈ Icc b (b+w)} from ⟨h₁,h₂⟩)]
    simp
  · rw [Set.indicator_of_notMem h₂,
      Set.indicator_of_notMem (show y ∉ {y : ℝ | y ∈ Icc a (a+w) ∧
        t-y ∈ Icc b (b+w)} from fun h => h₂ h.2)]
    simp
  · rw [Set.indicator_of_notMem h₁,
      Set.indicator_of_notMem (show y ∉ {y : ℝ | y ∈ Icc a (a+w) ∧
        t-y ∈ Icc b (b+w)} from fun h => h₁ h.1)]
    simp
  · rw [Set.indicator_of_notMem h₁,
      Set.indicator_of_notMem (show y ∉ {y : ℝ | y ∈ Icc a (a+w) ∧
        t-y ∈ Icc b (b+w)} from fun h => h₁ h.1)]
    simp

/-- Equal mesh cells convolve to an exact triangular hat, at every t. -/
theorem integral_box_product (a b w t : ℝ) :
    (∫ y, box a w y * box b w (t-y)) =
      max 0 (w - |t-(a+b+w)|) := by
  have hlen : min (a+w) (t-b) - max a (t-b-w) =
      w - |t-(a+b+w)| := by
    by_cases ht : t ≤ a+b+w
    · rw [min_eq_right (by linarith), max_eq_left (by linarith),
        abs_of_nonpos (by linarith)]
      ring
    · have ht' := lt_of_not_ge ht
      rw [min_eq_left (by linarith), max_eq_right (by linarith),
        abs_of_nonneg (by linarith)]
      ring
  rw [show (fun y => box a w y * box b w (t-y)) =
    (Icc (max a (t-b-w)) (min (a+w) (t-b))).indicator 1 from
      box_product a b w t, integral_indicator_one measurableSet_Icc]
  simp only [MeasureTheory.Measure.real, Real.volume_Icc, hlen]
  by_cases h : 0 ≤ w - |t-(a+b+w)|
  · rw [ENNReal.toReal_ofReal h, max_eq_right h]
  · have hn : w - |t-(a+b+w)| ≤ 0 := le_of_not_ge h
    rw [ENNReal.ofReal_eq_zero.mpr hn, ENNReal.toReal_zero, max_eq_left hn]

/-- An affine segment has this exact average square. -/
theorem linear_segment_energy (a b : ℝ) :
    (∫ x in (0 : ℝ)..1, ((1-x)*a+x*b)^2) = (a^2+a*b+b^2)/3 := by
  have hexp : (∫ x in (0 : ℝ)..1, ((1-x)*a+x*b)^2) =
      ∫ x in (0 : ℝ)..1, a^2+(2*a*(b-a))*x+(b-a)^2*x^2 :=
    intervalIntegral.integral_congr fun x _ => by ring
  have hcont (g : ℝ → ℝ) (hg : Continuous g) :
      IntervalIntegrable g volume 0 1 := hg.intervalIntegrable 0 1
  rw [hexp, intervalIntegral.integral_add
    (hcont _ (by fun_prop)) (hcont _ (by fun_prop)),
    intervalIntegral.integral_add
    (hcont _ (by fun_prop)) (hcont _ (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  norm_num [integral_pow, integral_id, intervalIntegral.integral_const]
  ring

/-- The derivative correction is an exact loss, not an approximation. -/
theorem segment_correction (a b : ℝ) :
    (a^2+a*b+b^2)/3 = (a^2+b^2)/2 - (b-a)^2/6 := by ring

/-- Summing all segment squares with zero endpoint knots yields the
discrete energy minus one sixth of the squared discrete derivative. -/
theorem finite_segment_correction (L : ℕ) (b : ℕ → ℝ)
    (h₀ : b 0 = 0) (hL : b (L+1) = 0) :
    (∑ i ∈ Finset.range (L+1), (b i ^ 2 + b i*b (i+1)+b (i+1)^2)/3) =
      (∑ i ∈ Finset.range L, b (i+1)^2) -
        (∑ i ∈ Finset.range (L+1), (b (i+1)-b i)^2)/6 := by
  have hl : (∑ i ∈ Finset.range (L+1), b i ^ 2) =
      ∑ i ∈ Finset.range L, b (i+1)^2 := by
    rw [Finset.sum_range_succ',h₀]
    simp
  have hr : (∑ i ∈ Finset.range (L+1), b (i+1)^2) =
      ∑ i ∈ Finset.range L, b (i+1)^2 := by
    rw [Finset.sum_range_succ,hL]
    simp
  calc
    _ = ∑ i ∈ Finset.range (L+1), ((b i^2+b (i+1)^2)/2 - (b (i+1)-b i)^2/6) :=
      Finset.sum_congr rfl (fun i _ => segment_correction _ _)
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, Finset.sum_add_distrib, hl, hr]
      ring

/-- Scalar cancellation at the end of the direct histogram proof.
The two energy bounds are explicit assumptions. -/
theorem finite_histogram_b3_bound {c k N u E : ℝ}
    (hc : 0 < c) (hk : 0 < k) (hu : 0 < u) (hL : 0 ≤ N + u - 1)
    (hlo : c * (k*u)^4 ≤ (N+u-1)*E)
    (hhi : E ≤ 2*k*u^4 + 2*k^2*(1+Real.sqrt (8*u))*u^3) :
    k^3 ≤ ((N+u-1)*(2+2*k*(1+Real.sqrt (8*u))/u))/c := by
  have hku : 0 < k*u^4 := mul_pos hk (pow_pos hu 4)
  have h := hlo.trans (mul_le_mul_of_nonneg_left hhi hL)
  have h' : (c*k^3)*(k*u^4) ≤
      ((N+u-1)*(2+2*k*(1+Real.sqrt (8*u))/u))*(k*u^4) := by
    calc
      _ = c*(k*u)^4 := by ring
      _ ≤ (N+u-1)*(2*k*u^4+2*k^2*(1+Real.sqrt (8*u))*u^3) := h
      _ = _ := by field_simp [ne_of_gt hu]
  apply (le_div_iff₀ hc).2
  exact (by simpa [mul_comm] using (le_of_mul_le_mul_right h' hku))

end
end B3Histogram

#print axioms B3Histogram.integral_box_product
#print axioms B3Histogram.linear_segment_energy
#print axioms B3Histogram.finite_segment_correction
#print axioms B3Histogram.finite_histogram_b3_bound
