import HistogramGlobalEnergy

open MeasureTheory Set
open scoped BigOperators

namespace B3Histogram

noncomputable section

/-- Shift a grid of L unit cells to [-1/2,1/2] and divide its mass by M. -/
def normalizedHistogram {ι : Type*} [Fintype ι] (a : ι → ℤ)
    (H : ι → ℝ) (L M : ℝ) (x : ℝ) : ℝ :=
  histogram (fun i => (a i:ℝ)/L-1/2) (fun i => L/M*H i) (1/L) x

private theorem box_bounds (a w x : ℝ) : 0 ≤ box a w x ∧ box a w x ≤ 1 := by
  unfold box
  by_cases hx : x ∈ Icc a (a+w)
  · rw [Set.indicator_of_mem hx]
    norm_num
  · rw [Set.indicator_of_notMem hx]
    norm_num

private theorem integrable_box (a w : ℝ) : Integrable (box a w) volume := by
  rw [box, integrable_indicator_iff measurableSet_Icc]
  exact integrableOn_const (by simp [Real.volume_Icc])

private theorem integral_box (a w : ℝ) (hw : 0 ≤ w) : ∫ x, box a w x = w := by
  rw [box, integral_indicator_one measurableSet_Icc]
  simp only [MeasureTheory.Measure.real, Real.volume_Icc,
    show a+w-a=w by ring, ENNReal.toReal_ofReal hw]

/-- Finite histogram mass is precisely width times sum of weights. -/
theorem histogram_integral {ι : Type*} [Fintype ι] (a H : ι → ℝ) (w : ℝ)
    (hw : 0 ≤ w) : (∫ x, histogram a H w x) = w*∑ i,H i := by
  classical
  unfold histogram
  rw [integral_finsetSum _ (fun i _ => (integrable_box (a i) w).const_mul (H i)),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul, integral_box _ _ hw]
  ring

/-- The normalized finite histogram is in White's bounded admissible
class: integrable, nonnegative, supported, bounded and mass one. -/
theorem normalized_histogram_admissible {ι : Type*} [Fintype ι]
    (a : ι → ℤ) (H : ι → ℝ) {L M : ℝ} (hL : 0 < L) (hM : 0 < M)
    (hmass : ∑ i,H i = M) (hH : ∀ i, 0 ≤ H i)
    (ha : ∀ i, 0 ≤ (a i:ℝ) ∧ (a i:ℝ)+1 ≤ L) :
    Integrable (normalizedHistogram a H L M) volume ∧
      (∀ x, 0 ≤ normalizedHistogram a H L M x) ∧
      (∀ x, x ∉ Icc (-1/2:ℝ) (1/2) → normalizedHistogram a H L M x = 0) ∧
      (∃ C, ∀ x, normalizedHistogram a H L M x ≤ C) ∧
      ∫ x, normalizedHistogram a H L M x = 1 := by
  classical
  refine ⟨?_,?_,?_,⟨L,?_⟩,?_⟩
  · unfold normalizedHistogram histogram
    exact integrable_finsetSum _ (fun i _ =>
      (integrable_box ((a i:ℝ)/L-1/2) (1/L)).const_mul (L/M*H i))
  · intro x
    unfold normalizedHistogram histogram
    exact Finset.sum_nonneg (fun i _ =>
      mul_nonneg (mul_nonneg (div_nonneg hL.le hM.le) (hH i)) (box_bounds _ _ _).1)
  · intro x hx
    unfold normalizedHistogram histogram
    apply Finset.sum_eq_zero
    intro i _
    have hi : x ∉ Icc ((a i:ℝ)/L-1/2) ((a i:ℝ)/L-1/2+1/L) := by
      intro h
      apply hx
      have hl : 0 ≤ (a i:ℝ)/L := div_nonneg (ha i).1 hL.le
      have hr : ((a i:ℝ)+1)/L ≤ 1 := (div_le_iff₀ hL).2 (by simpa using (ha i).2)
      rw [add_div] at hr
      exact ⟨by linarith [h.1],by linarith [h.2]⟩
    rw [box, Set.indicator_of_notMem hi, mul_zero]
  · intro x
    unfold normalizedHistogram histogram
    calc
      _ ≤ ∑ i, (L/M*H i)*1 :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
          (box_bounds _ _ _).2 (mul_nonneg (div_nonneg hL.le hM.le) (hH i)))
      _ = L := by
        simp only [mul_one, ← Finset.mul_sum, hmass]
        field_simp [ne_of_gt hM]
  · unfold normalizedHistogram
    rw [histogram_integral _ _ _ (by positivity), ← Finset.mul_sum, hmass]
    field_simp [ne_of_gt hL,ne_of_gt hM]

private theorem scaled_hat (L x : ℝ) (hL : 0 < L) :
    max 0 (1/L-|x/L|) = (max 0 (1-|x|))/L := by
  rw [abs_div, abs_of_pos hL, ← sub_div]
  by_cases h : 0 ≤ 1-|x|
  · rw [max_eq_right (div_nonneg h hL.le), max_eq_right h]
  · have hn : 1-|x| ≤ 0 := le_of_not_ge h
    rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg hn hL.le), max_eq_left hn, zero_div]

/-- Exact normalized convolution: the translated/dilated hat sum has
height multiplier L/M² and horizontal coordinate L*t+L. -/
theorem normalized_autoconv {ι : Type*} [Fintype ι] (a : ι → ℤ) (H : ι → ℝ)
    {L M : ℝ} (hL : 0 < L) (hM : 0 < M) (t : ℝ) :
    (∫ y, normalizedHistogram a H L M y * normalizedHistogram a H L M (t-y)) =
      L/M^2 * hatSum (pairLoc a) (pairWeight H) (L*t+L) := by
  unfold normalizedHistogram
  rw [histogram_autoconv, hatSum, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [pairLoc,pairWeight,Int.cast_add,Int.cast_one]
  have he : t-((a i:ℝ)/L-1/2+((a j:ℝ)/L-1/2)+1/L) =
      (L*t+L-((a i:ℝ)+(a j:ℝ)+1))/L := by
    field_simp [ne_of_gt hL]
    ring
  rw [he, scaled_hat _ _ hL]
  field_simp [ne_of_gt hL,ne_of_gt hM]

/-- The unit-support histogram energy is L/M⁴ times the original
hat energy over its full grid interval. -/
theorem normalized_histogram_energy {ι : Type*} [Fintype ι] (a : ι → ℤ)
    (H : ι → ℝ) {L M : ℝ} (hL : 0 < L) (hM : 0 < M) :
    (∫ t in (-1:ℝ)..1,
      (∫ y, normalizedHistogram a H L M y * normalizedHistogram a H L M (t-y))^2) =
    L/M^4*(∫ t in (0:ℝ)..2*L, (hatSum (pairLoc a) (pairWeight H) t)^2) := by
  have he : (∫ t in (-1:ℝ)..1,
      (∫ y, normalizedHistogram a H L M y * normalizedHistogram a H L M (t-y))^2) =
      ∫ t in (-1:ℝ)..1, (L/M^2)^2*(hatSum (pairLoc a) (pairWeight H) (L*t+L))^2 := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [normalized_autoconv a H hL hM, mul_pow]
  have hscale := intervalIntegral.integral_comp_mul_add
    (fun x : ℝ => (hatSum (pairLoc a) (pairWeight H) x)^2)
    (a := (-1:ℝ)) (b := (1:ℝ)) (ne_of_gt hL) L
  rw [he, intervalIntegral.integral_const_mul, hscale]
  simp only [mul_neg, mul_one, neg_add_cancel, smul_eq_mul,
    show L+L=2*L by ring]
  field_simp
  ring

end
end B3Histogram

#print axioms B3Histogram.histogram_integral
#print axioms B3Histogram.normalized_histogram_admissible
#print axioms B3Histogram.normalized_autoconv
#print axioms B3Histogram.normalized_histogram_energy
