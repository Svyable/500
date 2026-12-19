import Mathlib

namespace HexagonInstruments

theorem covariance_sign (h : ℝ → ℝ) (hh : Antitone h) (x y : ℝ) :
    (x - y) * (h x - h y) ≤ 0 := by
  rcases le_total x y with hxy | hyx
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxy)
      (sub_nonneg.mpr (hh hxy))
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hyx)
      (sub_nonpos.mpr (hh hyx))

theorem seam_sign (A B F : ℝ) (hF : 0 < F)
    (hA : F / 2 ≤ A) (hB : B ≤ F / 2) :
    B - 3 * A < 0 := by
  linarith

theorem optimal_of_two_comparisons (Q : ℝ → ℝ → ℝ)
    (hv : ∀ v a : ℝ, 1 ≤ v → 2 ≤ a → Q v a ≤ Q 1 a)
    (ha : ∀ a : ℝ, 2 ≤ a → Q 1 a ≤ Q 1 2) :
    IsLeast {C : ℝ | ∀ v a : ℝ, 1 ≤ v → 2 ≤ a → Q v a ≤ C}
      (Q 1 2) := by
  constructor
  · intro v a hv' ha'
    exact (hv v a hv' ha').trans (ha a ha')
  · intro C hC
    exact hC 1 2 (by norm_num) (by norm_num)

theorem bisect_cover (P : ℝ → Prop) (lo mid hi : ℝ)
    (hl : ∀ x, lo ≤ x → x < mid → P x)
    (hr : ∀ x, mid ≤ x → x < hi → P x) :
    ∀ x, lo ≤ x → x < hi → P x := by
  intro x hxlo hxhi
  by_cases h : x < mid
  · exact hl x hxlo h
  · exact hr x (le_of_not_gt h) hxhi

#print axioms covariance_sign
#print axioms seam_sign
#print axioms optimal_of_two_comparisons
#print axioms bisect_cover

end HexagonInstruments
