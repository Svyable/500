module
public import Mathlib
@[expose] public section
/-!
# Stability of pairwise depth reconstruction
Inspired by OpenAI, Synthetic arithmetic cohomology II (Dec 25, 2026),
Part VII, Proposition "Disc geometry from pairwise lengths".
This local real-algebra certificate does not formalize synthetic cohomology.
-/
namespace ShadowReconstruction

noncomputable section

/-- Shared depth in terms of the effective depth and individual radii. -/
def pairDepth (r₁ r₂ h : ℝ) : ℝ :=
  h - Real.sqrt ((r₁-h)*(r₂-h))

/-- Gap from containment in terms of measurement deficit and radius asymmetry. -/
def gap (D x : ℝ) : ℝ := x + Real.sqrt (x*(x+D))

theorem pair_gap (r₁ r₂ h : ℝ) :
    r₁ - pairDepth r₁ r₂ h = gap (r₂-r₁) (r₁-h) := by
  unfold pairDepth gap
  rw [show r₁-h+(r₂-r₁)=r₂-h by ring]
  ring

theorem gap_zero (D : ℝ) : gap D 0 = 0 := by simp [gap]

/-- At equal individual radii, the inverse reconstruction is exactly linear. -/
theorem gap_equal (x : ℝ) (hx : 0 ≤ x) : gap 0 x = 2*x := by
  unfold gap
  rw [add_zero, ← pow_two, Real.sqrt_sq_eq_abs, abs_of_nonneg hx]
  ring

/-- Radius asymmetry forces at least square-root uncertainty near nesting. -/
theorem gap_lower {D x : ℝ} (hD : 0 ≤ D) (hx : 0 ≤ x) :
    Real.sqrt (D*x) ≤ gap D x := by
  have h : D*x ≤ x*(x+D) := by nlinarith [sq_nonneg x]
  have hs := Real.sqrt_le_sqrt h
  unfold gap
  linarith

/-- A global Hölder modulus on any finite range. -/
theorem gap_upper {D x M : ℝ} (hD : 0 ≤ D) (hx : 0 ≤ x) (hxM : x ≤ M) :
    gap D x ≤ (Real.sqrt M + Real.sqrt (M+D))*Real.sqrt x := by
  have hM : 0 ≤ M := hx.trans hxM
  have h1 : Real.sqrt x ≤ Real.sqrt M := Real.sqrt_le_sqrt hxM
  have h2 : Real.sqrt (x+D) ≤ Real.sqrt (M+D) := Real.sqrt_le_sqrt (by linarith)
  have h3 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx
  unfold gap
  rw [Real.sqrt_mul hx]
  calc
    _ = (Real.sqrt x + Real.sqrt (x+D))*Real.sqrt x := by nlinarith only [h3]
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add h1 h2) (Real.sqrt_nonneg _)

/-- Ordered perturbations are controlled by the exact difference of radicands. -/
theorem sqrt_difference_le {u v : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) :
    Real.sqrt u - Real.sqrt v ≤ Real.sqrt (u-v) := by
  have hu := hv.trans hvu
  have huv := sub_nonneg.mpr hvu
  have hle := Real.sqrt_le_sqrt hvu
  have hnon : 0 ≤ Real.sqrt u - Real.sqrt v := sub_nonneg.mpr hle
  have hn := Real.sqrt_nonneg (u-v)
  by_contra! h
  have hm := mul_pos (sub_pos.mpr h) (by linarith : 0 < Real.sqrt u-Real.sqrt v+Real.sqrt (u-v))
  have hp := mul_nonneg (Real.sqrt_nonneg v) hnon
  nlinarith only [Real.sq_sqrt hu, Real.sq_sqrt hv, Real.sq_sqrt huv, hm, hp]

/-- Uniform error bound for depths reconstructed at two nearby readings. -/
theorem gap_stability {D x y M : ℝ} (hD : 0 ≤ D) (hx : 0 ≤ x)
    (hxy : x ≤ y) (hyM : y ≤ M) :
    gap D y - gap D x ≤ (y-x) + Real.sqrt ((2*M+D)*(y-x)) := by
  have hy : 0 ≤ y := hx.trans hxy
  have h0 : 0 ≤ x*(x+D) := mul_nonneg hx (by linarith)
  have h1 : x*(x+D) ≤ y*(y+D) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ x+y+D by linarith)]
  have h2 := sqrt_difference_le h0 h1
  have h3 : y*(y+D)-x*(x+D) ≤ (2*M+D)*(y-x) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 2*M-x-y by linarith)]
  have hs := Real.sqrt_le_sqrt h3
  unfold gap
  linarith

/-- No finite Lipschitz constant controls the inverse near unequal-radius containment. -/
theorem no_local_lipschitz {D η K : ℝ} (hD : 0 < D) (hη : 0 < η) (hK : 0 ≤ K) :
    ∃ x : ℝ, 0 < x ∧ x ≤ η ∧ K*x < gap D x := by
  let x := min η (D/(K+1)^2)
  have hp : 0 < (K+1)^2 := sq_pos_of_pos (by linarith)
  have hx : 0 < x := lt_min hη (div_pos hD hp)
  have hb : x ≤ η := min_le_left _ _
  have hd : x*(K+1)^2 ≤ D := (le_div_iff₀ hp).mp (min_le_right _ _)
  have hmul := mul_le_mul_of_nonneg_right hd hx.le
  have hpos := mul_pos (show 0 < 2*K+1 by linarith) (sq_pos_of_pos hx)
  have hgt : K*x < Real.sqrt (D*x) := by
    by_contra! h
    have hh := mul_nonneg (sub_nonneg.mpr h)
      (add_nonneg (mul_nonneg hK hx.le) (Real.sqrt_nonneg _))
    nlinarith only [hmul, hpos, hh, Real.sq_sqrt (mul_nonneg hD.le hx.le)]
  exact ⟨x,hx,hb,hgt.trans_le (gap_lower hD.le hx.le)⟩

end
end ShadowReconstruction

#print axioms ShadowReconstruction.pair_gap
#print axioms ShadowReconstruction.gap_zero
#print axioms ShadowReconstruction.gap_equal
#print axioms ShadowReconstruction.gap_lower
#print axioms ShadowReconstruction.gap_upper
#print axioms ShadowReconstruction.sqrt_difference_le
#print axioms ShadowReconstruction.gap_stability
#print axioms ShadowReconstruction.no_local_lipschitz
