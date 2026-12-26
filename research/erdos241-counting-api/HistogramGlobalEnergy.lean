import HistogramInterpolation
import HistogramMeshEnergy

open MeasureTheory Set
open scoped BigOperators

namespace B3Histogram

noncomputable section

/-- A finite sum of integer-centred, unit-width triangle hats. -/
def hatSum {ι : Type*} [Fintype ι] (loc : ι → ℤ) (weight : ι → ℝ) (x : ℝ) : ℝ :=
  ∑ i, weight i * max 0 (1 - |x-(loc i:ℝ)|)

theorem continuous_hatSum {ι : Type*} [Fintype ι] (loc : ι → ℤ) (weight : ι → ℝ) :
    Continuous (hatSum loc weight) := by
  unfold hatSum
  fun_prop

/-- Exact integration on one grid cell by translation, not quadrature. -/
theorem hat_cell_energy {ι : Type*} [Fintype ι] (loc : ι → ℤ)
    (weight : ι → ℝ) (i : ℕ) :
    (∫ x in (i:ℝ)..(i:ℝ)+1, (hatSum loc weight x)^2) =
      ((knot loc weight (i:ℤ))^2 +
        knot loc weight (i:ℤ)*knot loc weight ((i:ℤ)+1) +
        (knot loc weight ((i:ℤ)+1))^2)/3 := by
  have hshift := intervalIntegral.integral_comp_add_right
    (f := fun x => (hatSum loc weight x)^2) (a := (0:ℝ)) (b := (1:ℝ)) (i:ℝ)
  rw [zero_add, add_comm (1:ℝ) (i:ℝ)] at hshift
  rw [← hshift]
  calc
    _ = ∫ θ in (0:ℝ)..1, ((1-θ)*knot loc weight (i:ℤ) +
        θ*knot loc weight ((i:ℤ)+1))^2 := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      have hθ' : θ ∈ Icc (0:ℝ) 1 := by
        simpa only [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using hθ
      have h := sum_hats_interpolation loc weight (i:ℤ) θ hθ'.1 hθ'.2
      dsimp only
      rw [add_comm θ (i:ℝ), hatSum]
      exact congrArg (fun x : ℝ => x^2) (by simpa only [Int.cast_natCast] using h)
    _ = _ := linear_segment_energy _ _

/-- Finite interval addition over consecutive mesh cells. -/
theorem hat_grid_energy {ι : Type*} [Fintype ι] (loc : ι → ℤ)
    (weight : ι → ℝ) (n : ℕ) :
    (∫ x in (0:ℝ)..(n:ℝ), (hatSum loc weight x)^2) =
      ∑ i ∈ Finset.range n, ((knot loc weight (i:ℤ))^2 +
        knot loc weight (i:ℤ)*knot loc weight ((i:ℤ)+1) +
        (knot loc weight ((i:ℤ)+1))^2)/3 := by
  have hc : Continuous (fun x => (hatSum loc weight x)^2) :=
    (continuous_hatSum loc weight).pow 2
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, Finset.sum_range_succ, ← ih, ← hat_cell_energy]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 n) (hc.intervalIntegrable n ((n:ℝ)+1))).symm

/-- The global energy of any finitely supported weighted integer hat sum
equals its discrete knot energy minus the exact derivative correction. -/
theorem global_hat_energy {ι : Type*} [Fintype ι] (loc : ι → ℤ)
    (weight : ι → ℝ) (L : ℕ)
    (hloc : ∀ i, 0 < loc i ∧ loc i < (L:ℤ)+1) :
    (∫ x, (hatSum loc weight x)^2) =
      (∑ i ∈ Finset.range L, (knot loc weight ((i+1:ℕ):ℤ))^2) -
        (∑ i ∈ Finset.range (L+1),
          (knot loc weight ((i+1:ℕ):ℤ)-knot loc weight (i:ℤ))^2)/6 := by
  let b : ℕ → ℝ := fun i => knot loc weight (i:ℤ)
  have h₀ : b 0 = 0 := by
    unfold b knot
    apply Finset.sum_eq_zero
    intro i _
    simp [ne_of_gt (hloc i).1]
  have hL : b (L+1) = 0 := by
    unfold b knot
    apply Finset.sum_eq_zero
    intro i _
    simp [ne_of_lt (hloc i).2]
  have hsupp : ∀ x : ℝ, x ∉ Ioc (0:ℝ) ((L:ℝ)+1) →
      (hatSum loc weight x)^2 = 0 := by
    intro x hx
    have hx' : x ≤ 0 ∨ (L:ℝ)+1 < x := by
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
      exact hx
    unfold hatSum
    have hz : (∑ i, weight i * max 0 (1 - |x-(loc i:ℝ)|)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hlo : (1:ℝ) ≤ (loc i:ℝ) := by
        exact_mod_cast (show (1:ℤ) ≤ loc i by have := (hloc i).1; omega)
      have hhi : (loc i:ℝ) ≤ (L:ℝ) := by
        exact_mod_cast (show loc i ≤ (L:ℤ) by have := (hloc i).2; omega)
      rcases hx' with h | h
      · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith), mul_zero]
      · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith), mul_zero]
    rw [hz]
    norm_num
  have heq : (Ioc (0:ℝ) ((L:ℝ)+1)).indicator (fun x => (hatSum loc weight x)^2) =
      fun x => (hatSum loc weight x)^2 := by
    funext x
    by_cases hx : x ∈ Ioc (0:ℝ) ((L:ℝ)+1)
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem hx, hsupp x hx]
  calc
    _ = ∫ x in (0:ℝ)..(L:ℝ)+1, (hatSum loc weight x)^2 := by
      rw [intervalIntegral.integral_of_le (by positivity), ← integral_indicator measurableSet_Ioc, heq]
    _ = ∫ x in (0:ℝ)..((L+1:ℕ):ℝ), (hatSum loc weight x)^2 := by
      rw [Nat.cast_add, Nat.cast_one]
    _ = ∑ i ∈ Finset.range (L+1), (b i^2+b i*b (i+1)+b (i+1)^2)/3 := by
      simpa only [b, Nat.cast_add, Nat.cast_one] using hat_grid_energy loc weight (L+1)
    _ = _ := finite_segment_correction L b h₀ hL

/-- Locations and weights of the pair convolution of integer cells. -/
def pairLoc {ι : Type*} (a : ι → ℤ) (p : ι × ι) : ℤ := a p.1 + a p.2 + 1

def pairWeight {ι : Type*} (H : ι → ℝ) (p : ι × ι) : ℝ := H p.1 * H p.2

/-- Complete unit-grid histogram energy identity, now with the actual
convolution, not an assumed piecewise-linear function. -/
theorem unit_histogram_energy {ι : Type*} [Fintype ι] (a : ι → ℤ)
    (H : ι → ℝ) (L : ℕ)
    (hloc : ∀ p, 0 < pairLoc a p ∧ pairLoc a p < (L:ℤ)+1) :
    (∫ x, (∫ y, histogram (fun i => (a i:ℝ)) H 1 y *
        histogram (fun i => (a i:ℝ)) H 1 (x-y))^2) =
      (∑ i ∈ Finset.range L, (knot (pairLoc a) (pairWeight H) ((i+1:ℕ):ℤ))^2) -
        (∑ i ∈ Finset.range (L+1),
          (knot (pairLoc a) (pairWeight H) ((i+1:ℕ):ℤ)-
            knot (pairLoc a) (pairWeight H) (i:ℤ))^2)/6 := by
  have heq : (fun x => (∫ y, histogram (fun i => (a i:ℝ)) H 1 y *
      histogram (fun i => (a i:ℝ)) H 1 (x-y))^2) =
      fun x => (hatSum (pairLoc a) (pairWeight H) x)^2 := by
    funext x
    rw [histogram_autoconv, hatSum, Fintype.sum_prod_type]
    simp only [pairLoc, pairWeight, Int.cast_add, Int.cast_one]
  rw [heq]
  exact global_hat_energy _ _ _ hloc

end
end B3Histogram

#print axioms B3Histogram.hat_cell_energy
#print axioms B3Histogram.hat_grid_energy
#print axioms B3Histogram.global_hat_energy

#print axioms B3Histogram.unit_histogram_energy
