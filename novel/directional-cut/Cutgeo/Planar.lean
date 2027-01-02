/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import Cutgeo.Directional

/-!
# The planar isotropic normalization

Direction `θ ∈ [0, π]` projects `(a, b)` to `cos θ · a + sin θ · b`.

* `integral_abs_cos`: `∫₀^π |cos| = 2`.
* `half_integral_proj`: `(1/2) ∫₀^π |⟨u_θ, v⟩| dθ = ‖v‖` (Cauchy's projection formula for a
  segment).
* `isotropic_cut`: integrating `directional_cut` over directions gives
  `∑ᵢ bᵢ · (1/2)∫₀^π W_θ(Sᵢ) dθ ≤ ∑ₑ cₑ ‖xₑ − yₑ‖` for every cut-feasible allocation.
* `half_integral_width_triangle`: for three points, `(1/2)∫₀^π W_θ` is half the
  perimeter (collinear triples included). With `triangle_feasible` this shows the
  isotropic inequality is an equality for the triangle.
-/

open Real intervalIntegral Finset

namespace Cutgeo.Planar

/-- Projection of a planar point onto direction `θ`. -/
noncomputable def proj (θ : ℝ) (v : ℝ × ℝ) : ℝ := cos θ * v.1 + sin θ * v.2

/-- Euclidean length. -/
noncomputable def len (v : ℝ × ℝ) : ℝ := √(v.1 ^ 2 + v.2 ^ 2)

lemma abs_cos_periodic : Function.Periodic (fun x => |cos x|) π := fun x => by
  simp [cos_add_pi]

theorem integral_abs_cos : ∫ x in (0 : ℝ)..π, |cos x| = 2 := by
  have hc : Continuous (fun x => |cos x|) := by fun_prop
  rw [← integral_add_adjacent_intervals (b := π / 2) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have h1 : ∫ x in (0 : ℝ)..π / 2, |cos x| = ∫ x in (0 : ℝ)..π / 2, cos x := by
    refine integral_congr (fun x hx => ?_)
    rw [Set.uIcc_of_le (by positivity)] at hx
    exact abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, pi_pos], hx.2⟩)
  have h2 : ∫ x in π / 2..π, |cos x| = ∫ x in π / 2..π, -cos x := by
    refine integral_congr (fun x hx => ?_)
    rw [Set.uIcc_of_le (by linarith [pi_pos])] at hx
    exact abs_of_nonpos (cos_nonpos_of_pi_div_two_le_of_le hx.1 (by linarith [hx.2, pi_pos]))
  rw [h1, h2, integral_neg, integral_cos, integral_cos]
  simp
  norm_num

/-- Cauchy's formula for a segment: `∫₀^π |⟨u_θ, v⟩| dθ = 2‖v‖`. -/
theorem integral_abs_proj (v : ℝ × ℝ) : ∫ θ in (0 : ℝ)..π, |proj θ v| = 2 * len v := by
  set z : ℂ := ⟨v.1, v.2⟩
  have hR : ‖z‖ = len v := by
    rw [Complex.norm_def, Complex.normSq_mk, len]
    ring_nf
  have hpt : ∀ θ, |proj θ v| = ‖z‖ * |cos (θ - z.arg)| := by
    intro θ
    have h1 : v.1 = ‖z‖ * cos z.arg := (Complex.norm_mul_cos_arg z).symm
    have h2 : v.2 = ‖z‖ * sin z.arg := (Complex.norm_mul_sin_arg z).symm
    rw [proj, h1, h2, cos_sub, ← abs_of_nonneg (norm_nonneg z), ← abs_mul,
      abs_of_nonneg (norm_nonneg z)]
    ring_nf
  simp_rw [hpt]
  rw [integral_const_mul, integral_comp_sub_right (fun x => |cos x|)]
  have hper := abs_cos_periodic.intervalIntegral_add_eq (-z.arg) 0
  rw [show (0 : ℝ) - z.arg = -z.arg by ring, show π - z.arg = -z.arg + π by ring, hper,
    zero_add, integral_abs_cos, hR]
  ring

theorem half_integral_proj (v : ℝ × ℝ) : (1 / 2) * ∫ θ in (0 : ℝ)..π, |proj θ v| = len v := by
  rw [integral_abs_proj]
  ring

lemma proj_sub (θ : ℝ) (x y : ℝ × ℝ) : proj θ x - proj θ y = proj θ (x - y) := by
  simp only [proj, Prod.fst_sub, Prod.snd_sub]
  ring

lemma continuous_proj (v : ℝ × ℝ) : Continuous (fun θ => proj θ v) := by
  unfold proj; fun_prop

lemma continuous_width {V : Type*} (x : V → ℝ × ℝ) (S : Finset V) :
    Continuous (fun θ => width (fun v => proj θ (x v)) S) := by
  unfold width
  by_cases h : S.Nonempty
  · simp only [h, ↓reduceDIte]
    exact (Continuous.finset_sup'_apply h (fun v _ => continuous_proj (x v))).sub
      (Continuous.finset_inf'_apply h (fun v _ => continuous_proj (x v)))
  · simp only [h, ↓reduceDIte]
    exact continuous_const

open scoped Classical in
/-- **Isotropic information–cut inequality.** Every cut-feasible allocation has Euclidean
cost at least `∑ᵢ bᵢ · (1/2)∫₀^π W_θ(Sᵢ) dθ`. -/
theorem isotropic_cut {V E I : Type*} [Finite V] [DecidableEq V] [Fintype E] [Fintype I]
    (x : V → ℝ × ℝ) (ends : E → V × V) (c : E → ℝ) (S : I → Finset V) (b : I → ℝ)
    (hfeas : ∀ A : Set V, demand S b A ≤ demand (fun e => {(ends e).1, (ends e).2}) c A) :
    ∑ i, b i * ((1 / 2) * ∫ θ in (0 : ℝ)..π, width (fun v => proj θ (x v)) (S i)) ≤
      ∑ e, c e * len (x (ends e).1 - x (ends e).2) := by
  have := Fintype.ofFinite V
  have hpt : ∀ θ, ∑ i, b i * width (fun v => proj θ (x v)) (S i) ≤
      ∑ e, c e * |proj θ (x (ends e).1 - x (ends e).2)| := by
    intro θ
    have h := directional_cut (fun v => proj θ (x v)) (fun e => {(ends e).1, (ends e).2})
      c S b (fun t _ => hfeas _)
    simpa only [width_pair, proj_sub] using h
  have hL : Continuous (fun θ => ∑ i, b i * width (fun v => proj θ (x v)) (S i)) :=
    continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_width x (S i)))
  have hR : Continuous (fun θ => ∑ e, c e * |proj θ (x (ends e).1 - x (ends e).2)|) :=
    continuous_finsetSum _ (fun e _ =>
      continuous_const.mul (continuous_proj (x (ends e).1 - x (ends e).2)).abs)
  have hint := integral_mono_on (le_of_lt pi_pos)
    (hL.intervalIntegrable (μ := MeasureTheory.volume) _ _)
    (hR.intervalIntegrable (μ := MeasureTheory.volume) _ _) (fun θ _ => hpt θ)
  have eL : ∫ θ in (0 : ℝ)..π, ∑ i, b i * width (fun v => proj θ (x v)) (S i) =
      ∑ i, b i * ∫ θ in (0 : ℝ)..π, width (fun v => proj θ (x v)) (S i) := by
    rw [integral_finsetSum (f := fun i θ => b i * width (fun v => proj θ (x v)) (S i))
      (fun i _ => (continuous_const.mul (continuous_width x (S i))).intervalIntegrable _ _)]
    exact sum_congr rfl (fun i _ => integral_const_mul _ _)
  have eR : ∫ θ in (0 : ℝ)..π, ∑ e, c e * |proj θ (x (ends e).1 - x (ends e).2)| =
      ∑ e, c e * (2 * len (x (ends e).1 - x (ends e).2)) := by
    rw [integral_finsetSum (f := fun e θ => c e * |proj θ (x (ends e).1 - x (ends e).2)|)
      (fun e _ => (continuous_const.mul
        (continuous_proj (x (ends e).1 - x (ends e).2)).abs).intervalIntegrable _ _)]
    exact sum_congr rfl (fun e _ => by rw [integral_const_mul, integral_abs_proj])
  rw [eL, eR] at hint
  have : ∑ i, b i * ((1 / 2) * ∫ θ in (0 : ℝ)..π, width (fun v => proj θ (x v)) (S i)) =
      (1 / 2) * ∑ i, b i * ∫ θ in (0 : ℝ)..π, width (fun v => proj θ (x v)) (S i) := by
    rw [mul_sum]; exact sum_congr rfl (fun i _ => by ring)
  rw [this]
  have : ∑ e, c e * len (x (ends e).1 - x (ends e).2) =
      (1 / 2) * ∑ e, c e * (2 * len (x (ends e).1 - x (ends e).2)) := by
    rw [mul_sum]; exact sum_congr rfl (fun e _ => by ring)
  rw [this]
  linarith

/-- **Triangle Cauchy formula.** For three points, `(1/2)∫₀^π W_θ` is half the perimeter. -/
theorem half_integral_width_triangle (x : Fin 3 → ℝ × ℝ) :
    (1 / 2) * ∫ θ in (0 : ℝ)..π, width (fun v => proj θ (x v)) univ =
      (1 / 2) * (len (x 0 - x 1) + len (x 1 - x 2) + len (x 0 - x 2)) := by
  simp_rw [triangle_tight, proj_sub]
  have hc : ∀ u : ℝ × ℝ, IntervalIntegrable (fun θ => |proj θ u|) MeasureTheory.volume 0 π :=
    fun u => (continuous_proj u).abs.intervalIntegrable _ _
  rw [integral_const_mul, integral_add ((hc _).add (hc _)) (hc _),
    integral_add (hc _) (hc _), integral_abs_proj, integral_abs_proj, integral_abs_proj]
  ring

end Cutgeo.Planar
