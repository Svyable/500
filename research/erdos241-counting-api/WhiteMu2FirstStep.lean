/-
Erdős #241 — White's `inf ‖f*f‖₂²` mechanism, first formalized step.

Label: THEOREM (variational setup + Cauchy–Schwarz floor + constant
upper bound, unconditional) + FALSIFIER (mass/support alone cannot
reach Green/White) + EXACT WALL (White's lower bound itself).

White 2024 (E. P. White, "An optimal L² autoconvolution inequality",
Canad. Math. Bull. 67 (2024) 108–121, published, NOT ours): for
`ℱ = {f : [-1/2,1/2] → ℝ≥0, ∫ f = 1}`,
`μ₂² := inf_{f ∈ ℱ} ‖f*f‖₂² ∈ [0.574636066, 0.574642912]`, improving
Green 2001 (`Acta Arith.` 100; `c = 4/7` in the landed ledger, see
`WhiteGammaCap.lean`: Green's `γ(p) ≤ 0.1434` provably cannot supply
the White certificate).  No White/Green constant is claimed here.

What is proved here, for the bounded-measurable subclass of White's
`ℱ` (functions `ℝ → ℝ`, integrable, nonnegative, supported in
`[-1/2,1/2]`, bounded, mass `1` — White's `ℱ` allows unbounded `f`;
equality of the two infima by truncation/approximation is part of the
wall, NOT proved):
* `autoconv` (Mathlib convolution) is nonnegative, supported in
  `[-1,1]`, bounded by the bound on `f`, and has mass `1`;
* energy `E(f) = ∫_{[-1,1]} (f*f)² ≥ 1/2` (Cauchy–Schwarz, via
  `∫ (g - 1/2)² ≥ 0`): the floor mass+support alone can give;
* constant `f₀ = 1_{[-1/2,1/2]}` is admissible, `f₀*f₀` is the tent
  `1 - |t|` on `[-1,1]`, `E(f₀) = 2/3`;
* hence the bounded-class infimum `mu2sqBounded ∈ [1/2, 2/3]`;
* FALSIFIER for the naive route: `1/2 < 4/7 < 0.574636066`, so the
  Cauchy–Schwarz floor cannot reach Green, let alone White; extra
  structure (White: Fourier-side convex program) is load-bearing.
  Checker (`check_white_mu2.py`, exact rationals) also falsifies
  "constant `f` is optimal": quadratic `f(x) = 7/12 + 5x²` on
  `[-1/2,1/2]` has `E = 14975/24948 ≈ 0.600249 < 2/3`
  (computational/exact-rational, not yet Lean-formalized).

EXACT WALL: lower bound `E(f) ≥ 0.574636066` (White), resp. `≥ 4/7`
(Green route via smoothing, landed separately), for every admissible
`f`; and identification of `mu2sqBounded` with White's `μ₂²`.
Next flip: formalize the quadratic upper bound `E(7/12+5x²) =
14975/24948` in Lean (piecewise-polynomial autoconvolution), or a
Fourier-positivity step `E(f) = ∫ |f̂|⁴` toward White's program.
-/
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Convolution

namespace White241Mu2

noncomputable section

/-- Bounded-measurable subclass of White's `ℱ`: integrable,
nonnegative, supported in `[-1/2, 1/2]`, bounded above, mass `1`. -/
def Admissible (f : ℝ → ℝ) : Prop :=
  Integrable f volume ∧ (∀ x, 0 ≤ f x) ∧
    (∀ x, x ∉ Icc (-1 / 2) (1 / 2) → f x = 0) ∧
    (∃ C, ∀ x, f x ≤ C) ∧ ∫ x, f x = 1

/-- Autoconvolution `f * f` (Mathlib convolution, Lebesgue measure). -/
def autoconv (f : ℝ → ℝ) : ℝ → ℝ :=
  f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f

/-- Energy `‖f*f‖₂²`, as the set integral over the support `[-1,1]`. -/
def energy (f : ℝ → ℝ) : ℝ :=
  ∫ t in Icc (-1) 1, (autoconv f t) ^ 2

/-- Infimum of the energy over the bounded admissible class.
NOT identified with White's `μ₂²` (see header: approximation wall). -/
def mu2sqBounded : ℝ :=
  sInf {E | ∃ f, Admissible f ∧ E = energy f}

theorem autoconv_apply (f : ℝ → ℝ) (t : ℝ) :
    autoconv f t = ∫ y, f y * f (t - y) := rfl

theorem autoconv_nonneg {f : ℝ → ℝ} (hf : Admissible f) (t : ℝ) :
    0 ≤ autoconv f t :=
  integral_nonneg fun y => mul_nonneg (hf.2.1 y) (hf.2.1 (t - y))

theorem autoconv_eq_zero_of_notMem {f : ℝ → ℝ} (hf : Admissible f)
    {t : ℝ} (ht : t ∉ Icc (-1) 1) : autoconv f t = 0 := by
  rw [autoconv_apply]
  apply integral_eq_zero_of_ae
  filter_upwards with y
  simp only [Pi.zero_apply]
  by_cases hy : y ∈ Icc (-1 / 2) (1 / 2)
  · have hty : t - y ∉ Icc (-1 / 2) (1 / 2) := by
      intro h
      apply ht
      constructor <;> linarith [hy.1, hy.2, h.1, h.2]
    rw [hf.2.2.1 (t - y) hty, mul_zero]
  · rw [hf.2.2.1 y hy, zero_mul]

/-- Endpoint vanishing: `f*f` vanishes at `±1` pointwise for bounded
admissible `f` (integrand is nonzero only at one point).  This is
what the Cauchy–Schwarz equality case `g ≡ 1/2` violates. -/
theorem autoconv_one_eq_zero {f : ℝ → ℝ} (hf : Admissible f) :
    autoconv f 1 = 0 := by
  rw [autoconv_apply]
  apply integral_eq_zero_of_ae
  have hne : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ 1 / 2 := by
    rw [ae_iff]; simp
  filter_upwards [hne] with y hy
  simp only [Pi.zero_apply]
  by_cases h1 : y ∈ Icc (-1 / 2) (1 / 2)
  · by_cases h2 : (1 - y) ∈ Icc (-1 / 2) (1 / 2)
    · exfalso; apply hy; linarith [h1.2, h2.2]
    · rw [hf.2.2.1 (1 - y) h2, mul_zero]
  · rw [hf.2.2.1 y h1, zero_mul]

theorem integral_autoconv {f : ℝ → ℝ} (hf : Admissible f) :
    ∫ t, autoconv f t = 1 := by
  have h := integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hf.1 hf.1
  rw [hf.2.2.2.2] at h
  simpa [autoconv] using h

theorem setIntegral_autoconv {f : ℝ → ℝ} (hf : Admissible f) :
    ∫ t in Icc (-1) 1, autoconv f t = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun t ht => autoconv_eq_zero_of_notMem hf ht)]
  exact integral_autoconv hf

theorem autoconv_le {f : ℝ → ℝ} (hf : Admissible f) {C : ℝ}
    (hC : ∀ x, f x ≤ C) (t : ℝ) : autoconv f t ≤ C := by
  rw [autoconv_apply]
  calc ∫ y, f y * f (t - y) ≤ ∫ y, f y * C :=
        integral_mono_of_nonneg
          (Eventually.of_forall fun y =>
            mul_nonneg (hf.2.1 y) (hf.2.1 (t - y)))
          (hf.1.mul_const C)
          (Eventually.of_forall fun y =>
            mul_le_mul_of_nonneg_left (hC (t - y)) (hf.2.1 y))
    _ = C := by rw [integral_mul_const, hf.2.2.2.2, one_mul]

theorem integrableOn_autoconv {f : ℝ → ℝ} (hf : Admissible f) :
    IntegrableOn (autoconv f) (Icc (-1) 1) volume := by
  obtain ⟨C, hC⟩ := hf.2.2.2.1
  have hC0 : 0 ≤ C := le_trans (hf.2.1 0) (hC 0)
  refine IntegrableOn.of_bound (by simp [Real.volume_Icc]) ?_ C ?_
  · exact (Integrable.integrable_convolution
      (ContinuousLinearMap.mul ℝ ℝ) hf.1 hf.1).restrict.aestronglyMeasurable
  · filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (autoconv_nonneg hf t)]
    exact autoconv_le hf hC t

theorem integrableOn_autoconv_sq {f : ℝ → ℝ} (hf : Admissible f) :
    IntegrableOn (fun t => (autoconv f t) ^ 2) (Icc (-1) 1) volume := by
  obtain ⟨C, hC⟩ := hf.2.2.2.1
  have hC0 : 0 ≤ C := le_trans (hf.2.1 0) (hC 0)
  refine IntegrableOn.of_bound (by simp [Real.volume_Icc]) ?_ (C ^ 2) ?_
  · have hmeas : AEStronglyMeasurable (autoconv f)
        (volume.restrict (Icc (-1) 1)) :=
      (Integrable.integrable_convolution
        (ContinuousLinearMap.mul ℝ ℝ) hf.1 hf.1).restrict.aestronglyMeasurable
    exact AEStronglyMeasurable.pow hmeas 2
  · filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (autoconv_nonneg hf t) (autoconv_le hf hC t) 2

/-- **Cauchy–Schwarz floor**: `E(f) ≥ 1/2` for every admissible `f`,
from mass `1` and support in `[-1,1]` alone (`∫ (g-1/2)² ≥ 0`). -/
theorem half_le_energy {f : ℝ → ℝ} (hf : Admissible f) :
    1 / 2 ≤ energy f := by
  have hg := integrableOn_autoconv hf
  have hg2 := integrableOn_autoconv_sq hf
  have hconst : IntegrableOn (fun _ : ℝ => (1 / 4 : ℝ)) (Icc (-1) 1) volume :=
    integrableOn_const (by simp [Real.volume_Icc])
  have hnonneg : 0 ≤ ∫ t in Icc (-1) 1, (autoconv f t - 1 / 2) ^ 2 :=
    setIntegral_nonneg measurableSet_Icc fun t _ => sq_nonneg _
  have hexpand : ∫ t in Icc (-1) 1, (autoconv f t - 1 / 2) ^ 2
      = energy f - 1 + 1 / 2 := by
    have h1 : ∫ t in Icc (-1) 1, (autoconv f t - 1 / 2) ^ 2
        = ∫ t in Icc (-1) 1, ((autoconv f t) ^ 2 - autoconv f t + 1 / 4) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t _
      ring
    have hadd := integral_add (hg2.sub hg) hconst
    have hsub := integral_sub hg2 hg
    rw [h1]
    simp only [Pi.sub_apply] at hadd hsub
    rw [hadd, hsub, setIntegral_autoconv hf]
    simp [energy, MeasureTheory.Measure.real, Real.volume_Icc]
    norm_num
  linarith

/-- Constant test function `f₀ = 1_{[-1/2,1/2]}` (White's `ℱ` member). -/
def constF : ℝ → ℝ := (Icc (-1 / 2) (1 / 2)).indicator 1

theorem admissible_constF : Admissible constF := by
  refine ⟨?_, ?_, ?_, ⟨1, ?_⟩, ?_⟩
  · rw [constF, integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (by simp [Real.volume_Icc])
  · intro x
    simp only [constF, Set.indicator_apply, Set.mem_Icc]
    split_ifs <;> norm_num
  · intro x hx
    rw [constF]
    exact Set.indicator_of_notMem hx _
  · intro x
    simp only [constF, Set.indicator_apply, Set.mem_Icc]
    split_ifs <;> norm_num
  · rw [constF, integral_indicator_one measurableSet_Icc]
    simp only [MeasureTheory.Measure.real, Real.volume_Icc]
    rw [ENNReal.toReal_ofReal (by norm_num)]
    norm_num

/-- Tent formula: `f₀*f₀ (t) = 1 - |t|` on `[-1,1]`. -/
theorem autoconv_constF {t : ℝ} (ht : t ∈ Icc (-1) 1) :
    autoconv constF t = 1 - |t| := by
  have hset : {y : ℝ | y ∈ Icc (-1 / 2) (1 / 2) ∧ t - y ∈ Icc (-1 / 2) (1 / 2)}
      = Icc (max (-1 / 2) (t - 1 / 2)) (min (1 / 2) (t + 1 / 2)) := by
    ext y
    simp only [mem_ofPred_eq, mem_Icc, max_le_iff, le_min_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨h1, by linarith⟩, h2, by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨h1, h3⟩, by linarith, by linarith⟩
  have hprod : (fun y => constF y * constF (t - y))
      = {y : ℝ | y ∈ Icc (-1 / 2) (1 / 2) ∧
          t - y ∈ Icc (-1 / 2) (1 / 2)}.indicator 1 := by
    funext y
    by_cases h1 : y ∈ Icc (-1 / 2) (1 / 2) <;>
      by_cases h2 : t - y ∈ Icc (-1 / 2) (1 / 2)
    · rw [constF, Set.indicator_of_mem h1, Set.indicator_of_mem h2,
        Set.indicator_of_mem (show y ∈ {y : ℝ | y ∈ Icc (-1 / 2) (1 / 2) ∧
          t - y ∈ Icc (-1 / 2) (1 / 2)} from ⟨h1, h2⟩)]
      simp
    · rw [constF, Set.indicator_of_notMem h2,
        Set.indicator_of_notMem (show y ∉ {y : ℝ | y ∈ Icc (-1 / 2) (1 / 2) ∧
          t - y ∈ Icc (-1 / 2) (1 / 2)} from fun h => h2 h.2)]
      simp
    · rw [constF, Set.indicator_of_notMem h1,
        Set.indicator_of_notMem (show y ∉ {y : ℝ | y ∈ Icc (-1 / 2) (1 / 2) ∧
          t - y ∈ Icc (-1 / 2) (1 / 2)} from fun h => h1 h.1)]
      simp
    · rw [constF, Set.indicator_of_notMem h1,
        Set.indicator_of_notMem (show y ∉ {y : ℝ | y ∈ Icc (-1 / 2) (1 / 2) ∧
          t - y ∈ Icc (-1 / 2) (1 / 2)} from fun h => h1 h.1)]
      simp
  rw [autoconv_apply, hprod, hset, integral_indicator_one measurableSet_Icc]
  have hle : max (-1 / 2 : ℝ) (t - 1 / 2) ≤ min (1 / 2) (t + 1 / 2) :=
    max_le (le_min (by norm_num) (by linarith [ht.1]))
      (le_min (by linarith [ht.2]) (by linarith))
  simp only [MeasureTheory.Measure.real, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]
  by_cases ht0 : 0 ≤ t
  · rw [abs_of_nonneg ht0]
    have hmax : max (-1 / 2 : ℝ) (t - 1 / 2) = t - 1 / 2 := by
      rw [max_eq_right]; linarith
    have hmin : min (1 / 2 : ℝ) (t + 1 / 2) = 1 / 2 := by
      rw [min_eq_left]; linarith
    rw [hmax, hmin]; ring
  · rw [abs_of_neg (lt_of_not_ge ht0)]
    have hmax : max (-1 / 2 : ℝ) (t - 1 / 2) = -1 / 2 := by
      rw [max_eq_left]; linarith
    have hmin : min (1 / 2 : ℝ) (t + 1 / 2) = t + 1 / 2 := by
      rw [min_eq_right]; linarith
    rw [hmax, hmin]; ring

theorem energy_constF : energy constF = 2 / 3 := by
  have h1 : energy constF = ∫ t in Icc (-1) 1, (1 - |t|) ^ 2 := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    show (autoconv constF t) ^ 2 = (1 - |t|) ^ 2
    rw [autoconv_constF ht]
  rw [h1, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hsplit : (∫ t in (-1 : ℝ)..1, (1 - |t|) ^ 2)
      = (∫ t in (-1 : ℝ)..0, (1 + t) ^ 2) + ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((by fun_prop : Continuous fun t : ℝ => (1 - |t|) ^ 2).intervalIntegrable (-1) 0)
      ((by fun_prop : Continuous fun t : ℝ => (1 - |t|) ^ 2).intervalIntegrable 0 1)]
    congr 1
    · apply intervalIntegral.integral_congr
      intro t ht
      have ht0 : t ≤ 0 := by
        rw [Set.uIcc_of_le (by norm_num)] at ht
        exact ht.2
      show (1 - |t|) ^ 2 = (1 + t) ^ 2
      rw [abs_of_nonpos ht0]; ring
    · apply intervalIntegral.integral_congr
      intro t ht
      have ht0 : 0 ≤ t := by
        rw [Set.uIcc_of_le (by norm_num)] at ht
        exact ht.1
      show (1 - |t|) ^ 2 = (1 - t) ^ 2
      rw [abs_of_nonneg ht0]
  rw [hsplit]
  have hcont : ∀ g : ℝ → ℝ, Continuous g → ∀ a b : ℝ,
      IntervalIntegrable g volume a b :=
    fun g hg a b => hg.intervalIntegrable a b
  have hexp1 : (∫ t in (-1 : ℝ)..0, (1 + t) ^ 2)
      = ∫ t in (-1 : ℝ)..0, (1 + 2 * t + t ^ 2) :=
    intervalIntegral.integral_congr fun t _ => by ring
  have hexp2 : (∫ t in (0 : ℝ)..1, (1 - t) ^ 2)
      = ∫ t in (0 : ℝ)..1, (1 - 2 * t + t ^ 2) :=
    intervalIntegral.integral_congr fun t _ => by ring
  rw [hexp1, hexp2,
    intervalIntegral.integral_add
      (hcont _ (by fun_prop) _ _) (hcont _ (by fun_prop) _ _),
    intervalIntegral.integral_add
      (hcont _ (by fun_prop) _ _) (hcont _ (by fun_prop) _ _),
    intervalIntegral.integral_add
      (hcont _ (by fun_prop) _ _) (hcont _ (by fun_prop) _ _),
    intervalIntegral.integral_sub
      (hcont _ (by fun_prop) _ _) (hcont _ (by fun_prop) _ _)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  norm_num [integral_pow, integral_id, intervalIntegral.integral_const]

/-- Bounded-class infimum bracket: `1/2 ≤ mu2sqBounded ≤ 2/3`.
White's `μ₂² ≈ 0.57464` (published) lies strictly inside; closing
either side to White's value is the wall, not claimed. -/
theorem mu2sqBounded_mem : 1 / 2 ≤ mu2sqBounded ∧ mu2sqBounded ≤ 2 / 3 := by
  constructor
  · apply le_csInf
    · exact ⟨energy constF, constF, admissible_constF, rfl⟩
    · rintro E ⟨f, hf, rfl⟩
      exact half_le_energy hf
  · have h := csInf_le (s := {E | ∃ f, Admissible f ∧ E = energy f})
      ⟨1 / 2, by rintro E ⟨f, hf, rfl⟩; exact half_le_energy hf⟩
      ⟨constF, admissible_constF, rfl⟩
    rwa [energy_constF] at h

/-- **FALSIFIER (naive route)**: the Cauchy–Schwarz floor `1/2` is
strictly below Green's `4/7` and White's `0.574636066` (published,
not ours), with exact gap `4/7 - 1/2 = 1/14`.  Mass+support alone
cannot reach either constant; White's extra structure is essential. -/
theorem cs_floor_below_green_white :
    (1 / 2 : ℝ) < 4 / 7 ∧ (4 / 7 : ℝ) < 0.574636066 ∧
      (4 / 7 : ℝ) - 1 / 2 = 1 / 14 ∧ (0.574636066 : ℝ) < 2 / 3 := by
  norm_num

end

#print axioms White241Mu2.half_le_energy
#print axioms White241Mu2.energy_constF
#print axioms White241Mu2.mu2sqBounded_mem
#print axioms White241Mu2.cs_floor_below_green_white
#print axioms White241Mu2.autoconv_one_eq_zero

end White241Mu2
