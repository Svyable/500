/-
Erdős #241 — White's `inf ‖f*f‖₂²`, quartic upper-bound improvement.

Label: THEOREM (upper-bound improvement for the bounded admissible
class of `WhiteMu2FirstStep.lean`, unconditional) + EXACT WALL
(White's lower bound / identification with White's `μ₂²`).

#430 (`WhiteMu2FirstStep`) proved, for the bounded-measurable subclass
of White's `ℱ = {f : [-1/2,1/2] → ℝ≥0, ∫ f = 1}` (integrable,
nonnegative, supported in `[-1/2,1/2]`, bounded, mass `1`), that the
energy `E(f) = ∫_{[-1,1]} (f*f)²` has infimum
`mu2sqBounded ∈ [1/2, 2/3]`, the upper end from the constant test
function (tent autoconvolution).  Its checker noted the quadratic
`7/12 + 5x²` has `E = 14975/24948 ≈ 0.600249` (computational only).

Here the quartic test function
  `f(x) = 3/4 - (9/2)x² + 50x⁴` on `[-1/2,1/2]`, `0` outside,
(found by numeric optimization over even polynomials — quadratic
optimum `≈ 0.59977`, quartic optimum `≈ 0.58608` — then rounded to
clean rationals) is formalized end-to-end:
* `f` is admissible in exactly #430's class: mass `1`,
  `f(x) = 50(x² - 9/200)² + 519/800 ≥ 519/800 > 0` on the support,
  `f(±1/2) = 11/4`, bounded by `31/8`;
* `f*f (t) = gPoly t` on `[0,1]` and `gPoly (-t)` on `[-1,0]`, where
  `gPoly t = 6407/5040 - 121/16 t + 216/7 t² - 1421/24 t³ + 50 t⁴
             - 627/40 t⁵ + 30/7 t⁷ - 250/63 t⁹`
  (degree 9; `t⁶`, `t⁸` coefficients are exactly `0`);
* `E(f) = 3821180009/6518191680 ≈ 0.5862331451`, exact rational,
  hence `mu2sqBounded ≤ 3821180009/6518191680 < 3/5 < 2/3`:
  the #430 bracket `[1/2, 2/3]` improves to
  `[1/2, 3821180009/6518191680]`.
Direction check (no undershoot): White 2024 (published, NOT ours)
`μ₂² ∈ [0.574636066, 0.574642912]`, and
`1/2 < 4/7 < 0.574636066 < E(f) < 3/5 < 2/3`; `E(f)` also beats the
best quadratic candidate `11/20 + (27/5)x²` (`E = 1731833/2887500
≈ 0.599769`) and #430's quadratic (`14975/24948 ≈ 0.600249`).
Checker: `check_white_mu2_upper.py` (exact rationals, two routes).

EXACT WALL (unchanged): lower bound `E(f) ≥ 0.574636066` (White),
resp. `≥ 4/7` (Green route), for every admissible `f`; identification
of `mu2sqBounded` with White's `μ₂²` (unbounded `f` approximation);
and the remaining upper gap `E(f) - 0.574642912 ≈ 0.01159`
(sextic optimum `≈ 0.58110` computationally, not formalized).
No White/Green constant closure is claimed.
-/
import WhiteMu2FirstStep

open MeasureTheory Set Filter

namespace White241Mu2Upper

open White241Mu2

noncomputable section

/-- Termwise integral of a finite monomial sum over an interval. -/
theorem integral_sum_monomial (c : ℕ → ℝ) :
    ∀ (n : ℕ) (a b : ℝ),
      (∫ y in a..b, ∑ i ∈ Finset.range n, c i * y ^ i)
        = ∑ i ∈ Finset.range n,
            c i * ((b ^ (i + 1) - a ^ (i + 1)) / ((i : ℝ) + 1))
  | 0, a, b => by simp
  | n + 1, a, b => by
      have h1 : (∫ y in a..b, ∑ i ∈ Finset.range (n + 1), c i * y ^ i)
          = ∫ y in a..b, ((∑ i ∈ Finset.range n, c i * y ^ i) + c n * y ^ n) :=
        intervalIntegral.integral_congr fun y _ =>
          Finset.sum_range_succ (fun i => c i * y ^ i) n
      have hsum : IntervalIntegrable
          (fun y => ∑ i ∈ Finset.range n, c i * y ^ i) volume a b :=
        (by fun_prop :
          Continuous fun y => ∑ i ∈ Finset.range n, c i * y ^ i).intervalIntegrable a b
      have hlast : IntervalIntegrable (fun y => c n * y ^ n) volume a b :=
        (continuous_const.mul (continuous_pow n)).intervalIntegrable a b
      calc (∫ y in a..b, ∑ i ∈ Finset.range (n + 1), c i * y ^ i)
          = ∫ y in a..b, ((∑ i ∈ Finset.range n, c i * y ^ i) + c n * y ^ n) :=
            h1
        _ = (∫ y in a..b, ∑ i ∈ Finset.range n, c i * y ^ i)
            + ∫ y in a..b, c n * y ^ n :=
            intervalIntegral.integral_add hsum hlast
        _ = ∑ i ∈ Finset.range (n + 1),
              c i * ((b ^ (i + 1) - a ^ (i + 1)) / ((i : ℝ) + 1)) := by
            rw [integral_sum_monomial c n a b,
              intervalIntegral.integral_const_mul, integral_pow,
              Finset.sum_range_succ]

/-- Quartic test function `3/4 - (9/2)x² + 50x⁴` on `[-1/2,1/2]`. -/
def quarticF : ℝ → ℝ :=
  (Icc (-1 / 2) (1 / 2)).indicator fun x => 3 / 4 - 9 / 2 * x ^ 2 + 50 * x ^ 4

/-- Autoconvolution profile of `quarticF` on `[0,1]` (degree 9). -/
def gPoly (t : ℝ) : ℝ :=
  6407 / 5040 - 121 / 16 * t + 216 / 7 * t ^ 2 - 1421 / 24 * t ^ 3
    + 50 * t ^ 4 - 627 / 40 * t ^ 5 + 30 / 7 * t ^ 7 - 250 / 63 * t ^ 9

/-- Coefficients of `quarticF`'s polynomial part, by power. -/
def coeffF : ℕ → ℝ
  | 0 => 3 / 4
  | 1 => 0
  | 2 => -9 / 2
  | 3 => 0
  | 4 => 50
  | _ => 0

theorem admissible_quarticF : Admissible quarticF := by
  refine ⟨?_, ?_, ?_, ⟨31 / 8, ?_⟩, ?_⟩
  · rw [quarticF, integrable_indicator_iff measurableSet_Icc]
    exact (by fun_prop :
      Continuous fun x : ℝ => 3 / 4 - 9 / 2 * x ^ 2 + 50 * x ^ 4).continuousOn.integrableOn_Icc
  · intro x
    by_cases hx : x ∈ Icc (-1 / 2) (1 / 2)
    · rw [quarticF, Set.indicator_of_mem hx]
      show (0 : ℝ) ≤ 3 / 4 - 9 / 2 * x ^ 2 + 50 * x ^ 4
      nlinarith [sq_nonneg (x ^ 2 - 9 / 200)]
    · rw [quarticF, Set.indicator_of_notMem hx]
  · intro x hx
    rw [quarticF]
    exact Set.indicator_of_notMem hx _
  · intro x
    by_cases hx : x ∈ Icc (-1 / 2) (1 / 2)
    · rw [quarticF, Set.indicator_of_mem hx]
      show 3 / 4 - 9 / 2 * x ^ 2 + 50 * x ^ 4 ≤ 31 / 8
      have hx2 : x ^ 2 ≤ 1 / 4 := by
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 / 2 - x by linarith [hx.2])
          (show (0 : ℝ) ≤ 1 / 2 + x by linarith [hx.1])]
      have hx4 : x ^ 4 ≤ 1 / 16 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hx2)
          (show (0 : ℝ) ≤ x ^ 2 + 1 / 4 by positivity), sq_nonneg x]
      nlinarith [sq_nonneg x]
    · rw [quarticF, Set.indicator_of_notMem hx]
      norm_num
  · rw [quarticF, integral_indicator measurableSet_Icc,
      integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
    show (∫ x in (-1 / 2 : ℝ)..(1 / 2), (3 / 4 - 9 / 2 * x ^ 2 + 50 * x ^ 4)) = 1
    have hexp : (∫ x in (-1 / 2 : ℝ)..(1 / 2), (3 / 4 - 9 / 2 * x ^ 2 + 50 * x ^ 4))
        = ∫ x in (-1 / 2 : ℝ)..(1 / 2),
            ∑ i ∈ Finset.range 5, coeffF i * x ^ i := by
      apply intervalIntegral.integral_congr
      intro x _
      simp only [coeffF, Finset.sum_range_succ]
      ring
    rw [hexp, integral_sum_monomial]
    simp only [coeffF, Finset.sum_range_succ]
    norm_num

/-- Expansion coefficients of `f(y) f(t-y)` as a polynomial in `y`:
`f(y) f(t-y) = ∑ i ∈ range 9, coeffA t i * y ^ i` (checker-verified). -/
def coeffA (t : ℝ) : ℕ → ℝ
  | 0 => 9 / 16 - 27 / 8 * t ^ 2 + 75 / 2 * t ^ 4
  | 1 => 27 / 4 * t - 150 * t ^ 3
  | 2 => -27 / 4 + 981 / 4 * t ^ 2 - 225 * t ^ 4
  | 3 => -381 / 2 * t + 900 * t ^ 3
  | 4 => 381 / 4 - 1575 * t ^ 2 + 2500 * t ^ 4
  | 5 => 1350 * t - 10000 * t ^ 3
  | 6 => -450 + 15000 * t ^ 2
  | 7 => -10000 * t
  | 8 => 2500
  | _ => 0

/-- Autoconvolution formula on `[0,1]`: `f*f (t) = gPoly t`. -/
theorem autoconv_quarticF_nonneg {t : ℝ} (ht : t ∈ Icc 0 1) :
    autoconv quarticF t = gPoly t := by
  have hcompl : ∀ y : ℝ, y ∉ Icc (t - 1 / 2) (1 / 2) →
      quarticF y * quarticF (t - y) = 0 := by
    intro y hy
    rw [mem_Icc, not_and_or] at hy
    rcases hy with hy | hy
    · -- y < t - 1/2, so t - y > 1/2
      have h1 : t - y ∉ Icc (-1 / 2) (1 / 2) := by
        intro h
        have hy' := not_le.mp hy
        linarith [h.2]
      rw [quarticF, Set.indicator_of_notMem h1, mul_zero]
    · -- y > 1/2
      have h1 : y ∉ Icc (-1 / 2) (1 / 2) := by
        intro h
        have hy' := not_le.mp hy
        linarith [h.2]
      rw [quarticF, Set.indicator_of_notMem h1, zero_mul]
  rw [autoconv_apply,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  have hcongr : (∫ y in Icc (t - 1 / 2) (1 / 2), quarticF y * quarticF (t - y))
      = ∫ y in Icc (t - 1 / 2) (1 / 2),
          (3 / 4 - 9 / 2 * y ^ 2 + 50 * y ^ 4)
            * (3 / 4 - 9 / 2 * (t - y) ^ 2 + 50 * (t - y) ^ 4) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro y hy
    have hy1 : y ∈ Icc (-1 / 2) (1 / 2) := ⟨by linarith [ht.1, hy.1], hy.2⟩
    have hy2 : t - y ∈ Icc (-1 / 2) (1 / 2) :=
      ⟨by linarith [ht.1, hy.2], by linarith [hy.1]⟩
    show quarticF y * quarticF (t - y)
        = (3 / 4 - 9 / 2 * y ^ 2 + 50 * y ^ 4)
          * (3 / 4 - 9 / 2 * (t - y) ^ 2 + 50 * (t - y) ^ 4)
    rw [quarticF, Set.indicator_of_mem hy1, Set.indicator_of_mem hy2]
  rw [hcongr, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [ht.2] : t - 1 / 2 ≤ 1 / 2)]
  have hexp : (∫ y in (t - 1 / 2)..(1 / 2),
        (3 / 4 - 9 / 2 * y ^ 2 + 50 * y ^ 4)
          * (3 / 4 - 9 / 2 * (t - y) ^ 2 + 50 * (t - y) ^ 4))
      = ∫ y in (t - 1 / 2)..(1 / 2),
          ∑ i ∈ Finset.range 9, coeffA t i * y ^ i := by
    apply intervalIntegral.integral_congr
    intro y _
    simp only [coeffA, Finset.sum_range_succ]
    ring
  rw [hexp, integral_sum_monomial]
  simp only [coeffA, Finset.sum_range_succ]
  unfold gPoly
  ring

/-- Autoconvolution formula on `[-1,0]`: `f*f (t) = gPoly (-t)`. -/
theorem autoconv_quarticF_nonpos {t : ℝ} (ht : t ∈ Icc (-1) 0) :
    autoconv quarticF t = gPoly (-t) := by
  have hcompl : ∀ y : ℝ, y ∉ Icc (-1 / 2) (t + 1 / 2) →
      quarticF y * quarticF (t - y) = 0 := by
    intro y hy
    rw [mem_Icc, not_and_or] at hy
    rcases hy with hy | hy
    · -- y < -1/2
      have h1 : y ∉ Icc (-1 / 2) (1 / 2) := by
        intro h
        have hy' := not_le.mp hy
        linarith [h.1]
      rw [quarticF, Set.indicator_of_notMem h1, zero_mul]
    · -- y > t + 1/2, so t - y < -1/2
      have h1 : t - y ∉ Icc (-1 / 2) (1 / 2) := by
        intro h
        have hy' := not_le.mp hy
        linarith [h.1]
      rw [quarticF, Set.indicator_of_notMem h1, mul_zero]
  rw [autoconv_apply,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  have hcongr : (∫ y in Icc (-1 / 2) (t + 1 / 2), quarticF y * quarticF (t - y))
      = ∫ y in Icc (-1 / 2) (t + 1 / 2),
          (3 / 4 - 9 / 2 * y ^ 2 + 50 * y ^ 4)
            * (3 / 4 - 9 / 2 * (t - y) ^ 2 + 50 * (t - y) ^ 4) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro y hy
    have hy1 : y ∈ Icc (-1 / 2) (1 / 2) := ⟨hy.1, by linarith [ht.2, hy.2]⟩
    have hy2 : t - y ∈ Icc (-1 / 2) (1 / 2) :=
      ⟨by linarith [hy.2], by linarith [ht.2, hy.1]⟩
    show quarticF y * quarticF (t - y)
        = (3 / 4 - 9 / 2 * y ^ 2 + 50 * y ^ 4)
          * (3 / 4 - 9 / 2 * (t - y) ^ 2 + 50 * (t - y) ^ 4)
    rw [quarticF, Set.indicator_of_mem hy1, Set.indicator_of_mem hy2]
  rw [hcongr, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [ht.1] : (-1 / 2 : ℝ) ≤ t + 1 / 2)]
  have hexp : (∫ y in (-1 / 2)..(t + 1 / 2),
        (3 / 4 - 9 / 2 * y ^ 2 + 50 * y ^ 4)
          * (3 / 4 - 9 / 2 * (t - y) ^ 2 + 50 * (t - y) ^ 4))
      = ∫ y in (-1 / 2)..(t + 1 / 2),
          ∑ i ∈ Finset.range 9, coeffA t i * y ^ i := by
    apply intervalIntegral.integral_congr
    intro y _
    simp only [coeffA, Finset.sum_range_succ]
    ring
  rw [hexp, integral_sum_monomial]
  simp only [coeffA, Finset.sum_range_succ]
  unfold gPoly
  ring

/-- Coefficients of `(gPoly t)^2`, by power of `t`. -/
def coeffG2 : ℕ → ℝ
  | 0 => 41049649/25401600
  | 1 => -775247/40320
  | 2 => 8507621/62720
  | 3 => -37331227/60480
  | 4 => 55737103/28224
  | 5 => -149523463/33600
  | 6 => 2150954/315
  | 7 => -20219287/2940
  | 8 => 4806323/1120
  | 9 => -20846765/15876
  | 10 => -20338873/100800
  | 11 => 9000/49
  | 12 => 63419/189
  | 13 => -25000/63
  | 14 => 41975/294
  | 15 => 0
  | 16 => -5000/147
  | 17 => 0
  | 18 => 62500/3969
  | _ => 0

/-- Coefficients of `(gPoly (-t))^2`, by power of `t`. -/
def coeffG2Neg : ℕ → ℝ
  | 0 => 41049649/25401600
  | 1 => 775247/40320
  | 2 => 8507621/62720
  | 3 => 37331227/60480
  | 4 => 55737103/28224
  | 5 => 149523463/33600
  | 6 => 2150954/315
  | 7 => 20219287/2940
  | 8 => 4806323/1120
  | 9 => 20846765/15876
  | 10 => -20338873/100800
  | 11 => -9000/49
  | 12 => 63419/189
  | 13 => 25000/63
  | 14 => 41975/294
  | 15 => 0
  | 16 => -5000/147
  | 17 => 0
  | 18 => 62500/3969
  | _ => 0

/-- Exact energy of the quartic test function. -/
theorem energy_quarticF : energy quarticF = 3821180009 / 6518191680 := by
  have hIntNeg : IntervalIntegrable (fun t => (autoconv quarticF t) ^ 2)
      volume (-1) 0 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
      ((integrableOn_autoconv_sq admissible_quarticF).mono_set
        (Icc_subset_Icc (by norm_num) (by norm_num)))
  have hIntPos : IntervalIntegrable (fun t => (autoconv quarticF t) ^ 2)
      volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
      ((integrableOn_autoconv_sq admissible_quarticF).mono_set
        (Icc_subset_Icc (by norm_num) (by norm_num)))
  have hsplit : energy quarticF
      = (∫ t in (-1 : ℝ)..0, (autoconv quarticF t) ^ 2)
        + ∫ t in (0 : ℝ)..1, (autoconv quarticF t) ^ 2 := by
    rw [energy, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← intervalIntegral.integral_add_adjacent_intervals hIntNeg hIntPos]
  have hpos : (∫ t in (0 : ℝ)..1, (autoconv quarticF t) ^ 2)
      = 3821180009 / 13036383360 := by
    have hcongr : (∫ t in (0 : ℝ)..1, (autoconv quarticF t) ^ 2)
        = ∫ t in (0 : ℝ)..1, (gPoly t) ^ 2 := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (by norm_num)] at ht
      show (autoconv quarticF t) ^ 2 = (gPoly t) ^ 2
      rw [autoconv_quarticF_nonneg ht]
    rw [hcongr]
    have hexp : (∫ t in (0 : ℝ)..1, (gPoly t) ^ 2)
        = ∫ t in (0 : ℝ)..1,
            ∑ i ∈ Finset.range 19, coeffG2 i * t ^ i := by
      apply intervalIntegral.integral_congr
      intro t _
      simp only [coeffG2, Finset.sum_range_succ]
      unfold gPoly
      ring
    rw [hexp, integral_sum_monomial]
    simp only [coeffG2, Finset.sum_range_succ]
    norm_num
  have hneg : (∫ t in (-1 : ℝ)..0, (autoconv quarticF t) ^ 2)
      = 3821180009 / 13036383360 := by
    have hcongr : (∫ t in (-1 : ℝ)..0, (autoconv quarticF t) ^ 2)
        = ∫ t in (-1 : ℝ)..0, (gPoly (-t)) ^ 2 := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (by norm_num)] at ht
      show (autoconv quarticF t) ^ 2 = (gPoly (-t)) ^ 2
      rw [autoconv_quarticF_nonpos ht]
    rw [hcongr]
    have hexp : (∫ t in (-1 : ℝ)..0, (gPoly (-t)) ^ 2)
        = ∫ t in (-1 : ℝ)..0,
            ∑ i ∈ Finset.range 19, coeffG2Neg i * t ^ i := by
      apply intervalIntegral.integral_congr
      intro t _
      simp only [coeffG2Neg, Finset.sum_range_succ]
      unfold gPoly
      ring
    rw [hexp, integral_sum_monomial]
    simp only [coeffG2Neg, Finset.sum_range_succ]
    norm_num
  rw [hsplit, hneg, hpos]
  norm_num

/-- **THEOREM (upper-bound improvement)**: the bounded-class infimum
satisfies `1/2 ≤ mu2sqBounded ≤ 3821180009/6518191680 < 3/5`,
improving #430's `[1/2, 2/3]` bracket.  The lower end is #430's
Cauchy–Schwarz floor; closing it toward White's `0.574636066`
(published, not ours) remains the exact wall. -/
theorem mu2sqBounded_bracket_quartic :
    1 / 2 ≤ mu2sqBounded
      ∧ mu2sqBounded ≤ 3821180009 / 6518191680
      ∧ (3821180009 : ℝ) / 6518191680 < 3 / 5 := by
  refine ⟨mu2sqBounded_mem.1, ?_, by norm_num⟩
  have h := csInf_le (s := {E | ∃ f, Admissible f ∧ E = energy f})
    ⟨1 / 2, by rintro E ⟨f, hf, rfl⟩; exact half_le_energy hf⟩
    ⟨quarticF, admissible_quarticF, rfl⟩
  rwa [energy_quarticF] at h

/-- Direction controls, exact: the quartic energy sits strictly
between White's published lower bound and `3/5 < 2/3`, and strictly
below #430's quadratic energy `14975/24948` — the upper bound does
not undershoot any known lower bound. -/
theorem quartic_energy_direction :
    (1 / 2 : ℝ) < 4 / 7
      ∧ (4 / 7 : ℝ) < 0.574636066
      ∧ (0.574636066 : ℝ) < 3821180009 / 6518191680
      ∧ (3821180009 : ℝ) / 6518191680 < 14975 / 24948
      ∧ (14975 : ℝ) / 24948 < 2 / 3 := by
  norm_num

end

#print axioms White241Mu2Upper.admissible_quarticF
#print axioms White241Mu2Upper.autoconv_quarticF_nonneg
#print axioms White241Mu2Upper.autoconv_quarticF_nonpos
#print axioms White241Mu2Upper.energy_quarticF
#print axioms White241Mu2Upper.mu2sqBounded_bracket_quartic
#print axioms White241Mu2Upper.quartic_energy_direction

end White241Mu2Upper
