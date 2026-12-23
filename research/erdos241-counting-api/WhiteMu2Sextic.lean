/-
Erdős #241 — White's `inf ‖f*f‖₂²`, sextic upper-bound improvement.

Label: THEOREM (upper-bound improvement for the bounded admissible
class of `WhiteMu2FirstStep.lean`, unconditional) + EXACT WALL
(White's lower bound / identification with White's `μ₂²`).

#437 (`WhiteMu2Upper`) formalized the quartic test function with
energy `3821180009/6518191680 ≈ 0.5862331451`, bracket
`[1/2, 3821180009/6518191680]`, and noted the sextic optimum
`≈ 0.58110` computationally.  Here the sextic test function
  `f(x) = 3947/6720 + (19/2)x² - 138x⁴ + 603x⁶` on `[-1/2,1/2]`,
`0` outside (numeric optimum over even sextics
`c ≈ (0.586993, 9.535498, -138.349637, 603.793257)`,
`E ≈ 0.581101798`, rounded to clean rationals with mass exactly
`1`) is formalized end-to-end:
* `f` is admissible in exactly #430's class: mass `1`,
  `f(x) = 603x²(x²-3/20)² + (429/10)(x²-1627/34320)²
        + 94354297/192192000 ≥ 94354297/192192000 > 0`
  on the support, bounded by `13`;
* `f*f (t) = gPoly t` on `[0,1]` and `gPoly (-t)` on `[-1,0]`,
  degree-13 `gPoly` below (odd powers `t⁸, t¹⁰, t¹²` absent:
  coefficients exactly `0`);
* `E(f) = 231417857351469731/398239733219328000 ≈ 0.5811018792`, exact rational,
  hence `mu2sqBounded ≤ 231417857351469731/398239733219328000`:
  the #437 bracket improves to `[1/2, 231417857351469731/398239733219328000]`,
  upper gap to White's published upper end `0.574642912`
  shrinks `≈0.01159 → ≈0.00646`.
Direction check (no undershoot): White 2024 (published, NOT ours)
`μ₂² ∈ [0.574636066, 0.574642912]`, and
`1/2 < 4/7 < 0.574636066 < 0.574642912 < E(f)
  < 3821180009/6518191680 < 3/5`.
Checker: `check_white_mu2_sextic.py` (exact rationals, two routes).

EXACT WALL (unchanged): lower bound `E(f) ≥ 0.574636066` (White),
resp. `≥ 4/7` (Green route), for every admissible `f`;
identification of `mu2sqBounded` with White's `μ₂²` (unbounded
`f` approximation); and the remaining upper gap
`E(f) - 0.574642912 ≈ 0.00646` (octic optimum is the next
mechanical flip; White's near-optimal `f` is not polynomial).
No White/Green constant closure is claimed.  Classical credit:
Green 2001 / White 2024; no priority claim.
-/
import WhiteMu2FirstStep

open MeasureTheory Set Filter

namespace White241Mu2Sextic

open White241Mu2

noncomputable section

/-- Termwise integral of a finite monomial sum over an interval
(copied from #437 `WhiteMu2Upper`, so this file builds against
`WhiteMu2FirstStep` only). -/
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


/-- Sextic test function on `[-1/2,1/2]`. -/
def sexticF : ℝ → ℝ :=
  (Icc (-1 / 2) (1 / 2)).indicator
    fun x => 3947 / 6720 + 19 / 2 * x ^ 2 - 138 * x ^ 4 + 603 * x ^ 6

/-- Autoconvolution profile of `sexticF` on `[0,1]` (degree 13). -/
def gPoly (t : ℝ) : ℝ :=
  (2255060347/1614412800) + (-159542161/11289600) * t + (5404029/49280) * t ^ 2 + (-14309945/32256) * t ^ 3 + (430023/448) * t ^ 4 + (-297299099/268800) * t ^ 5 + 603 * t ^ 6 + (-597571/7840) * t ^ 7 + (-10597/140) * t ^ 9 + (27738/385) * t ^ 11 + (-121203/4004) * t ^ 13

/-- Coefficients of `sexticF`'s polynomial part, by power. -/
def coeffF : ℕ → ℝ
  | 0 => 3947 / 6720
  | 1 => 0
  | 2 => 19 / 2
  | 3 => 0
  | 4 => -138
  | 5 => 0
  | 6 => 603
  | _ => 0

theorem admissible_sexticF : Admissible sexticF := by
  refine ⟨?_, ?_, ?_, ⟨13, ?_⟩, ?_⟩
  · rw [sexticF, integrable_indicator_iff measurableSet_Icc]
    exact (by fun_prop :
      Continuous fun x : ℝ =>
        3947 / 6720 + 19 / 2 * x ^ 2 - 138 * x ^ 4 + 603 * x ^ 6).continuousOn.integrableOn_Icc
  · intro x
    by_cases hx : x ∈ Icc (-1 / 2) (1 / 2)
    · rw [sexticF, Set.indicator_of_mem hx]
      show (0 : ℝ) ≤ 3947 / 6720 + 19 / 2 * x ^ 2 - 138 * x ^ 4 + 603 * x ^ 6
      nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg (x ^ 2 - 3 / 20)),
        sq_nonneg (x ^ 2 - 1627 / 34320)]
    · rw [sexticF, Set.indicator_of_notMem hx]
  · intro x hx
    rw [sexticF]
    exact Set.indicator_of_notMem hx _
  · intro x
    by_cases hx : x ∈ Icc (-1 / 2) (1 / 2)
    · rw [sexticF, Set.indicator_of_mem hx]
      show 3947 / 6720 + 19 / 2 * x ^ 2 - 138 * x ^ 4 + 603 * x ^ 6 ≤ 13
      have hx2 : x ^ 2 ≤ 1 / 4 := by
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 / 2 - x by linarith [hx.2])
          (show (0 : ℝ) ≤ 1 / 2 + x by linarith [hx.1])]
      have hx6 : x ^ 6 ≤ 1 / 64 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hx2)
          (show (0 : ℝ) ≤ x ^ 4 + x ^ 2 / 4 + 1 / 16 by positivity),
          sq_nonneg x, sq_nonneg (x ^ 2)]
      nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
    · rw [sexticF, Set.indicator_of_notMem hx]
      norm_num
  · rw [sexticF, integral_indicator measurableSet_Icc,
      integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
    show (∫ x in (-1 / 2 : ℝ)..(1 / 2),
      (3947 / 6720 + 19 / 2 * x ^ 2 - 138 * x ^ 4 + 603 * x ^ 6)) = 1
    have hexp : (∫ x in (-1 / 2 : ℝ)..(1 / 2),
          (3947 / 6720 + 19 / 2 * x ^ 2 - 138 * x ^ 4 + 603 * x ^ 6))
        = ∫ x in (-1 / 2 : ℝ)..(1 / 2),
            ∑ i ∈ Finset.range 7, coeffF i * x ^ i := by
      apply intervalIntegral.integral_congr
      intro x _
      simp only [coeffF, Finset.sum_range_succ]
      ring
    rw [hexp, integral_sum_monomial]
    simp only [coeffF, Finset.sum_range_succ]
    norm_num

/-- Expansion coefficients of `f(y) f(t-y)` as a polynomial in `y`:
`f(y) f(t-y) = ∑ i ∈ range 13, coeffA t i * y ^ i`
(checker-verified). -/
def coeffA (t : ℝ) : ℕ → ℝ
  | 0 => (15578809/45158400) + (74993/13440) * t ^ 2 + (-90781/1120) * t ^ 4 + (793347/2240) * t ^ 6
  | 1 => (-74993/6720) * t + (90781/280) * t ^ 3 + (-2380041/1120) * t ^ 5
  | 2 => (74993/6720) + (-221803/560) * t ^ 2 + (1792713/448) * t ^ 4 + (11457/2) * t ^ 6
  | 3 => (40241/280) * t + (-206019/112) * t ^ 3 + (-34371) * t ^ 5
  | 4 => (-40241/560) + (-1731255/448) * t ^ 2 + (209943/2) * t ^ 4 + (-83214) * t ^ 6
  | 5 => (6429879/1120) * t + (-190746) * t ^ 3 + 499284 * t ^ 5
  | 6 => (-2143293/1120) + 205920 * t ^ 2 + (-1331424) * t ^ 4 + 363609 * t ^ 6
  | 7 => (-122004) * t + 1997136 * t ^ 3 + (-2181654) * t ^ 5
  | 8 => 30501 + (-1747494) * t ^ 2 + 5454135 * t ^ 4
  | 9 => 832140 * t + (-7272180) * t ^ 3
  | 10 => (-166428) + 5454135 * t ^ 2
  | 11 => (-2181654) * t
  | 12 => 363609
  | _ => 0

/-- Autoconvolution formula on `[0,1]`: `f*f (t) = gPoly t`. -/
theorem autoconv_sexticF_nonneg {t : ℝ} (ht : t ∈ Icc 0 1) :
    autoconv sexticF t = gPoly t := by
  have hcompl : ∀ y : ℝ, y ∉ Icc (t - 1 / 2) (1 / 2) →
      sexticF y * sexticF (t - y) = 0 := by
    intro y hy
    rw [mem_Icc, not_and_or] at hy
    rcases hy with hy | hy
    · have h1 : t - y ∉ Icc (-1 / 2) (1 / 2) := by
        intro h
        have hy' := not_le.mp hy
        linarith [h.2]
      rw [sexticF, Set.indicator_of_notMem h1, mul_zero]
    · have h1 : y ∉ Icc (-1 / 2) (1 / 2) := by
        intro h
        have hy' := not_le.mp hy
        linarith [h.2]
      rw [sexticF, Set.indicator_of_notMem h1, zero_mul]
  rw [autoconv_apply,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  have hcongr : (∫ y in Icc (t - 1 / 2) (1 / 2), sexticF y * sexticF (t - y))
      = ∫ y in Icc (t - 1 / 2) (1 / 2),
          (3947 / 6720 + 19 / 2 * y ^ 2 - 138 * y ^ 4 + 603 * y ^ 6)
            * (3947 / 6720 + 19 / 2 * (t - y) ^ 2 - 138 * (t - y) ^ 4
              + 603 * (t - y) ^ 6) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro y hy
    have hy1 : y ∈ Icc (-1 / 2) (1 / 2) := ⟨by linarith [ht.1, hy.1], hy.2⟩
    have hy2 : t - y ∈ Icc (-1 / 2) (1 / 2) :=
      ⟨by linarith [ht.1, hy.2], by linarith [hy.1]⟩
    show sexticF y * sexticF (t - y)
        = (3947 / 6720 + 19 / 2 * y ^ 2 - 138 * y ^ 4 + 603 * y ^ 6)
          * (3947 / 6720 + 19 / 2 * (t - y) ^ 2 - 138 * (t - y) ^ 4
            + 603 * (t - y) ^ 6)
    rw [sexticF, Set.indicator_of_mem hy1, Set.indicator_of_mem hy2]
  rw [hcongr, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [ht.2] : t - 1 / 2 ≤ 1 / 2)]
  have hexp : (∫ y in (t - 1 / 2)..(1 / 2),
        (3947 / 6720 + 19 / 2 * y ^ 2 - 138 * y ^ 4 + 603 * y ^ 6)
          * (3947 / 6720 + 19 / 2 * (t - y) ^ 2 - 138 * (t - y) ^ 4
            + 603 * (t - y) ^ 6))
      = ∫ y in (t - 1 / 2)..(1 / 2),
          ∑ i ∈ Finset.range 13, coeffA t i * y ^ i := by
    apply intervalIntegral.integral_congr
    intro y _
    simp only [coeffA, Finset.sum_range_succ]
    ring
  rw [hexp, integral_sum_monomial]
  simp only [coeffA, Finset.sum_range_succ]
  unfold gPoly
  ring

/-- Autoconvolution formula on `[-1,0]`: `f*f (t) = gPoly (-t)`. -/
theorem autoconv_sexticF_nonpos {t : ℝ} (ht : t ∈ Icc (-1) 0) :
    autoconv sexticF t = gPoly (-t) := by
  have hcompl : ∀ y : ℝ, y ∉ Icc (-1 / 2) (t + 1 / 2) →
      sexticF y * sexticF (t - y) = 0 := by
    intro y hy
    rw [mem_Icc, not_and_or] at hy
    rcases hy with hy | hy
    · have h1 : y ∉ Icc (-1 / 2) (1 / 2) := by
        intro h
        have hy' := not_le.mp hy
        linarith [h.1]
      rw [sexticF, Set.indicator_of_notMem h1, zero_mul]
    · have h1 : t - y ∉ Icc (-1 / 2) (1 / 2) := by
        intro h
        have hy' := not_le.mp hy
        linarith [h.1]
      rw [sexticF, Set.indicator_of_notMem h1, mul_zero]
  rw [autoconv_apply,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  have hcongr : (∫ y in Icc (-1 / 2) (t + 1 / 2), sexticF y * sexticF (t - y))
      = ∫ y in Icc (-1 / 2) (t + 1 / 2),
          (3947 / 6720 + 19 / 2 * y ^ 2 - 138 * y ^ 4 + 603 * y ^ 6)
            * (3947 / 6720 + 19 / 2 * (t - y) ^ 2 - 138 * (t - y) ^ 4
              + 603 * (t - y) ^ 6) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro y hy
    have hy1 : y ∈ Icc (-1 / 2) (1 / 2) := ⟨hy.1, by linarith [ht.2, hy.2]⟩
    have hy2 : t - y ∈ Icc (-1 / 2) (1 / 2) :=
      ⟨by linarith [hy.2], by linarith [ht.2, hy.1]⟩
    show sexticF y * sexticF (t - y)
        = (3947 / 6720 + 19 / 2 * y ^ 2 - 138 * y ^ 4 + 603 * y ^ 6)
          * (3947 / 6720 + 19 / 2 * (t - y) ^ 2 - 138 * (t - y) ^ 4
            + 603 * (t - y) ^ 6)
    rw [sexticF, Set.indicator_of_mem hy1, Set.indicator_of_mem hy2]
  rw [hcongr, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [ht.1] : (-1 / 2 : ℝ) ≤ t + 1 / 2)]
  have hexp : (∫ y in (-1 / 2)..(t + 1 / 2),
        (3947 / 6720 + 19 / 2 * y ^ 2 - 138 * y ^ 4 + 603 * y ^ 6)
          * (3947 / 6720 + 19 / 2 * (t - y) ^ 2 - 138 * (t - y) ^ 4
            + 603 * (t - y) ^ 6))
      = ∫ y in (-1 / 2)..(t + 1 / 2),
          ∑ i ∈ Finset.range 13, coeffA t i * y ^ i := by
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
  | 0 => 5085297168611760409/2606328688803840000
  | 1 => -359777200945789867/9113037373440000
  | 2 => 101458185907960863253/200486822215680000
  | 3 => -886726413182191/204374016000
  | 4 => 7803393087865508213/286409746022400
  | 5 => -27668351408562809753/216977080320000
  | 6 => 35823751119656670607/81366405120000
  | 7 => -43286840466932369/38944604160
  | 8 => 23800271090629432909/11683381248000
  | 9 => -345515019488298221/129153024000
  | 10 => 1239481532029617487/505774080000
  | 11 => -103355880817032037/69060992000
  | 12 => 20770580283785369/34771968000
  | 13 => -79550417683067337/359117158400
  | 14 => 29052063110698967/263687424000
  | 15 => 3984517840041/98658560
  | 16 => -58423602468227/482944000
  | 17 => 129048833799/4484480
  | 18 => 77481670337933/1255654400
  | 19 => -73085409/2002
  | 20 => -37985775759/6036800
  | 21 => 0
  | 22 => 150658601481/15415400
  | 23 => 0
  | 24 => -1680964407/385385
  | 25 => 0
  | 26 => 14690167209/16032016
  | _ => 0

/-- Coefficients of `(gPoly (-t))^2`, by power of `t`. -/
def coeffG2Neg : ℕ → ℝ
  | 0 => 5085297168611760409/2606328688803840000
  | 1 => 359777200945789867/9113037373440000
  | 2 => 101458185907960863253/200486822215680000
  | 3 => 886726413182191/204374016000
  | 4 => 7803393087865508213/286409746022400
  | 5 => 27668351408562809753/216977080320000
  | 6 => 35823751119656670607/81366405120000
  | 7 => 43286840466932369/38944604160
  | 8 => 23800271090629432909/11683381248000
  | 9 => 345515019488298221/129153024000
  | 10 => 1239481532029617487/505774080000
  | 11 => 103355880817032037/69060992000
  | 12 => 20770580283785369/34771968000
  | 13 => 79550417683067337/359117158400
  | 14 => 29052063110698967/263687424000
  | 15 => -3984517840041/98658560
  | 16 => -58423602468227/482944000
  | 17 => -129048833799/4484480
  | 18 => 77481670337933/1255654400
  | 19 => 73085409/2002
  | 20 => -37985775759/6036800
  | 21 => 0
  | 22 => 150658601481/15415400
  | 23 => 0
  | 24 => -1680964407/385385
  | 25 => 0
  | 26 => 14690167209/16032016
  | _ => 0

/-- Exact energy of the sextic test function. -/
theorem energy_sexticF : energy sexticF = 231417857351469731/398239733219328000 := by
  have hIntNeg : IntervalIntegrable (fun t => (autoconv sexticF t) ^ 2)
      volume (-1) 0 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
      ((integrableOn_autoconv_sq admissible_sexticF).mono_set
        (Icc_subset_Icc (by norm_num) (by norm_num)))
  have hIntPos : IntervalIntegrable (fun t => (autoconv sexticF t) ^ 2)
      volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
      ((integrableOn_autoconv_sq admissible_sexticF).mono_set
        (Icc_subset_Icc (by norm_num) (by norm_num)))
  have hsplit : energy sexticF
      = (∫ t in (-1 : ℝ)..0, (autoconv sexticF t) ^ 2)
        + ∫ t in (0 : ℝ)..1, (autoconv sexticF t) ^ 2 := by
    rw [energy, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← intervalIntegral.integral_add_adjacent_intervals hIntNeg hIntPos]
  have hpos : (∫ t in (0 : ℝ)..1, (autoconv sexticF t) ^ 2)
      = 231417857351469731/796479466438656000 := by
    have hcongr : (∫ t in (0 : ℝ)..1, (autoconv sexticF t) ^ 2)
        = ∫ t in (0 : ℝ)..1, (gPoly t) ^ 2 := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (by norm_num)] at ht
      show (autoconv sexticF t) ^ 2 = (gPoly t) ^ 2
      rw [autoconv_sexticF_nonneg ht]
    rw [hcongr]
    have hexp : (∫ t in (0 : ℝ)..1, (gPoly t) ^ 2)
        = ∫ t in (0 : ℝ)..1,
            ∑ i ∈ Finset.range 27, coeffG2 i * t ^ i := by
      apply intervalIntegral.integral_congr
      intro t _
      simp only [coeffG2, Finset.sum_range_succ]
      unfold gPoly
      ring
    rw [hexp, integral_sum_monomial]
    simp only [coeffG2, Finset.sum_range_succ]
    norm_num
  have hneg : (∫ t in (-1 : ℝ)..0, (autoconv sexticF t) ^ 2)
      = 231417857351469731/796479466438656000 := by
    have hcongr : (∫ t in (-1 : ℝ)..0, (autoconv sexticF t) ^ 2)
        = ∫ t in (-1 : ℝ)..0, (gPoly (-t)) ^ 2 := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (by norm_num)] at ht
      show (autoconv sexticF t) ^ 2 = (gPoly (-t)) ^ 2
      rw [autoconv_sexticF_nonpos ht]
    rw [hcongr]
    have hexp : (∫ t in (-1 : ℝ)..0, (gPoly (-t)) ^ 2)
        = ∫ t in (-1 : ℝ)..0,
            ∑ i ∈ Finset.range 27, coeffG2Neg i * t ^ i := by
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

/-- **THEOREM (upper-bound improvement)**: the bounded-class
infimum satisfies `1/2 ≤ mu2sqBounded ≤ 231417857351469731/398239733219328000`,
improving #437's quartic bracket.  The lower end is #430's
Cauchy–Schwarz floor; closing it toward White's `0.574636066`
(published, not ours) remains the exact wall. -/
theorem mu2sqBounded_bracket_sextic :
    1 / 2 ≤ mu2sqBounded
      ∧ mu2sqBounded ≤ 231417857351469731/398239733219328000
      ∧ (231417857351469731/398239733219328000 : ℝ) < 3821180009 / 6518191680 := by
  refine ⟨mu2sqBounded_mem.1, ?_, by norm_num⟩
  have h := csInf_le (s := {E | ∃ f, Admissible f ∧ E = energy f})
    ⟨1 / 2, by rintro E ⟨f, hf, rfl⟩; exact half_le_energy hf⟩
    ⟨sexticF, admissible_sexticF, rfl⟩
  rwa [energy_sexticF] at h

/-- Direction controls, exact: the sextic energy sits strictly
between White's published bracket and #437's quartic energy —
the upper bound does not undershoot any known lower bound. -/
theorem sextic_energy_direction :
    (1 / 2 : ℝ) < 4 / 7
      ∧ (4 / 7 : ℝ) < 0.574636066
      ∧ (0.574636066 : ℝ) < 0.574642912
      ∧ (0.574642912 : ℝ) < 231417857351469731/398239733219328000
      ∧ (231417857351469731/398239733219328000 : ℝ) < 3821180009 / 6518191680
      ∧ (3821180009 : ℝ) / 6518191680 < 3 / 5 := by
  norm_num

end

#print axioms White241Mu2Sextic.admissible_sexticF
#print axioms White241Mu2Sextic.autoconv_sexticF_nonneg
#print axioms White241Mu2Sextic.autoconv_sexticF_nonpos
#print axioms White241Mu2Sextic.energy_sexticF
#print axioms White241Mu2Sextic.mu2sqBounded_bracket_sextic
#print axioms White241Mu2Sextic.sextic_energy_direction

end White241Mu2Sextic
