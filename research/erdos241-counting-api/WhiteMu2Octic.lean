/-
Erdos #241 -- White's inf ||f*f||_2^2, octic upper-bound improvement.
Label: THEOREM candidate (upper-bound improvement, bounded class of
WhiteMu2FirstStep, #430) + EXACT WALL (White lower bound / identification).
Octic f(x) = 56797/80640 - (19/2)x^2 + 316x^4 - 2776x^6 + 7681x^8 on
[-1/2,1/2] (numeric octic optimum E ~ 0.578769293, rounded to clean
rationals, mass exactly 1, positivity by exact SOS
f = 7681 x^4 (x^2-1388/7681)^2 + (500652/7681)(x^2-145939/2002608)^2
    + 133892713/373820160).
E(f) = 106861964042014278654886933/184636539772268663439360000 ~ 0.578769317134, improving #445 sextic
231417857351469731/398239733219328000 ~ 0.5811018792; gap to White's
published upper end 0.574642912 shrinks ~0.00646 -> ~0.00413.
Checker: check_white_mu2_octic.py (exact rationals, two routes + numeric).
EXACT WALL unchanged: White lower bound 0.574636066 / gamma >= 0.149272132;
identification of mu2sqBounded with White's mu_2^2. No White/Green constant
closure claimed. Classical credit Green 2001 / White 2024; no priority claim.
-/
import WhiteMu2FirstStep

open MeasureTheory Set Filter

namespace White241Mu2Octic

open White241Mu2

noncomputable section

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

/-- Octic test function on `[-1/2,1/2]`. -/
def octicF : ℝ → ℝ :=
  (Icc (-1 / 2) (1 / 2)).indicator
    fun x => 56797 / 80640 - 19 / 2 * x ^ 2 + 316 * x ^ 4 - 2776 * x ^ 6 + 7681 * x ^ 8

/-- Autoconvolution profile of `octicF` on `[0,1]` (degree 17). -/
def gPoly (t : ℝ) : ℝ :=
  33235352629/22455014400 + (-2252356681/101606400) * t + (291191099/1048320) * t ^ 2 + (-914827247/483840) * t ^ 3 + (21180852631/2882880) * t ^ 4 + (-1958357999/115200) * t ^ 5 + (111847447/4752) * t ^ 6 + (-439757603/23520) * t ^ 7 + (7681) * t ^ 8 + (-569726173/362880) * t ^ 9 + (332111/315) * t ^ 11 + (-5716264/4095) * t ^ 13 + (42644912/45045) * t ^ 15 + (-58997761/218790) * t ^ 17

/-- Coefficients of `octicF`'s polynomial part, by power. -/
def coeffF : ℕ → ℝ
  | 0 => 56797 / 80640
  | 1 => 0
  | 2 => -19 / 2
  | 3 => 0
  | 4 => 316
  | 5 => 0
  | 6 => -2776
  | 7 => 0
  | 8 => 7681
  | _ => 0

theorem admissible_octicF : Admissible octicF := by
  refine ⟨?_, ?_, ?_, ⟨51, ?_⟩, ?_⟩
  · rw [octicF, integrable_indicator_iff measurableSet_Icc]
    exact (by fun_prop :
      Continuous fun x : ℝ => 56797 / 80640 - 19 / 2 * x ^ 2 + 316 * x ^ 4 - 2776 * x ^ 6 + 7681 * x ^ 8).continuousOn.integrableOn_Icc
  · intro x
    by_cases hx : x ∈ Icc (-1 / 2) (1 / 2)
    · rw [octicF, Set.indicator_of_mem hx]
      show (0 : ℝ) ≤ 56797 / 80640 - 19 / 2 * x ^ 2 + 316 * x ^ 4 - 2776 * x ^ 6 + 7681 * x ^ 8
      nlinarith [mul_nonneg (sq_nonneg (x ^ 2)) (sq_nonneg (x ^ 2 - 1388 / 7681)),
        sq_nonneg (x ^ 2 - 145939 / 2002608)]
    · rw [octicF, Set.indicator_of_notMem hx]
  · intro x hx
    rw [octicF]
    exact Set.indicator_of_notMem hx _
  · intro x
    by_cases hx : x ∈ Icc (-1 / 2) (1 / 2)
    · rw [octicF, Set.indicator_of_mem hx]
      show 56797 / 80640 - 19 / 2 * x ^ 2 + 316 * x ^ 4 - 2776 * x ^ 6 + 7681 * x ^ 8 ≤ 51
      have hx2 : x ^ 2 ≤ 1 / 4 := by
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 / 2 - x by linarith [hx.2])
          (show (0 : ℝ) ≤ 1 / 2 + x by linarith [hx.1])]
      have hx4 : x ^ 4 ≤ 1 / 16 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hx2)
          (show (0 : ℝ) ≤ x ^ 2 + 1 / 4 by positivity), sq_nonneg x]
      have hx8 : x ^ 8 ≤ 1 / 256 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hx4)
          (show (0 : ℝ) ≤ x ^ 4 + 1 / 16 by positivity), sq_nonneg (x ^ 2)]
      nlinarith [sq_nonneg x, sq_nonneg (x ^ 3)]
    · rw [octicF, Set.indicator_of_notMem hx]
      norm_num
  · rw [octicF, integral_indicator measurableSet_Icc,
      integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
    show (∫ x in (-1 / 2 : ℝ)..(1 / 2), (56797 / 80640 - 19 / 2 * x ^ 2 + 316 * x ^ 4 - 2776 * x ^ 6 + 7681 * x ^ 8)) = 1
    have hexp : (∫ x in (-1 / 2 : ℝ)..(1 / 2), (56797 / 80640 - 19 / 2 * x ^ 2 + 316 * x ^ 4 - 2776 * x ^ 6 + 7681 * x ^ 8))
        = ∫ x in (-1 / 2 : ℝ)..(1 / 2),
            ∑ i ∈ Finset.range 9, coeffF i * x ^ i := by
      apply intervalIntegral.integral_congr
      intro x _
      simp only [coeffF, Finset.sum_range_succ]
      ring
    rw [hexp, integral_sum_monomial]
    simp only [coeffF, Finset.sum_range_succ]
    norm_num

/-- Expansion coefficients of `f(y) f(t-y)` as a polynomial in `y`. -/
def coeffA (t : ℝ) : ℕ → ℝ
| 0 => 3225899209/6502809600 + (-1079143/161280) * t ^ 2 + (4486963/20160) * t ^ 4 + (-19708559/10080) * t ^ 6 + (436257757/80640) * t ^ 8
  | 1 => (1079143/80640) * t + (-4486963/5040) * t ^ 3 + (19708559/1680) * t ^ 5 + (-436257757/10080) * t ^ 7
  | 2 => -1079143/80640 + (4790203/3360) * t ^ 2 + (-21725903/672) * t ^ 4 + (512209117/2880) * t ^ 6 + (-145939/2) * t ^ 8
  | 3 => (-5396683/5040) * t + (25760591/504) * t ^ 3 + (-664111837/1440) * t ^ 5 + (583756) * t ^ 7
  | 4 => 5396683/10080 + (-33829967/672) * t ^ 2 + (1007000029/1152) * t ^ 4 + (-2920362) * t ^ 6 + (2427196) * t ^ 8
  | 5 => (49968719/1680) * t + (-1770941917/1440) * t ^ 3 + (9349588) * t ^ 5 + (-19417568) * t ^ 7
  | 6 => -49968719/5040 + (3376991197/2880) * t ^ 2 + (-19143321) * t ^ 4 + (75667664) * t ^ 6 + (-21322456) * t ^ 8
  | 7 => (-6589089757/10080) * t + (25139476) * t ^ 3 + (-182160032) * t ^ 5 + (170579648) * t ^ 7
  | 8 => 6589089757/40320 + (-41075303/2) * t ^ 2 + (287923556) * t ^ 4 + (-618351224) * t ^ 6 + (58997761) * t ^ 8
  | 9 => (9501855) * t + (-299755280) * t ^ 3 + (1321992272) * t ^ 5 + (-471982088) * t ^ 7
  | 10 => -1900371 + (198117304) * t ^ 2 + (-1812408760) * t ^ 4 + (1651937308) * t ^ 6
  | 11 => (-75363408) * t + (1620506656) * t ^ 3 + (-3303874616) * t ^ 5
  | 12 => 12560568 + (-916865608) * t ^ 2 + (4129843270) * t ^ 4
  | 13 => (298514384) * t + (-3303874616) * t ^ 3
  | 14 => -42644912 + (1651937308) * t ^ 2
  | 15 => (-471982088) * t
  | 16 => 58997761
  | _ => 0

theorem autoconv_octicF_nonneg {t : ℝ} (ht : t ∈ Icc 0 1) :
    autoconv octicF t = gPoly t := by
  have hcompl : ∀ y : ℝ, y ∉ Icc (t - 1 / 2) (1 / 2) →
      octicF y * octicF (t - y) = 0 := by
    intro y hy
    rw [mem_Icc, not_and_or] at hy
    rcases hy with hy | hy
    · have h1 : t - y ∉ Icc (-1 / 2) (1 / 2) := by
        intro h
        have hy' := not_le.mp hy
        linarith [h.2]
      rw [octicF, Set.indicator_of_notMem h1, mul_zero]
    · have h1 : y ∉ Icc (-1 / 2) (1 / 2) := by
        intro h
        have hy' := not_le.mp hy
        linarith [h.2]
      rw [octicF, Set.indicator_of_notMem h1, zero_mul]
  rw [autoconv_apply,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  have hcongr : (∫ y in Icc (t - 1 / 2) (1 / 2), octicF y * octicF (t - y))
      = ∫ y in Icc (t - 1 / 2) (1 / 2), (56797 / 80640 - 19 / 2 * y ^ 2 + 316 * y ^ 4 - 2776 * y ^ 6 + 7681 * y ^ 8) * (56797 / 80640 - 19 / 2 * (t - y) ^ 2 + 316 * (t - y) ^ 4 - 2776 * (t - y) ^ 6 + 7681 * (t - y) ^ 8) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro y hy
    have hy1 : y ∈ Icc (-1 / 2) (1 / 2) := ⟨by linarith [ht.1, hy.1], hy.2⟩
    have hy2 : t - y ∈ Icc (-1 / 2) (1 / 2) :=
      ⟨by linarith [ht.1, hy.2], by linarith [hy.1]⟩
    show octicF y * octicF (t - y) = (56797 / 80640 - 19 / 2 * y ^ 2 + 316 * y ^ 4 - 2776 * y ^ 6 + 7681 * y ^ 8) * (56797 / 80640 - 19 / 2 * (t - y) ^ 2 + 316 * (t - y) ^ 4 - 2776 * (t - y) ^ 6 + 7681 * (t - y) ^ 8)
    rw [octicF, Set.indicator_of_mem hy1, Set.indicator_of_mem hy2]
  rw [hcongr, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [ht.2] : t - 1 / 2 ≤ 1 / 2)]
  have hexp : (∫ y in (t - 1 / 2)..(1 / 2), (56797 / 80640 - 19 / 2 * y ^ 2 + 316 * y ^ 4 - 2776 * y ^ 6 + 7681 * y ^ 8) * (56797 / 80640 - 19 / 2 * (t - y) ^ 2 + 316 * (t - y) ^ 4 - 2776 * (t - y) ^ 6 + 7681 * (t - y) ^ 8))
      = ∫ y in (t - 1 / 2)..(1 / 2),
          ∑ i ∈ Finset.range 17, coeffA t i * y ^ i := by
    apply intervalIntegral.integral_congr
    intro y _
    simp only [coeffA, Finset.sum_range_succ]
    ring
  rw [hexp, integral_sum_monomial]
  simp only [coeffA, Finset.sum_range_succ]
  unfold gPoly
  ring

theorem autoconv_octicF_nonpos {t : ℝ} (ht : t ∈ Icc (-1) 0) :
    autoconv octicF t = gPoly (-t) := by
  have hcompl : ∀ y : ℝ, y ∉ Icc (-1 / 2) (t + 1 / 2) →
      octicF y * octicF (t - y) = 0 := by
    intro y hy
    rw [mem_Icc, not_and_or] at hy
    rcases hy with hy | hy
    · have h1 : y ∉ Icc (-1 / 2) (1 / 2) := by
        intro h
        have hy' := not_le.mp hy
        linarith [h.1]
      rw [octicF, Set.indicator_of_notMem h1, zero_mul]
    · have h1 : t - y ∉ Icc (-1 / 2) (1 / 2) := by
        intro h
        have hy' := not_le.mp hy
        linarith [h.1]
      rw [octicF, Set.indicator_of_notMem h1, mul_zero]
  rw [autoconv_apply,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  have hcongr : (∫ y in Icc (-1 / 2) (t + 1 / 2), octicF y * octicF (t - y))
      = ∫ y in Icc (-1 / 2) (t + 1 / 2), (56797 / 80640 - 19 / 2 * y ^ 2 + 316 * y ^ 4 - 2776 * y ^ 6 + 7681 * y ^ 8) * (56797 / 80640 - 19 / 2 * (t - y) ^ 2 + 316 * (t - y) ^ 4 - 2776 * (t - y) ^ 6 + 7681 * (t - y) ^ 8) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro y hy
    have hy1 : y ∈ Icc (-1 / 2) (1 / 2) := ⟨hy.1, by linarith [ht.2, hy.2]⟩
    have hy2 : t - y ∈ Icc (-1 / 2) (1 / 2) :=
      ⟨by linarith [hy.2], by linarith [ht.2, hy.1]⟩
    show octicF y * octicF (t - y) = (56797 / 80640 - 19 / 2 * y ^ 2 + 316 * y ^ 4 - 2776 * y ^ 6 + 7681 * y ^ 8) * (56797 / 80640 - 19 / 2 * (t - y) ^ 2 + 316 * (t - y) ^ 4 - 2776 * (t - y) ^ 6 + 7681 * (t - y) ^ 8)
    rw [octicF, Set.indicator_of_mem hy1, Set.indicator_of_mem hy2]
  rw [hcongr, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [ht.1] : (-1 / 2 : ℝ) ≤ t + 1 / 2)]
  have hexp : (∫ y in (-1 / 2)..(t + 1 / 2), (56797 / 80640 - 19 / 2 * y ^ 2 + 316 * y ^ 4 - 2776 * y ^ 6 + 7681 * y ^ 8) * (56797 / 80640 - 19 / 2 * (t - y) ^ 2 + 316 * (t - y) ^ 4 - 2776 * (t - y) ^ 6 + 7681 * (t - y) ^ 8))
      = ∫ y in (-1 / 2)..(t + 1 / 2),
          ∑ i ∈ Finset.range 17, coeffA t i * y ^ i := by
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
| 0 => 1104588664373977211641/504227671704207360000
  | 1 => -74857868539319064349/1140786587566080000
  | 2 => 38963200728174893804273/29660451276718080000
  | 3 => -97302960311261289101/5432317083648000
  | 4 => 141949655743868017023257/776821342961664000
  | 5 => -47354500648643036466049/33197493288960000
  | 6 => 147040240860425979919753/17339762119680000
  | 7 => -4007844166420681636784459/104572103860224000
  | 8 => 48809256009914776864797191/369229897580544000
  | 9 => -626597750914427675672039/1792664637603840
  | 10 => 411719004090480275626130039/579979735695360000
  | 11 => -196498413381736267553861/177843714048000
  | 12 => 6323875319933255438948857/4833164464128000
  | 13 => -4708609056469113455510093/4045944494592000
  | 14 => 17328732896921129976647/22782593433600
  | 15 => -1051175242271270321858267/3034458370944000
  | 16 => 797270268129184924831/9153720576000
  | 17 => 1939085196036532896173/350923757184000
  | 18 => 15531739186865320080817/2240830797004800
  | 19 => -947144281464393366973/26491303238400
  | 20 => 689392350938066599513/38903312448000
  | 21 => 18126926823413479867/946117972800
  | 22 => -806817701680707526847/38903312448000
  | 23 => 6731255557861727/3638915280
  | 24 => 5908322368217353/1417759200
  | 25 => -453161802241/109395
  | 26 => 3461872382026509443/722490088320
  | 27 => 0
  | 28 => -10071201850173973/3135807675
  | 29 => 0
  | 30 => 56884006682229256/34493884425
  | 31 => 0
  | 32 => -2515954326042032/4927697775
  | 33 => 0
  | 34 => 3480735803013121/47869064100
  | _ => 0

set_option maxHeartbeats 1600000 in
theorem energy_octicF : energy octicF = 106861964042014278654886933/184636539772268663439360000 := by
  have hIntNeg : IntervalIntegrable (fun t => (autoconv octicF t) ^ 2)
      volume (-1) 0 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
      ((integrableOn_autoconv_sq admissible_octicF).mono_set
        (Icc_subset_Icc (by norm_num) (by norm_num)))
  have hIntPos : IntervalIntegrable (fun t => (autoconv octicF t) ^ 2)
      volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
      ((integrableOn_autoconv_sq admissible_octicF).mono_set
        (Icc_subset_Icc (by norm_num) (by norm_num)))
  have hsplit : energy octicF
      = (∫ t in (-1 : ℝ)..0, (autoconv octicF t) ^ 2)
        + ∫ t in (0 : ℝ)..1, (autoconv octicF t) ^ 2 := by
    rw [energy, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← intervalIntegral.integral_add_adjacent_intervals hIntNeg hIntPos]
  have hpos : (∫ t in (0 : ℝ)..1, (autoconv octicF t) ^ 2) = 106861964042014278654886933/369273079544537326878720000 := by
    have hcongr : (∫ t in (0 : ℝ)..1, (autoconv octicF t) ^ 2)
        = ∫ t in (0 : ℝ)..1, (gPoly t) ^ 2 := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (by norm_num)] at ht
      show (autoconv octicF t) ^ 2 = (gPoly t) ^ 2
      rw [autoconv_octicF_nonneg ht]
    rw [hcongr]
    have hexp : (∫ t in (0 : ℝ)..1, (gPoly t) ^ 2)
        = ∫ t in (0 : ℝ)..1,
            ∑ i ∈ Finset.range 35, coeffG2 i * t ^ i := by
      apply intervalIntegral.integral_congr
      intro t _
      simp only [coeffG2, Finset.sum_range_succ]
      unfold gPoly
      ring
    rw [hexp, integral_sum_monomial]
    simp only [coeffG2, Finset.sum_range_succ]
    norm_num
  have hneg : (∫ t in (-1 : ℝ)..0, (autoconv octicF t) ^ 2) = 106861964042014278654886933/369273079544537326878720000 := by
    have hcongr : (∫ t in (-1 : ℝ)..0, (autoconv octicF t) ^ 2)
        = ∫ t in (-1 : ℝ)..0, (gPoly (-t)) ^ 2 := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (by norm_num)] at ht
      show (autoconv octicF t) ^ 2 = (gPoly (-t)) ^ 2
      rw [autoconv_octicF_nonpos ht]
    have hsymm : (∫ t in (-1 : ℝ)..0, (gPoly (-t)) ^ 2)
        = ∫ t in (0 : ℝ)..1, (gPoly t) ^ 2 := by
      have h := intervalIntegral.integral_comp_neg
        (a := (-1 : ℝ)) (b := (0 : ℝ)) (f := fun t => (gPoly t) ^ 2)
      simpa using h
    have hcongr' : (∫ t in (0 : ℝ)..1, (autoconv octicF t) ^ 2)
        = ∫ t in (0 : ℝ)..1, (gPoly t) ^ 2 := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (by norm_num)] at ht
      show (autoconv octicF t) ^ 2 = (gPoly t) ^ 2
      rw [autoconv_octicF_nonneg ht]
    rw [hcongr, hsymm, ← hcongr']
    exact hpos
  rw [hsplit, hneg, hpos]
  norm_num

theorem mu2sqBounded_bracket_octic :
    1 / 2 ≤ mu2sqBounded
      ∧ mu2sqBounded ≤ 106861964042014278654886933/184636539772268663439360000
      ∧ (106861964042014278654886933/184636539772268663439360000 : ℝ) < 231417857351469731 / 398239733219328000 := by
  refine ⟨mu2sqBounded_mem.1, ?_, by norm_num⟩
  have h := csInf_le (s := {E | ∃ f, Admissible f ∧ E = energy f})
    ⟨1 / 2, by rintro E ⟨f, hf, rfl⟩; exact half_le_energy hf⟩
    ⟨octicF, admissible_octicF, rfl⟩
  rwa [energy_octicF] at h

theorem octic_energy_direction :
    (1 / 2 : ℝ) < 4 / 7
      ∧ (4 / 7 : ℝ) < 0.574636066
      ∧ (0.574636066 : ℝ) < 0.574642912
      ∧ (0.574642912 : ℝ) < 106861964042014278654886933/184636539772268663439360000
      ∧ (106861964042014278654886933/184636539772268663439360000 : ℝ) < 231417857351469731 / 398239733219328000
      ∧ (231417857351469731 : ℝ) / 398239733219328000
          < 3821180009 / 6518191680
      ∧ (3821180009 : ℝ) / 6518191680 < 3 / 5 := by
  norm_num

end

#print axioms White241Mu2Octic.admissible_octicF
#print axioms White241Mu2Octic.autoconv_octicF_nonneg
#print axioms White241Mu2Octic.autoconv_octicF_nonpos
#print axioms White241Mu2Octic.energy_octicF
#print axioms White241Mu2Octic.mu2sqBounded_bracket_octic
#print axioms White241Mu2Octic.octic_energy_direction

end White241Mu2Octic
