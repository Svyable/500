/-
Erdos #241 -- White's inf ||f*f||_2^2, degree-10 (decic) upper bound.
Label: THEOREM candidate (upper-bound improvement, bounded class of
WhiteMu2FirstStep, #430) + EXACT WALL (White lower bound / identification).
Lower side note: beating White's published lower bound 0.574636066 means
landing inside White's bracket [0.574636066, 0.574642912] (width 6.8e-6),
i.e. essentially re-deriving White's Fourier SDP certificate; that route is
blocked at this scale, so this is the sanctioned degree-10 upper step.
Decic f = even degree-10 polynomial on [-1/2,1/2] obtained by rounding the
numeric decic optimum (E ~ 0.577504641, Legendre-basis coefficients
[1, 1.18722553, 1.12100741, 0.98994262, 0.80847141, 0.55026488]) to
[1, 1187/1000, 1121/1000, 99/100, 101/125, 11/20]; mass exactly 1
(nonconstant even Legendre modes have zero mass). Positivity and the bound
f <= 6 by exact degree-10 Bernstein elevation on u = x^2 in [0,1/4]
(all Bernstein coefficients in (0.31, 5.66); checker verifies exactly).
E(f) = 59498424346652682120390662899/103026745486901486250000000000 ~ 0.577504647608, improving #450 octic
106861964042014278654886933/184636539772268663439360000 ~ 0.578769317134;
gap to White's published upper end 0.574642912 shrinks ~0.00413 -> ~0.00286.
Checker: check_white_mu2_decic.py (exact rationals, two routes + numeric).
EXACT WALL unchanged: White lower bound 0.574636066 / gamma >= 0.149272132;
identification of mu2sqBounded with White's mu_2^2. No White/Green constant
closure claimed. Classical credit Green 2001 / White 2024; no priority claim.
-/
import WhiteMu2Octic

open MeasureTheory Set Filter

namespace White241Mu2Decic

open White241Mu2

noncomputable section

/-- Decic test function on `[-1/2,1/2]`. -/
def decicF : ℝ → ℝ :=
  (Icc (-1 / 2) (1 / 2)).indicator
    fun x => 15439/25600 + (456219/32000) * x ^ 2 + (-90517/160) * x ^ 4 + (8449287/1000) * x ^ 6 + (-4976829/100) * x ^ 8 + (508079/5) * x ^ 10

/-- Autoconvolution profile of `decicF` on `[0,1]` (degree 21). -/
def gPolyD (t : ℝ) : ℝ :=
  53938447301/34807500000 + (-499849/15625) * t + (58684381/100000) * t ^ 2 + (-2984732317/500000) * t ^ 3 + (8938899443/250000) * t ^ 4 + (-167169678511/1250000) * t ^ 5 + (121059559357/375000) * t ^ 6 + (-177673556583/350000) * t ^ 7 + (5122178919/10000) * t ^ 8 + (-1418926105643/4500000) * t ^ 9 + (508079/5) * t ^ 10 + (-129281281/31250) * t ^ 11 + (-14682657441/812500) * t ^ 13 + (2468232877/93750) * t ^ 15 + (-10172120277/425000) * t ^ 17 + (6082791/500) * t ^ 19 + (-5588869/2100) * t ^ 21

/-- Coefficients of `decicF`'s polynomial part, by power. -/
def coeffFD : ℕ → ℝ
  | 0 => 15439/25600
  | 1 => 0
  | 2 => 456219/32000
  | 3 => 0
  | 4 => -90517/160
  | 5 => 0
  | 6 => 8449287/1000
  | 7 => 0
  | 8 => -4976829/100
  | 9 => 0
  | 10 => 508079/5
  | _ => 0

theorem admissible_decicF : Admissible decicF := by
  refine ⟨?_, ?_, ?_, ⟨6, ?_⟩, ?_⟩
  · rw [decicF, integrable_indicator_iff measurableSet_Icc]
    exact (by fun_prop :
      Continuous fun x : ℝ => 15439/25600 + (456219/32000) * x ^ 2 + (-90517/160) * x ^ 4 + (8449287/1000) * x ^ 6 + (-4976829/100) * x ^ 8 + (508079/5) * x ^ 10).continuousOn.integrableOn_Icc
  · intro x
    by_cases hx : x ∈ Icc (-1 / 2) (1 / 2)
    · rw [decicF, Set.indicator_of_mem hx]
      show (0 : ℝ) ≤ 15439/25600 + (456219/32000) * x ^ 2 + (-90517/160) * x ^ 4 + (8449287/1000) * x ^ 6 + (-4976829/100) * x ^ 8 + (508079/5) * x ^ 10
      have hu : x ^ 2 ≤ 1 / 4 := by
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 / 2 - x by linarith [hx.2])
          (show (0 : ℝ) ≤ 1 / 2 + x by linarith [hx.1])]
      have h1 : (0 : ℝ) ≤ 1 - 4 * x ^ 2 := by linarith
      have hbern : (15439/25600 + (456219/32000) * x ^ 2 + (-90517/160) * x ^ 4 + (8449287/1000) * x ^ 6 + (-4976829/100) * x ^ 8 + (508079/5) * x ^ 10) = (15439/25600) * (4 * x ^ 2) ^ 0 * (1 - 4 * x ^ 2) ^ 10 + (1228169/128000) * (4 * x ^ 2) ^ 1 * (1 - 4 * x ^ 2) ^ 9 + (381737/16000) * (4 * x ^ 2) ^ 2 * (1 - 4 * x ^ 2) ^ 8 + (3189529/64000) * (4 * x ^ 2) ^ 3 * (1 - 4 * x ^ 2) ^ 7 + (21215419/128000) * (4 * x ^ 2) ^ 4 * (1 - 4 * x ^ 2) ^ 6 + (41756293/128000) * (4 * x ^ 2) ^ 5 * (1 - 4 * x ^ 2) ^ 5 + (19291417/64000) * (4 * x ^ 2) ^ 6 * (1 - 4 * x ^ 2) ^ 4 + (932821/8000) * (4 * x ^ 2) ^ 7 * (1 - 4 * x ^ 2) ^ 3 + (112593/8000) * (4 * x ^ 2) ^ 8 * (1 - 4 * x ^ 2) ^ 2 + (18221/2000) * (4 * x ^ 2) ^ 9 * (1 - 4 * x ^ 2) ^ 1 + (707/125) * (4 * x ^ 2) ^ 10 * (1 - 4 * x ^ 2) ^ 0 := by ring
      rw [hbern]
      positivity
    · rw [decicF, Set.indicator_of_notMem hx]
  · intro x hx
    rw [decicF]
    exact Set.indicator_of_notMem hx _
  · intro x
    by_cases hx : x ∈ Icc (-1 / 2) (1 / 2)
    · rw [decicF, Set.indicator_of_mem hx]
      show 15439/25600 + (456219/32000) * x ^ 2 + (-90517/160) * x ^ 4 + (8449287/1000) * x ^ 6 + (-4976829/100) * x ^ 8 + (508079/5) * x ^ 10 ≤ 6
      have hu : x ^ 2 ≤ 1 / 4 := by
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 / 2 - x by linarith [hx.2])
          (show (0 : ℝ) ≤ 1 / 2 + x by linarith [hx.1])]
      have h1 : (0 : ℝ) ≤ 1 - 4 * x ^ 2 := by linarith
      have hbern : (6 : ℝ) - (15439/25600 + (456219/32000) * x ^ 2 + (-90517/160) * x ^ 4 + (8449287/1000) * x ^ 6 + (-4976829/100) * x ^ 8 + (508079/5) * x ^ 10) = (138161/25600) * (4 * x ^ 2) ^ 0 * (1 - 4 * x ^ 2) ^ 10 + (6451831/128000) * (4 * x ^ 2) ^ 1 * (1 - 4 * x ^ 2) ^ 9 + (3938263/16000) * (4 * x ^ 2) ^ 2 * (1 - 4 * x ^ 2) ^ 8 + (42890471/64000) * (4 * x ^ 2) ^ 3 * (1 - 4 * x ^ 2) ^ 7 + (140064581/128000) * (4 * x ^ 2) ^ 4 * (1 - 4 * x ^ 2) ^ 6 + (151779707/128000) * (4 * x ^ 2) ^ 5 * (1 - 4 * x ^ 2) ^ 5 + (61348583/64000) * (4 * x ^ 2) ^ 6 * (1 - 4 * x ^ 2) ^ 4 + (4827179/8000) * (4 * x ^ 2) ^ 7 * (1 - 4 * x ^ 2) ^ 3 + (2047407/8000) * (4 * x ^ 2) ^ 8 * (1 - 4 * x ^ 2) ^ 2 + (101779/2000) * (4 * x ^ 2) ^ 9 * (1 - 4 * x ^ 2) ^ 1 + (43/125) * (4 * x ^ 2) ^ 10 * (1 - 4 * x ^ 2) ^ 0 := by ring
      have hnn : (0 : ℝ) ≤ (138161/25600) * (4 * x ^ 2) ^ 0 * (1 - 4 * x ^ 2) ^ 10 + (6451831/128000) * (4 * x ^ 2) ^ 1 * (1 - 4 * x ^ 2) ^ 9 + (3938263/16000) * (4 * x ^ 2) ^ 2 * (1 - 4 * x ^ 2) ^ 8 + (42890471/64000) * (4 * x ^ 2) ^ 3 * (1 - 4 * x ^ 2) ^ 7 + (140064581/128000) * (4 * x ^ 2) ^ 4 * (1 - 4 * x ^ 2) ^ 6 + (151779707/128000) * (4 * x ^ 2) ^ 5 * (1 - 4 * x ^ 2) ^ 5 + (61348583/64000) * (4 * x ^ 2) ^ 6 * (1 - 4 * x ^ 2) ^ 4 + (4827179/8000) * (4 * x ^ 2) ^ 7 * (1 - 4 * x ^ 2) ^ 3 + (2047407/8000) * (4 * x ^ 2) ^ 8 * (1 - 4 * x ^ 2) ^ 2 + (101779/2000) * (4 * x ^ 2) ^ 9 * (1 - 4 * x ^ 2) ^ 1 + (43/125) * (4 * x ^ 2) ^ 10 * (1 - 4 * x ^ 2) ^ 0 := by positivity
      linarith
    · rw [decicF, Set.indicator_of_notMem hx]
      norm_num
  · rw [decicF, integral_indicator measurableSet_Icc,
      integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
    show (∫ x in (-1 / 2 : ℝ)..(1 / 2), (15439/25600 + (456219/32000) * x ^ 2 + (-90517/160) * x ^ 4 + (8449287/1000) * x ^ 6 + (-4976829/100) * x ^ 8 + (508079/5) * x ^ 10)) = 1
    have hexp : (∫ x in (-1 / 2 : ℝ)..(1 / 2), (15439/25600 + (456219/32000) * x ^ 2 + (-90517/160) * x ^ 4 + (8449287/1000) * x ^ 6 + (-4976829/100) * x ^ 8 + (508079/5) * x ^ 10))
        = ∫ x in (-1 / 2 : ℝ)..(1 / 2),
            ∑ i ∈ Finset.range 11, coeffFD i * x ^ i := by
      apply intervalIntegral.integral_congr
      intro x _
      simp only [coeffFD, Finset.sum_range_succ]
      ring
    rw [hexp, White241Mu2Octic.integral_sum_monomial]
    simp only [coeffFD, Finset.sum_range_succ]
    norm_num

/-- Expansion coefficients of `f(y) f(t-y)` as a polynomial in `y`. -/
def coeffAD (t : ℝ) : ℕ → ℝ
  | 0 => 238362721/655360000 + (7043565141/819200000) * t ^ 2 + (-1397491963/4096000) * t ^ 4 + (130448541993/25600000) * t ^ 6 + (-76837262931/2560000) * t ^ 8 + (7844231681/128000) * t ^ 10
  | 1 => (-7043565141/409600000) * t + (1397491963/1024000) * t ^ 3 + (-391345625979/12800000) * t ^ 5 + (76837262931/320000) * t ^ 7 + (-7844231681/12800) * t ^ 9
  | 2 => 7043565141/409600000 + (-1888102168539/1024000000) * t ^ 2 + (87512512689/1280000) * t ^ 4 + (-23038316759997/32000000) * t ^ 6 + (3277118345787/1600000) * t ^ 8 + (231795293301/160000) * t ^ 10
  | 3 => (490610205539/512000000) * t + (-8915296677/128000) * t ^ 3 + (15328866228291/16000000) * t ^ 5 + (-83882866353/50000) * t ^ 7 + (-231795293301/16000) * t ^ 9
  | 4 => -490610205539/1024000000 + (51138299709/2560000) * t ^ 2 + (41496651721/1600000) * t ^ 4 + (-18844268244879/1600000) * t ^ 6 + (597426580179/6400) * t ^ 8 + (-45989786843/800) * t ^ 10
  | 5 => (114044001183/6400000) * t + (-1606876442759/800000) * t ^ 3 + (42376793737509/800000) * t ^ 5 + (-1596361141089/4000) * t ^ 7 + (45989786843/80) * t ^ 9
  | 6 => -38014667061/6400000 + (48116258447649/16000000) * t ^ 2 + (-1812458878923/16000) * t ^ 4 + (2327950253607363/2000000) * t ^ 6 + (-150371603781399/50000) * t ^ 8 + (4292905289673/5000) * t ^ 10
  | 7 => (-16030178069681/8000000) * t + (29420163724611/200000) * t ^ 3 + (-2370126998874789/1000000) * t ^ 5 + (32070376725387/3125) * t ^ 7 + (-4292905289673/500) * t ^ 9
  | 8 => 16030178069681/32000000 + (-189119080337517/1600000) * t ^ 2 + (674825389067907/200000) * t ^ 4 + (-2426700945185517/100000) * t ^ 6 + (411130302965811/10000) * t ^ 8 + (-2528622301491/500) * t ^ 10
  | 9 => (8685250192553/160000) * t + (-10284325315209/3125) * t ^ 3 + (2027909496475863/50000) * t ^ 5 + (-153555985585431/1250) * t ^ 7 + (2528622301491/50) * t ^ 9
  | 10 => -8685250192553/800000 + (837913649583879/400000) * t ^ 2 + (-239364321825629/5000) * t ^ 4 + (1252566592654377/5000) * t ^ 6 + (-58158312934293/250) * t ^ 8 + (258144270241/25) * t ^ 10
  | 11 => (-783593074792539/1000000) * t + (488586449432081/12500) * t ^ 3 + (-900548358901191/2500) * t ^ 5 + (80915913647712/125) * t ^ 7 + (-516288540482/5) * t ^ 9
  | 12 => 261197691597513/2000000 + (-1050681561836907/50000) * t ^ 2 + (91640631575493/250) * t ^ 4 + (-300906053877429/250) * t ^ 6 + (2323298432169/5) * t ^ 8
  | 13 => (167297829742043/25000) * t + (-161816736702621/625) * t ^ 3 + (194703917214807/125) * t ^ 5 + (-6195462485784/5) * t ^ 7
  | 14 => -23899689963149/25000 + (302168946956877/2500) * t ^ 2 + (-35400712220874/25) * t ^ 4 + (10842059350122/5) * t ^ 6
  | 15 => (-41940448053933/1250) * t + (111259381265604/125) * t ^ 3 + (-65052356100732/25) * t ^ 5
  | 16 => 41940448053933/10000 + (-184589428008843/500) * t ^ 2 + (10842059350122/5) * t ^ 4
  | 17 => (22757600713419/250) * t + (-6195462485784/5) * t ^ 3
  | 18 => -2528622301491/250 + (2323298432169/5) * t ^ 2
  | 19 => (-516288540482/5) * t
  | 20 => 258144270241/25
  | _ => 0

theorem autoconv_decicF_nonneg {t : ℝ} (ht : t ∈ Icc 0 1) :
    autoconv decicF t = gPolyD t := by
  have hcompl : ∀ y : ℝ, y ∉ Icc (t - 1 / 2) (1 / 2) →
      decicF y * decicF (t - y) = 0 := by
    intro y hy
    rw [mem_Icc, not_and_or] at hy
    rcases hy with hy | hy
    · have h1 : t - y ∉ Icc (-1 / 2) (1 / 2) := by
        intro h
        have hy' := not_le.mp hy
        linarith [h.2]
      rw [decicF, Set.indicator_of_notMem h1, mul_zero]
    · have h1 : y ∉ Icc (-1 / 2) (1 / 2) := by
        intro h
        have hy' := not_le.mp hy
        linarith [h.2]
      rw [decicF, Set.indicator_of_notMem h1, zero_mul]
  rw [autoconv_apply,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  have hcongr : (∫ y in Icc (t - 1 / 2) (1 / 2), decicF y * decicF (t - y))
      = ∫ y in Icc (t - 1 / 2) (1 / 2), (15439/25600 + (456219/32000) * y ^ 2 + (-90517/160) * y ^ 4 + (8449287/1000) * y ^ 6 + (-4976829/100) * y ^ 8 + (508079/5) * y ^ 10) * (15439/25600 + (456219/32000) * (t - y) ^ 2 + (-90517/160) * (t - y) ^ 4 + (8449287/1000) * (t - y) ^ 6 + (-4976829/100) * (t - y) ^ 8 + (508079/5) * (t - y) ^ 10) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro y hy
    have hy1 : y ∈ Icc (-1 / 2) (1 / 2) := ⟨by linarith [ht.1, hy.1], hy.2⟩
    have hy2 : t - y ∈ Icc (-1 / 2) (1 / 2) :=
      ⟨by linarith [ht.1, hy.2], by linarith [hy.1]⟩
    show decicF y * decicF (t - y) = (15439/25600 + (456219/32000) * y ^ 2 + (-90517/160) * y ^ 4 + (8449287/1000) * y ^ 6 + (-4976829/100) * y ^ 8 + (508079/5) * y ^ 10) * (15439/25600 + (456219/32000) * (t - y) ^ 2 + (-90517/160) * (t - y) ^ 4 + (8449287/1000) * (t - y) ^ 6 + (-4976829/100) * (t - y) ^ 8 + (508079/5) * (t - y) ^ 10)
    rw [decicF, Set.indicator_of_mem hy1, Set.indicator_of_mem hy2]
  rw [hcongr, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [ht.2] : t - 1 / 2 ≤ 1 / 2)]
  have hexp : (∫ y in (t - 1 / 2)..(1 / 2), (15439/25600 + (456219/32000) * y ^ 2 + (-90517/160) * y ^ 4 + (8449287/1000) * y ^ 6 + (-4976829/100) * y ^ 8 + (508079/5) * y ^ 10) * (15439/25600 + (456219/32000) * (t - y) ^ 2 + (-90517/160) * (t - y) ^ 4 + (8449287/1000) * (t - y) ^ 6 + (-4976829/100) * (t - y) ^ 8 + (508079/5) * (t - y) ^ 10))
      = ∫ y in (t - 1 / 2)..(1 / 2),
          ∑ i ∈ Finset.range 21, coeffAD t i * y ^ i := by
    apply intervalIntegral.integral_congr
    intro y _
    simp only [coeffAD, Finset.sum_range_succ]
    ring
  rw [hexp, White241Mu2Octic.integral_sum_monomial]
  simp only [coeffAD, Finset.sum_range_succ]
  unfold gPolyD
  ring

theorem autoconv_decicF_nonpos {t : ℝ} (ht : t ∈ Icc (-1) 0) :
    autoconv decicF t = gPolyD (-t) := by
  have hcompl : ∀ y : ℝ, y ∉ Icc (-1 / 2) (t + 1 / 2) →
      decicF y * decicF (t - y) = 0 := by
    intro y hy
    rw [mem_Icc, not_and_or] at hy
    rcases hy with hy | hy
    · have h1 : y ∉ Icc (-1 / 2) (1 / 2) := by
        intro h
        have hy' := not_le.mp hy
        linarith [h.1]
      rw [decicF, Set.indicator_of_notMem h1, zero_mul]
    · have h1 : t - y ∉ Icc (-1 / 2) (1 / 2) := by
        intro h
        have hy' := not_le.mp hy
        linarith [h.1]
      rw [decicF, Set.indicator_of_notMem h1, mul_zero]
  rw [autoconv_apply,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  have hcongr : (∫ y in Icc (-1 / 2) (t + 1 / 2), decicF y * decicF (t - y))
      = ∫ y in Icc (-1 / 2) (t + 1 / 2), (15439/25600 + (456219/32000) * y ^ 2 + (-90517/160) * y ^ 4 + (8449287/1000) * y ^ 6 + (-4976829/100) * y ^ 8 + (508079/5) * y ^ 10) * (15439/25600 + (456219/32000) * (t - y) ^ 2 + (-90517/160) * (t - y) ^ 4 + (8449287/1000) * (t - y) ^ 6 + (-4976829/100) * (t - y) ^ 8 + (508079/5) * (t - y) ^ 10) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro y hy
    have hy1 : y ∈ Icc (-1 / 2) (1 / 2) := ⟨hy.1, by linarith [ht.2, hy.2]⟩
    have hy2 : t - y ∈ Icc (-1 / 2) (1 / 2) :=
      ⟨by linarith [hy.2], by linarith [ht.2, hy.1]⟩
    show decicF y * decicF (t - y) = (15439/25600 + (456219/32000) * y ^ 2 + (-90517/160) * y ^ 4 + (8449287/1000) * y ^ 6 + (-4976829/100) * y ^ 8 + (508079/5) * y ^ 10) * (15439/25600 + (456219/32000) * (t - y) ^ 2 + (-90517/160) * (t - y) ^ 4 + (8449287/1000) * (t - y) ^ 6 + (-4976829/100) * (t - y) ^ 8 + (508079/5) * (t - y) ^ 10)
    rw [decicF, Set.indicator_of_mem hy1, Set.indicator_of_mem hy2]
  rw [hcongr, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [ht.1] : (-1 / 2 : ℝ) ≤ t + 1 / 2)]
  have hexp : (∫ y in (-1 / 2)..(t + 1 / 2), (15439/25600 + (456219/32000) * y ^ 2 + (-90517/160) * y ^ 4 + (8449287/1000) * y ^ 6 + (-4976829/100) * y ^ 8 + (508079/5) * y ^ 10) * (15439/25600 + (456219/32000) * (t - y) ^ 2 + (-90517/160) * (t - y) ^ 4 + (8449287/1000) * (t - y) ^ 6 + (-4976829/100) * (t - y) ^ 8 + (508079/5) * (t - y) ^ 10))
      = ∫ y in (-1 / 2)..(t + 1 / 2),
          ∑ i ∈ Finset.range 21, coeffAD t i * y ^ i := by
    apply intervalIntegral.integral_congr
    intro y _
    simp only [coeffAD, Finset.sum_range_succ]
    ring
  rw [hexp, White241Mu2Octic.integral_sum_monomial]
  simp only [coeffAD, Finset.sum_range_succ]
  unfold gPolyD
  ring

/-- Coefficients of `(gPolyD t)^2`, by power of `t`. -/
def coeffG2D : ℕ → ℝ
  | 0 => 2909356097242754184601/1211562056250000000000
  | 1 => -3851582706422507/38847656250000
  | 2 => 706630305646138151/248625000000000
  | 3 => -69674025755255319431/1243125000000000
  | 4 => 14569223791321486351627/17403750000000000
  | 5 => -422407871786611328386597/43509375000000000
  | 6 => 4550598249662021892826009/52211250000000000
  | 7 => -1230598272808236178865783/2030437500000000
  | 8 => 366827226450103758205099/111562500000000
  | 9 => -1100144722462825867556780557/78316875000000000
  | 10 => 4690864002127304386943323/98437500000000
  | 11 => -124862621883910801599322203/966875000000000
  | 12 => 2209005021617779198958593/7875000000000
  | 13 => -27632207382325590331597734409/56562187500000000
  | 14 => 609190879259022502064655463/895781250000000
  | 15 => -272341224697567271242105399/362578125000000
  | 16 => 4617043248121141144642899/7109375000000
  | 17 => -424192352390811177029884471/986212500000000
  | 18 => 33244650939844113932167963903/156633750000000000
  | 19 => -33995313804965461744549589/435093750000000
  | 20 => 53352886904366817800311379/2175468750000000
  | 21 => -1423974292190425460122627/351421875000000
  | 22 => -656996526068292000163249/72515625000000
  | 23 => 1388498885422124992417/159375000000
  | 24 => 1508967859690334997969167/326320312500000
  | 25 => -171125116968250426267/14875000000
  | 26 => 2239211668125954915812381/628468750000000
  | 27 => 4630749869354520769/787500000
  | 28 => -2905305878379361357673641/507609375000000
  | 29 => -888888225848337/3500000
  | 30 => 2046601896158214135803359/652640625000000
  | 31 => -2839586972651/5250
  | 32 => -58498789539359652307/34863281250
  | 33 => 0
  | 34 => 1655862010491608419863/1264375000000
  | 35 => 0
  | 36 => -193446095987115257/267750000
  | 37 => 0
  | 38 => 1204865352103699/4375000
  | 39 => 0
  | 40 => -11331974017793/175000
  | 41 => 0
  | 42 => 31235456699161/4410000
  | _ => 0

set_option maxHeartbeats 6400000 in
theorem energy_decicF : energy decicF = 59498424346652682120390662899/103026745486901486250000000000 := by
  have hIntNeg : IntervalIntegrable (fun t => (autoconv decicF t) ^ 2)
      volume (-1) 0 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
      ((integrableOn_autoconv_sq admissible_decicF).mono_set
        (Icc_subset_Icc (by norm_num) (by norm_num)))
  have hIntPos : IntervalIntegrable (fun t => (autoconv decicF t) ^ 2)
      volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
      ((integrableOn_autoconv_sq admissible_decicF).mono_set
        (Icc_subset_Icc (by norm_num) (by norm_num)))
  have hsplit : energy decicF
      = (∫ t in (-1 : ℝ)..0, (autoconv decicF t) ^ 2)
        + ∫ t in (0 : ℝ)..1, (autoconv decicF t) ^ 2 := by
    rw [energy, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← intervalIntegral.integral_add_adjacent_intervals hIntNeg hIntPos]
  have hpos : (∫ t in (0 : ℝ)..1, (autoconv decicF t) ^ 2) = 59498424346652682120390662899/206053490973802972500000000000 := by
    have hcongr : (∫ t in (0 : ℝ)..1, (autoconv decicF t) ^ 2)
        = ∫ t in (0 : ℝ)..1, (gPolyD t) ^ 2 := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (by norm_num)] at ht
      show (autoconv decicF t) ^ 2 = (gPolyD t) ^ 2
      rw [autoconv_decicF_nonneg ht]
    rw [hcongr]
    have hexp : (∫ t in (0 : ℝ)..1, (gPolyD t) ^ 2)
        = ∫ t in (0 : ℝ)..1,
            ∑ i ∈ Finset.range 43, coeffG2D i * t ^ i := by
      apply intervalIntegral.integral_congr
      intro t _
      simp only [coeffG2D, Finset.sum_range_succ]
      unfold gPolyD
      ring
    rw [hexp, White241Mu2Octic.integral_sum_monomial]
    simp only [coeffG2D, Finset.sum_range_succ]
    norm_num
  have hneg : (∫ t in (-1 : ℝ)..0, (autoconv decicF t) ^ 2) = 59498424346652682120390662899/206053490973802972500000000000 := by
    have hcongr : (∫ t in (-1 : ℝ)..0, (autoconv decicF t) ^ 2)
        = ∫ t in (-1 : ℝ)..0, (gPolyD (-t)) ^ 2 := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (by norm_num)] at ht
      show (autoconv decicF t) ^ 2 = (gPolyD (-t)) ^ 2
      rw [autoconv_decicF_nonpos ht]
    have hsymm : (∫ t in (-1 : ℝ)..0, (gPolyD (-t)) ^ 2)
        = ∫ t in (0 : ℝ)..1, (gPolyD t) ^ 2 := by
      have h := intervalIntegral.integral_comp_neg
        (a := (-1 : ℝ)) (b := (0 : ℝ)) (f := fun t => (gPolyD t) ^ 2)
      simpa using h
    have hcongr' : (∫ t in (0 : ℝ)..1, (autoconv decicF t) ^ 2)
        = ∫ t in (0 : ℝ)..1, (gPolyD t) ^ 2 := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (by norm_num)] at ht
      show (autoconv decicF t) ^ 2 = (gPolyD t) ^ 2
      rw [autoconv_decicF_nonneg ht]
    rw [hcongr, hsymm, ← hcongr']
    exact hpos
  rw [hsplit, hneg, hpos]
  norm_num

theorem mu2sqBounded_bracket_decic :
    1 / 2 ≤ mu2sqBounded
      ∧ mu2sqBounded ≤ 59498424346652682120390662899/103026745486901486250000000000
      ∧ (59498424346652682120390662899/103026745486901486250000000000 : ℝ) < 106861964042014278654886933/184636539772268663439360000 := by
  refine ⟨mu2sqBounded_mem.1, ?_, by norm_num⟩
  have h := csInf_le (s := {E | ∃ f, Admissible f ∧ E = energy f})
    ⟨1 / 2, by rintro E ⟨f, hf, rfl⟩; exact half_le_energy hf⟩
    ⟨decicF, admissible_decicF, rfl⟩
  rwa [energy_decicF] at h

theorem decic_energy_direction :
    (1 / 2 : ℝ) < 4 / 7
      ∧ (4 / 7 : ℝ) < 0.574636066
      ∧ (0.574636066 : ℝ) < 0.574642912
      ∧ (0.574642912 : ℝ) < 59498424346652682120390662899/103026745486901486250000000000
      ∧ (59498424346652682120390662899/103026745486901486250000000000 : ℝ) < 106861964042014278654886933/184636539772268663439360000
      ∧ (106861964042014278654886933/184636539772268663439360000 : ℝ) < 231417857351469731 / 398239733219328000
      ∧ (231417857351469731 : ℝ) / 398239733219328000
          < 3821180009 / 6518191680
      ∧ (3821180009 : ℝ) / 6518191680 < 3 / 5 := by
  norm_num

end

#print axioms White241Mu2Decic.admissible_decicF
#print axioms White241Mu2Decic.autoconv_decicF_nonneg
#print axioms White241Mu2Decic.autoconv_decicF_nonpos
#print axioms White241Mu2Decic.energy_decicF
#print axioms White241Mu2Decic.mu2sqBounded_bracket_decic
#print axioms White241Mu2Decic.decic_energy_direction

end White241Mu2Decic
