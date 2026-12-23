/-
Erdős #241 — γ-parameterized §6 assembly toward White's constant.

Label: THEOREM (conditional/internal).  Green's §6 interval assembly
(`GreenB3IntervalAssembly`, classical Green 2001) is parameterized by
the smoothing constant `γ`: the only Green-specific number in the
assembly is `γ = 1/7`, entering solely through the Theorem-12 ledger
hypothesis.  Everything else (Lemma 16 upper bound, interval Lemma 14,
parameter choice `greenU/greenV/greenX`, mixed-moment comparison) is
γ-independent.  The error shape `2048 * thm12Error` is inherited from
Green's test function `p`; a White smoothing certificate must supply
the ledger below in this shape, or the error term must be re-derived
for White's test function — that certificate is the EXACT WALL, and
is NOT proved here.  No White bound is claimed unconditionally.

Constant map (checker `check_white_gamma.py`, exact rationals):
`c(γ) = (1+γ)/2`, cube constant `4/(1+γ) = 2/c(γ)`, both monotone in
the right direction, so `γ ≥ 0.149272132 ⟺ c(γ) ≥ 0.574636066`
(White 2024, published, not ours).  Green's `γ > 1/7` gives `c = 4/7`,
strictly below the White threshold (falsifier control below).
-/
import GreenB3IntervalAssembly
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

open Finset Real Filter
open scoped ComplexConjugate Topology Asymptotics

namespace White241Gamma

open Green241Parseval Green241Assembly Green241Fourier Green241B3Interval

noncomputable section

/-- The γ-ledger: Theorem-12-shaped low-energy lower bound with
smoothing constant `γ`, in Green's error shape.  For `γ = 1/7` this is
proved (`Green241Assembly.thm12_ledger`); for `γ ≥ 0.149272132` it is
exactly White's smoothing certificate — the open wall. -/
def GammaLedger (γ : ℝ) : Prop :=
  ∀ (N v X : ℕ) (_ : NeZero (2 * N + v)) (f : ZMod (2 * N + v) → ℂ),
    0 < N → 0 < v → 4 ∣ v → 0 < X → 2 * X < 2 * N + v →
    SupportedMass N v f →
    γ * (N : ℝ) ^ 4 * (1 - 2048 * thm12Error N v X) ≤
      lowEnergy N v X f

lemma lowEnergy_indicator_of_scaled_gamma {γ : ℝ} {N v X : ℕ} [NeZero (2 * N + v)]
    (hN : 0 < N) {A : Finset ℕ} (hne : A.Nonempty)
    (hE : γ * (N : ℝ) ^ 4 * (1 - 2048 * thm12Error N v X) ≤
      lowEnergy N v X (scaledInd N v A)) :
    γ * (A.card : ℝ) ^ 4 * (1 - 2048 * thm12Error N v X) ≤
      lowEnergy N v X (indicatorZMod (2 * N + v) A) := by
  have hcard : (A.card : ℝ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr hne).ne'
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [lowEnergy_scaledInd hne] at hE
  have hscale : 0 < ((A.card : ℝ) / N) ^ 4 := by positivity
  have := mul_le_mul_of_nonneg_left hE hscale.le
  have hleft :
      ((A.card : ℝ) / N) ^ 4 *
          (γ * (N : ℝ) ^ 4 * (1 - 2048 * thm12Error N v X)) =
        γ * (A.card : ℝ) ^ 4 * (1 - 2048 * thm12Error N v X) := by
    field_simp [hN0]
  have hright :
      ((A.card : ℝ) / N) ^ 4 *
          (((N : ℝ) / A.card) ^ 4 *
            lowEnergy N v X (indicatorZMod (2 * N + v) A)) =
        lowEnergy N v X (indicatorZMod (2 * N + v) A) := by
    field_simp [hN0, hcard]
  rwa [hleft, hright] at this

lemma mixedMoment_lower_gamma {γ : ℝ} {N v u X : ℕ} [NeZero (2 * N + v)]
    (hN : 0 < N) (hv : 0 < v) (hu : 0 < u) (huv : u < v) (hX : 0 < X)
    (hX2 : 2 * X < 2 * N + v) {A : Finset ℕ} (hA : A ⊆ Icc 1 N)
    {ε δ : ℝ} (hε : π * X * u / N ≤ ε) (hε1 : ε < 1) (hδ : δ ≤ 1)
    (hE : γ * (A.card : ℝ) ^ 4 * (1 - δ) ≤
      lowEnergy N v X (indicatorZMod (2 * N + v) A)) :
    (A.card : ℝ) ^ 4 * (u : ℝ) ^ 2 *
        (1 + (1 - ε) ^ 2 * (γ * (1 - δ))) ≤
      mixedMoment N v u A := by
  have huM : u < 2 * N + v := by omega
  have hpart := freq_partition (N := N) (v := v) (X := X)
    (fun r =>
      ‖fhat (indicatorZMod (2 * N + v) A) r‖ ^ 4 *
        ‖fhat (intervalInd (2 * N + v) u) r‖ ^ 2)
  unfold mixedMoment
  rw [hpart]
  have h0 :
      ‖fhat (indicatorZMod (2 * N + v) A) 0‖ ^ 4 *
          ‖fhat (intervalInd (2 * N + v) u) 0‖ ^ 2 =
        (A.card : ℝ) ^ 4 * (u : ℝ) ^ 2 := by
    rw [fhat_indicator_zero hv hA, fhat_interval_zero huM]
    simp
  have hI : ∀ r ∈ freqLE N v X,
      (u : ℝ) * (1 - ε) ≤ ‖fhat (intervalInd (2 * N + v) u) r‖ := by
    intro r hr
    have hr' : absFreq r ≤ X := (mem_filter.mp hr).2.2
    have h14 := lemma14_interval hN hu huv hX hr'
    have hrew : π * X * (u : ℝ) ^ 2 / N = (u : ℝ) * (π * X * u / N) := by ring
    have huℝ : (0 : ℝ) ≤ u := by positivity
    have : π * X * (u : ℝ) ^ 2 / N ≤ (u : ℝ) * ε := by
      rw [hrew]
      exact mul_le_mul_of_nonneg_left hε huℝ
    have : (u : ℝ) - π * X * (u : ℝ) ^ 2 / N ≥ (u : ℝ) * (1 - ε) := by
      linarith
    linarith
  have hpos : 0 ≤ (u : ℝ) * (1 - ε) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hε1.le)
  have hsq : ∀ r ∈ freqLE N v X,
      ((u : ℝ) * (1 - ε)) ^ 2 ≤
        ‖fhat (intervalInd (2 * N + v) u) r‖ ^ 2 := by
    intro r hr
    exact pow_le_pow_left₀ hpos (hI r hr) 2
  have hsum :
      ∑ r ∈ freqLE N v X,
          ‖fhat (indicatorZMod (2 * N + v) A) r‖ ^ 4 *
            ((u : ℝ) * (1 - ε)) ^ 2 ≤
        ∑ r ∈ freqLE N v X,
          ‖fhat (indicatorZMod (2 * N + v) A) r‖ ^ 4 *
            ‖fhat (intervalInd (2 * N + v) u) r‖ ^ 2 := by
    refine sum_le_sum ?_
    intro r hr
    exact mul_le_mul_of_nonneg_left (hsq r hr) (by positivity)
  have hEfreq :=
    lowEnergy_eq_freqLE (N := N) (v := v) hX2
      (fun x => indicator_im (2 * N + v) A x)
  have hlowE : 0 ≤ (1 - δ) := sub_nonneg.mpr hδ
  have hmulE :
      ((u : ℝ) * (1 - ε)) ^ 2 *
          (γ * (A.card : ℝ) ^ 4 * (1 - δ)) ≤
        ∑ r ∈ freqLE N v X,
          ‖fhat (indicatorZMod (2 * N + v) A) r‖ ^ 4 *
            ‖fhat (intervalInd (2 * N + v) u) r‖ ^ 2 := by
    have h1 :
        ((u : ℝ) * (1 - ε)) ^ 2 *
            lowEnergy N v X (indicatorZMod (2 * N + v) A) ≤
          ∑ r ∈ freqLE N v X,
            ‖fhat (indicatorZMod (2 * N + v) A) r‖ ^ 4 *
              ‖fhat (intervalInd (2 * N + v) u) r‖ ^ 2 := by
      rw [hEfreq, mul_sum]
      convert hsum using 2
      ring
    have h2 := mul_le_mul_of_nonneg_left hE (sq_nonneg ((u : ℝ) * (1 - ε)))
    exact h2.trans h1
  have htail :
      0 ≤ ∑ r ∈ freqGT N v X,
          ‖fhat (indicatorZMod (2 * N + v) A) r‖ ^ 4 *
            ‖fhat (intervalInd (2 * N + v) u) r‖ ^ 2 :=
    sum_nonneg fun _ _ => by positivity
  have hrearr :
      (A.card : ℝ) ^ 4 * (u : ℝ) ^ 2 *
          (1 + (1 - ε) ^ 2 * (γ * (1 - δ))) =
        (A.card : ℝ) ^ 4 * (u : ℝ) ^ 2 +
          ((u : ℝ) * (1 - ε)) ^ 2 *
            (γ * (A.card : ℝ) ^ 4 * (1 - δ)) := by
    ring
  rw [h0, hrearr]
  linarith [hmulE, htail]

lemma card_cube_le_of_assembly_gamma {γ : ℝ} {N v u X : ℕ} [NeZero (2 * N + v)]
    (hN : 0 < N) (hv : 0 < v) (hu : 0 < u) (huv : u < v) (hX : 0 < X)
    (hX2 : 2 * X < 2 * N + v) {A : Finset ℕ}
    (hA : A ⊆ Icc 1 N) (hB : Erdos241Counting.IsBr 3 A)
    (hne : A.Nonempty)
    {ε : ℝ} (hε : π * X * u / N ≤ ε) (hε1 : ε < 1)
    (hδ : 2048 * thm12Error N v X ≤ 1)
    (hledger :
      γ * (N : ℝ) ^ 4 * (1 - 2048 * thm12Error N v X) ≤
        lowEnergy N v X (scaledInd N v A)) :
    (A.card : ℝ) ^ 3 *
        (1 + (1 - ε) ^ 2 * (γ * (1 - 2048 * thm12Error N v X))) ≤
      ((2 * N + v : ℕ) : ℝ) * 2 *
        (1 + (A.card : ℝ) ^ 2 / u) := by
  have hE := lowEnergy_indicator_of_scaled_gamma hN hne hledger
  have hlow := mixedMoment_lower_gamma hN hv hu huv hX hX2 hA hε hε1 hδ hE
  have hupp := mixedMoment_upper hv huv hA hB
  have hcmp := hlow.trans hupp
  have huℝ : (0 : ℝ) < u := by exact_mod_cast hu
  have hcard : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr hne
  have hden : 0 < (u : ℝ) ^ 2 := by positivity
  have hdiv := div_le_div_of_nonneg_right hcmp hden.le
  have hL :
      ((A.card : ℝ) ^ 4 * (u : ℝ) ^ 2 *
          (1 + (1 - ε) ^ 2 * (γ * (1 - 2048 * thm12Error N v X)))) /
          (u : ℝ) ^ 2 =
        (A.card : ℝ) ^ 4 *
          (1 + (1 - ε) ^ 2 * (γ * (1 - 2048 * thm12Error N v X))) := by
    field_simp [huℝ.ne']
  have hR :
      (((2 * N + v : ℕ) : ℝ) *
          (2 * A.card * (u ^ 2 + A.card ^ 2 * u) : ℕ) : ℝ) / (u : ℝ) ^ 2 =
        ((2 * N + v : ℕ) : ℝ) * 2 * A.card *
          (1 + (A.card : ℝ) ^ 2 / u) := by
    push_cast
    field_simp [huℝ.ne']
  rw [hL, hR] at hdiv
  have hmul := mul_le_mul_of_nonneg_right hdiv (inv_nonneg.mpr hcard.le)
  have hsimp :
      (A.card : ℝ) ^ 4 *
          (1 + (1 - ε) ^ 2 * (γ * (1 - 2048 * thm12Error N v X))) *
          (A.card : ℝ)⁻¹ =
        (A.card : ℝ) ^ 3 *
          (1 + (1 - ε) ^ 2 * (γ * (1 - 2048 * thm12Error N v X))) := by
    field_simp [hcard.ne']
  have hsimpR :
      ((2 * N + v : ℕ) : ℝ) * 2 * A.card *
          (1 + (A.card : ℝ) ^ 2 / u) * (A.card : ℝ)⁻¹ =
        ((2 * N + v : ℕ) : ℝ) * 2 * (1 + (A.card : ℝ) ^ 2 / u) := by
    field_simp [hcard.ne']
  rwa [hsimp, hsimpR] at hmul


lemma card_cube_bound_eventually_gamma {γ : ℝ} (hγ : 0 ≤ γ)
    (hledgerAll :
      ∀ (N v X : ℕ) (_ : NeZero (2 * N + v)) (f : ZMod (2 * N + v) → ℂ),
        0 < N → 0 < v → 4 ∣ v → 0 < X → 2 * X < 2 * N + v →
        SupportedMass N v f →
        γ * (N : ℝ) ^ 4 * (1 - 2048 * thm12Error N v X) ≤
          lowEnergy N v X f) :
    ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Icc 1 N → Erdos241Counting.IsBr 3 A →
      (A.card : ℝ) ^ 3 ≤
        ((2 * N + greenV N : ℕ) : ℝ) * 2 *
            (1 + (A.card : ℝ) ^ 2 / greenU N) /
          (1 + (1 - π * greenX N * greenU N / N) ^ 2 *
            (γ * (1 - 2048 * thm12Error N (greenV N) (greenX N)))) := by
  filter_upwards [eventually_green_hypotheses, eventually_small_errors]
    with N hhyp hsmall
  intro A hA hB
  obtain ⟨hNpos, _, hV, hV4, hX, hX2, hU, huv, _, _, _⟩ := hhyp
  obtain ⟨hε, hδ⟩ := hsmall
  by_cases hne : A.Nonempty
  · have : NeZero (2 * N + greenV N) := ⟨by omega⟩
    have hmass := supportedMass_scaledInd hNpos hV hA hne
    have hledger := hledgerAll N (greenV N) (greenX N) this
      (scaledInd N (greenV N) A) hNpos hV hV4 hX hX2 hmass
    have hε1 : π * greenX N * greenU N / (N : ℝ) < 1 := lt_trans hε (by norm_num)
    have hδ1 : 2048 * thm12Error N (greenV N) (greenX N) ≤ 1 :=
      le_of_lt (lt_trans hδ (by norm_num))
    have hfin := card_cube_le_of_assembly_gamma hNpos hV hU huv hX hX2 hA hB hne
      (le_rfl) hε1 hδ1 hledger
    have hden :
        0 < 1 + (1 - π * greenX N * greenU N / N) ^ 2 *
          (γ * (1 - 2048 * thm12Error N (greenV N) (greenX N))) := by
      have hprod : 0 ≤ (1 - π * greenX N * greenU N / N) ^ 2 *
          (γ * (1 - 2048 * thm12Error N (greenV N) (greenX N))) :=
        mul_nonneg (sq_nonneg _) (mul_nonneg hγ (by linarith))
      linarith
    exact (le_div_iff₀ hden).mpr hfin
  · have : A = ∅ := not_nonempty_iff_eq_empty.mp hne
    subst this
    have hden :
        0 < 1 + (1 - π * greenX N * greenU N / N) ^ 2 *
          (γ * (1 - 2048 * thm12Error N (greenV N) (greenX N))) := by
      have hprod : 0 ≤ (1 - π * greenX N * greenU N / N) ^ 2 *
          (γ * (1 - 2048 * thm12Error N (greenV N) (greenX N))) :=
        mul_nonneg (sq_nonneg _) (mul_nonneg hγ (by linarith))
      linarith
    have hnum : (0 : ℝ) ≤ ((2 * N + greenV N : ℕ) : ℝ) * 2 := by positivity
    simpa using div_nonneg hnum hden.le

lemma tendsto_assembly_ratio_gamma {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun N : ℕ =>
      ((2 * N + greenV N : ℕ) : ℝ) * 2 *
          (1 + (18 * N : ℝ) ^ ((2 : ℝ) / 3) / greenU N) /
        (1 + (1 - π * greenX N * greenU N / N) ^ 2 *
          (γ * (1 - 2048 * thm12Error N (greenV N) (greenX N)))) /
        N) atTop (𝓝 (4 / (1 + γ))) := by
  have hV : Tendsto (fun N : ℕ => (greenV N : ℝ) / N) atTop (𝓝 0) := by
    have hbound : ∀ᶠ N : ℕ in atTop,
        0 ≤ (greenV N : ℝ) / N ∧
          (greenV N : ℝ) / N ≤ 4 * (N : ℝ) ^ (-(1 / 8 : ℝ)) := by
      filter_upwards [eventually_one_le] with N hN
      have hNpos : 0 < N := lt_of_lt_of_le (by norm_num) hN
      have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
      constructor
      · positivity
      · have := div_le_div_of_nonneg_right (greenV_le hN) hNR.le
        have hr : 4 * (N : ℝ) ^ (7 / 8 : ℝ) / N =
            4 * (N : ℝ) ^ (-(1 / 8 : ℝ)) := by
          rw [mul_div_assoc, ← Real.rpow_sub_one hNR.ne']
          norm_num
        exact this.trans_eq hr
    have hlim := (tendsto_nat_rpow_neg (α := (1 / 8 : ℝ)) (by norm_num)).const_mul (4 : ℝ)
    refine squeeze_zero' ?_ ?_ (by simpa using hlim)
    · exact hbound.mono fun _ hN => hN.1
    · refine hbound.mono fun N hN => ?_
      convert hN.2 using 1
      norm_num
  have hε := tendsto_interval_error
  have hδ := tendsto_thm12Error_params
  have hU := tendsto_card_sq_div_u
  have hnum :
      Tendsto (fun N : ℕ =>
        ((2 * N + greenV N : ℕ) : ℝ) / N * 2 *
          (1 + (18 * N : ℝ) ^ ((2 : ℝ) / 3) / greenU N))
        atTop (𝓝 (4)) := by
    have hM : Tendsto (fun N : ℕ => ((2 * N + greenV N : ℕ) : ℝ) / N)
        atTop (𝓝 2) := by
      have : ∀ᶠ N : ℕ in atTop,
          ((2 * N + greenV N : ℕ) : ℝ) / N = 2 + (greenV N : ℝ) / N := by
        filter_upwards [eventually_one_le] with N hN
        have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
        push_cast
        field_simp [hNR]
      refine (Tendsto.congr' (this.mono fun N hN => hN.symm) ?_)
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).add hV
    have hfac : Tendsto (fun N : ℕ =>
        1 + (18 * N : ℝ) ^ ((2 : ℝ) / 3) / greenU N) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hU
    convert (hM.mul_const 2).mul hfac using 1
    ring
  have hden :
      Tendsto (fun N : ℕ =>
        1 + (1 - π * greenX N * greenU N / N) ^ 2 *
          (γ * (1 - 2048 * thm12Error N (greenV N) (greenX N))))
        atTop (𝓝 (1 + γ)) := by
    have h1ε : Tendsto (fun N : ℕ => 1 - π * greenX N * greenU N / N)
        atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hε
    have h1δ : Tendsto (fun N : ℕ =>
        1 - 2048 * thm12Error N (greenV N) (greenX N)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hδ.const_mul 2048)
    have := ((h1ε.pow 2).mul (h1δ.const_mul γ)).const_add 1
    convert this using 1
    ring
  have hden0 : (1 + γ : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have := hnum.div hden hden0
  have hrew : ∀ᶠ N : ℕ in atTop,
      ((2 * N + greenV N : ℕ) : ℝ) * 2 *
          (1 + (18 * N : ℝ) ^ ((2 : ℝ) / 3) / greenU N) /
        (1 + (1 - π * greenX N * greenU N / N) ^ 2 *
          (γ * (1 - 2048 * thm12Error N (greenV N) (greenX N)))) /
        N =
      (((2 * N + greenV N : ℕ) : ℝ) / N * 2 *
          (1 + (18 * N : ℝ) ^ ((2 : ℝ) / 3) / greenU N)) /
        (1 + (1 - π * greenX N * greenU N / N) ^ 2 *
          (γ * (1 - 2048 * thm12Error N (greenV N) (greenX N)))) := by
    filter_upwards [eventually_one_le] with N hN
    have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    field_simp [hNR]
  exact Tendsto.congr' (hrew.mono fun N hN => hN.symm) this

theorem gammaAssembly {γ : ℝ} (hγ : 0 < γ) (hledger : GammaLedger γ) :
    Erdos241Counting.GreenWhiteInput ((1 + γ) / 2) := by
  -- The landed ledger is the hypothesis; the argument below uses it only
  -- through the scaled indicator, which satisfies `SupportedMass`.
  have hratio := tendsto_assembly_ratio_gamma hγ
  have hcube := card_cube_bound_eventually_gamma hγ.le hledger
  -- Build the little-o error from the ratio tending to `7/2`.
  let ratio : ℕ → ℝ := fun N =>
    ((2 * N + greenV N : ℕ) : ℝ) * 2 *
        (1 + (18 * N : ℝ) ^ ((2 : ℝ) / 3) / greenU N) /
      (1 + (1 - π * greenX N * greenU N / N) ^ 2 *
        (γ * (1 - 2048 * thm12Error N (greenV N) (greenX N)))) /
      N
  have hratio' : Tendsto ratio atTop (𝓝 (4 / (1 + γ))) := hratio
  let η : ℕ → ℝ := fun N => max (ratio N / (4 / (1 + γ)) - 1) 0
  have hη : Tendsto η atTop (𝓝 0) := by
    have hdiv : Tendsto (fun N => ratio N / (4 / (1 + γ))) atTop (𝓝 1) := by
      have hcne : (4 / (1 + γ) : ℝ) ≠ 0 :=
        div_ne_zero (by norm_num) (by linarith)
      simpa [div_self hcne] using hratio'.div_const (4 / (1 + γ))
    have hsub : Tendsto (fun N => ratio N / (4 / (1 + γ)) - 1) atTop (𝓝 0) := by
      simpa using hdiv.sub_const 1
    have hmax : Tendsto (fun N => max (ratio N / (4 / (1 + γ)) - 1) 0) atTop (𝓝 0) :=
      hsub.max tendsto_const_nhds
    simpa [η] using hmax
  let ε : ℕ → ℝ := fun N =>
    (4 / (1 + γ) : ℝ) ^ ((1 : ℝ) / 3) * ((1 + η N) ^ ((1 : ℝ) / 3) - 1)
  have hεo : ε =o[atTop] (fun _ => (1 : ℝ)) := by
    have hη1 : Tendsto (fun N => 1 + η N) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hη
    have hroot : Tendsto (fun N => (1 + η N) ^ ((1 : ℝ) / 3)) atTop (𝓝 1) := by
      have := Filter.Tendsto.rpow_const (p := ((1 : ℝ) / 3)) hη1
        (Or.inl (by norm_num : (1 : ℝ) ≠ 0))
      simpa using this
    have hsub : Tendsto (fun N => (1 + η N) ^ ((1 : ℝ) / 3) - 1) atTop (𝓝 0) := by
      simpa using hroot.sub_const 1
    have hεt : Tendsto ε atTop (𝓝 0) := by
      simpa [ε] using hsub.const_mul ((4 / (1 + γ) : ℝ) ^ ((1 : ℝ) / 3))
    exact (Asymptotics.isLittleO_one_iff ℝ).2 hεt
  refine ⟨ε, hεo, ?_⟩
  filter_upwards [hcube, eventually_green_hypotheses, eventually_small_errors,
    hratio'.eventually (Metric.ball_mem_nhds (4 / (1 + γ)) (half_pos (show (0 : ℝ) < 4 / (1 + γ) from div_pos (by norm_num) (by linarith))))]
    with N hbound hhyp hsmall hball
  obtain ⟨A, hA, hB, hcard⟩ := Erdos241Counting.exists_maximizer N 3
  have hNpos : 0 < N := hhyp.1
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hratio_pos : 0 < ratio N := by
    have hc : (0 : ℝ) < 4 / (1 + γ) := div_pos (by norm_num) (by linarith)
    have : ratio N ∈ Metric.ball (4 / (1 + γ)) ((4 / (1 + γ)) / 2) := hball
    have := Metric.mem_ball.mp this
    have : |(ratio N) - 4 / (1 + γ)| < (4 / (1 + γ)) / 2 := by
      simpa [Real.dist_eq] using this
    linarith [abs_lt.mp this]
  -- Every candidate is bounded by the uniform ratio.
  have hA3 : (A.card : ℝ) ^ 3 ≤ ratio N * N := by
    by_cases hne : A.Nonempty
    · have h1 := hbound A hA hB
      have hsq := card_sq_le_of_cube hA hB hhyp.2.1
      have hUpos : (0 : ℝ) < greenU N := by exact_mod_cast hhyp.2.2.2.2.2.2.1
      have hmono :
          (A.card : ℝ) ^ 2 / greenU N ≤
            (18 * N : ℝ) ^ ((2 : ℝ) / 3) / greenU N :=
        div_le_div_of_nonneg_right hsq hUpos.le
      have hdenpos :
          0 < 1 + (1 - π * greenX N * greenU N / N) ^ 2 *
            (γ * (1 - 2048 * thm12Error N (greenV N) (greenX N))) := by
        have hε' : π * greenX N * greenU N / N < 1 / 2 := hsmall.1
        have hδ' : 2048 * thm12Error N (greenV N) (greenX N) < 1 / 2 := hsmall.2
        have hprod : 0 ≤ (1 - π * greenX N * greenU N / N) ^ 2 *
            (γ * (1 - 2048 * thm12Error N (greenV N) (greenX N))) :=
          mul_nonneg (sq_nonneg _) (mul_nonneg hγ.le (by linarith))
        linarith
      have hle :
          ((2 * N + greenV N : ℕ) : ℝ) * 2 *
              (1 + (A.card : ℝ) ^ 2 / greenU N) /
            (1 + (1 - π * greenX N * greenU N / N) ^ 2 *
              (γ * (1 - 2048 * thm12Error N (greenV N) (greenX N)))) ≤
            ratio N * N := by
        have hnum :
            ((2 * N + greenV N : ℕ) : ℝ) * 2 *
                (1 + (A.card : ℝ) ^ 2 / greenU N) ≤
              ((2 * N + greenV N : ℕ) : ℝ) * 2 *
                (1 + (18 * N : ℝ) ^ ((2 : ℝ) / 3) / greenU N) := by
          gcongr
        have := div_le_div_of_nonneg_right hnum hdenpos.le
        have hratio_eq : ratio N * N =
            ((2 * N + greenV N : ℕ) : ℝ) * 2 *
                (1 + (18 * N : ℝ) ^ ((2 : ℝ) / 3) / greenU N) /
              (1 + (1 - π * greenX N * greenU N / N) ^ 2 *
                (γ * (1 - 2048 * thm12Error N (greenV N) (greenX N)))) := by
          unfold ratio
          field_simp [hNR.ne']
        rwa [hratio_eq]
      exact h1.trans hle
    · have : A.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hne)
      simp [this]
      positivity
  have hf : (Erdos241Counting.f N 3 : ℝ) = A.card := by exact_mod_cast hcard.symm
  have hηge : ratio N ≤ (4 / (1 + γ)) * (1 + η N) := by
    have hle : ratio N / (4 / (1 + γ)) - 1 ≤ η N := le_max_left _ _
    have h72 : (0 : ℝ) < 4 / (1 + γ) := div_pos (by norm_num) (by linarith)
    have hdiv : ratio N / (4 / (1 + γ)) ≤ 1 + η N := by linarith
    have := (div_le_iff₀ h72).mp hdiv
    linarith [this]
  have hcube' : (Erdos241Counting.f N 3 : ℝ) ^ 3 ≤
      (4 / (1 + γ)) * (1 + η N) * N := by
    rw [hf]
    exact hA3.trans (mul_le_mul_of_nonneg_right hηge hNR.le)
  have hroot :
      (Erdos241Counting.f N 3 : ℝ) ≤
        ((4 / (1 + γ)) * (1 + η N) * N) ^ ((1 : ℝ) / 3) := by
    have hf0 : (0 : ℝ) ≤ Erdos241Counting.f N 3 := by positivity
    have hrhs : 0 ≤ (4 / (1 + γ)) * (1 + η N) * N := by
      have hη0' : 0 ≤ η N := le_max_right _ _
      exact mul_nonneg (mul_nonneg (div_nonneg (by norm_num) (by linarith))
        (by linarith)) hNR.le
    have := Real.rpow_le_rpow (by positivity) hcube' (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hpow : ((Erdos241Counting.f N 3 : ℝ) ^ 3) ^ ((1 : ℝ) / 3) =
        Erdos241Counting.f N 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hf0]
      norm_num
    rwa [hpow] at this
  have hsplit :
      ((4 / (1 + γ)) * (1 + η N) * N) ^ ((1 : ℝ) / 3) =
        (4 / (1 + γ) : ℝ) ^ ((1 : ℝ) / 3) * (1 + η N) ^ ((1 : ℝ) / 3) *
          (N : ℝ) ^ ((1 : ℝ) / 3) := by
    have hη0 : 0 ≤ 1 + η N := by
      have : 0 ≤ η N := le_max_right _ _
      linarith
    rw [Real.mul_rpow (mul_nonneg (div_nonneg (by norm_num) (by linarith)) hη0)
        hNR.le,
      Real.mul_rpow (div_nonneg (by norm_num) (by linarith)) hη0]
  have hεeq :
      (4 / (1 + γ) : ℝ) ^ ((1 : ℝ) / 3) * (1 + η N) ^ ((1 : ℝ) / 3) =
        (4 / (1 + γ) : ℝ) ^ ((1 : ℝ) / 3) + ε N := by
    unfold ε
    ring
  have hconst : (2 / ((1 + γ) / 2 : ℝ)) ^ ((1 : ℝ) / 3) =
      (4 / (1 + γ) : ℝ) ^ ((1 : ℝ) / 3) := by
    congr 1
    field_simp
    ring
  rw [hconst]
  refine hroot.trans ?_
  rw [hsplit, ← hεeq]
/-- Threshold arithmetic, exact: reaching White's constant through
this assembly is equivalent to `γ ≥ 0.149272132`. -/
theorem white_threshold_iff {γ : ℝ} :
    (0.574636066 : ℝ) ≤ (1 + γ) / 2 ↔ 0.149272132 ≤ γ := by
  constructor <;> intro h <;> linarith

/-- `GreenWhiteInput` is antitone in the constant: a larger `c`
(smaller cube constant `2/c`) implies any smaller positive `c`. -/
theorem greenWhiteInput_mono {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (h : c₁ ≤ c₂)
    (hIn : Erdos241Counting.GreenWhiteInput c₂) :
    Erdos241Counting.GreenWhiteInput c₁ := by
  obtain ⟨ε, hε, hbound⟩ := hIn
  refine ⟨ε, hε, hbound.mono fun N hN => hN.trans ?_⟩
  have hdiv : 2 / c₂ ≤ 2 / c₁ :=
    div_le_div_of_nonneg_left (by norm_num) hc₁ h
  have hpow : (2 / c₂ : ℝ) ^ ((1 : ℝ) / 3) ≤ (2 / c₁ : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow (div_nonneg (by norm_num) (by linarith)) hdiv (by norm_num)
  have hN0 : (0 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  exact mul_le_mul_of_nonneg_right (by linarith) hN0

/-- Conditional White assembly: a γ-ledger at or above the White
threshold yields White's constant.  The ledger hypothesis is White's
smoothing certificate; it is assumed, not proved. -/
theorem white_of_gammaLedger {γ : ℝ} (hγ : 0.149272132 ≤ γ)
    (hledger : GammaLedger γ) :
    Erdos241Counting.GreenWhiteInput 0.574636066 :=
  greenWhiteInput_mono (by norm_num)
    (white_threshold_iff.mpr hγ)
    (gammaAssembly (by linarith) hledger)

/-- Positive control: at `γ = 1/7` the ledger is Green's proved
Theorem 12, and the assembly recovers `GreenWhiteInput (4/7)`. -/
theorem green_recovered : Erdos241Counting.GreenWhiteInput (4 / 7) := by
  have h := gammaAssembly (γ := 1 / 7) (by norm_num) thm12_ledger
  norm_num at h ⊢
  exact h

/-- Falsifier control: Green's constant does not reach White's —
`4/7 < 0.574636066`, equivalently `1/7 < 0.149272132`. -/
theorem green_below_white : (4 / 7 : ℝ) < 0.574636066 ∧
    (1 / 7 : ℝ) < 0.149272132 := by norm_num

end

end White241Gamma

#print axioms White241Gamma.gammaAssembly
#print axioms White241Gamma.white_of_gammaLedger
#print axioms White241Gamma.greenWhiteInput_mono
#print axioms White241Gamma.white_threshold_iff
#print axioms White241Gamma.green_recovered
#print axioms White241Gamma.green_below_white
