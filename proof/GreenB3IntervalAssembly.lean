/-
Erdős #241 — Green §6 interval assembly for the B₃ counting bound.

Label: THEOREM (classical formalisation of Green, Acta Arith. 100
(2001) §6).  Theorem 12 (`GreenTheorem12Assembly`) and Lemma 16
(`GreenLemma16`) are landed.  This file proves the named remaining
implication `GreenB3IntervalAssembly`: the interval argument with
auxiliary length `u` and parameter choice `u,v,X`, yielding
`GreenWhiteInput (4/7)` and the unconditional `(7/2)^{1/3}` bound.
NOT a priority claim.
-/
module
public import GreenTheorem12Assembly
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Asymptotics.Lemmas

@[expose] public section

set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

open Finset Real Filter
open scoped ComplexConjugate Topology Asymptotics

namespace Green241B3Interval

open Green241Parseval Green241Assembly Green241Fourier

noncomputable section

/-! ## Indicators, interval, and the scaled test function -/

/-- Auxiliary interval `{1,…,u}` on `ZMod M`. -/
def intervalInd (M u : ℕ) : ZMod M → ℂ :=
  fun x => if 1 ≤ x.val ∧ x.val ≤ u then 1 else 0

lemma intervalInd_im (M u : ℕ) (x : ZMod M) : (intervalInd M u x).im = 0 := by
  unfold intervalInd; split_ifs <;> simp

lemma intervalInd_re_nonneg (M u : ℕ) (x : ZMod M) :
    0 ≤ (intervalInd M u x).re := by
  unfold intervalInd; split_ifs <;> simp

lemma indicator_im (M : ℕ) (A : Finset ℕ) (x : ZMod M) :
    (indicatorZMod M A x).im = 0 := by
  unfold indicatorZMod; split_ifs <;> simp

lemma indicator_re_nonneg (M : ℕ) (A : Finset ℕ) (x : ZMod M) :
    0 ≤ (indicatorZMod M A x).re := by
  unfold indicatorZMod; split_ifs <;> simp

/-- Green's scaled characteristic function `f = (N / |A|) 1_A`. -/
def scaledInd (N v : ℕ) (A : Finset ℕ) : ZMod (2 * N + v) → ℂ :=
  fun x => ((N : ℝ) / A.card : ℝ) * indicatorZMod (2 * N + v) A x

lemma scaledInd_eq_smul {N v : ℕ} (A : Finset ℕ) :
    scaledInd N v A =
      fun x => (((N : ℝ) / A.card : ℝ) : ℂ) *
        indicatorZMod (2 * N + v) A x :=
  rfl

lemma mem_Icc_lt_modulus {N v a : ℕ} (hv : 0 < v) (ha : a ∈ Icc 1 N) :
    a < 2 * N + v :=
  mem_Icc_lt_mod hv ha

lemma interval_lt_modulus {N v u i : ℕ} (hu : u < v) (hi : i ∈ Icc 1 u) :
    i < 2 * N + v := by
  have : i ≤ u := (mem_Icc.mp hi).2
  omega

lemma card_interval_support {M u : ℕ} [NeZero M] (hu : u < M) (hu1 : 1 ≤ u) :
    ((univ : Finset (ZMod M)).filter fun x => 1 ≤ x.val ∧ x.val ≤ u).card =
      u := by
  let S := (Icc 1 u).image fun n : ℕ => (n : ZMod M)
  have hS :
      ((univ : Finset (ZMod M)).filter fun x => 1 ≤ x.val ∧ x.val ≤ u) = S := by
    ext x
    simp [S, mem_image, mem_Icc]
    constructor
    · intro hx
      refine ⟨x.val, hx, ZMod.natCast_zmod_val x⟩
    · rintro ⟨n, hn, rfl⟩
      have hnlt : n < M := lt_of_le_of_lt hn.2 hu
      simpa [ZMod.val_cast_of_lt hnlt] using hn
  rw [hS]
  have hinj : Set.InjOn (fun n : ℕ => (n : ZMod M)) (Icc 1 u) := by
    intro a ha b hb hab
    have ha' : a < M := lt_of_le_of_lt (mem_Icc.mp ha).2 hu
    have hb' : b < M := lt_of_le_of_lt (mem_Icc.mp hb).2 hu
    have := congrArg ZMod.val hab
    simpa [ZMod.val_cast_of_lt ha', ZMod.val_cast_of_lt hb'] using this
  rw [card_image_of_injOn hinj, Nat.card_Icc]
  omega

lemma sum_intervalInd {M u : ℕ} [NeZero M] (hu : u < M) (hu1 : 1 ≤ u) :
    ∑ x : ZMod M, intervalInd M u x = (u : ℂ) := by
  have hcard := card_interval_support (M := M) hu hu1
  simp only [intervalInd]
  rw [sum_boole, hcard]

lemma sum_indicator {N v : ℕ} [NeZero (2 * N + v)] (hv : 0 < v)
    {A : Finset ℕ} (hA : A ⊆ Icc 1 N) :
    ∑ x : ZMod (2 * N + v), indicatorZMod (2 * N + v) A x = (A.card : ℂ) := by
  classical
  simp only [indicatorZMod]
  rw [sum_boole]
  let S := A.image fun n : ℕ => (n : ZMod (2 * N + v))
  have hS :
      ((univ : Finset (ZMod (2 * N + v))).filter fun x => x.val ∈ A) = S := by
    ext x
    simp [S, mem_image]
    constructor
    · intro hx; exact ⟨x.val, hx, ZMod.natCast_zmod_val x⟩
    · rintro ⟨n, hn, rfl⟩
      have hnlt : n < 2 * N + v := mem_Icc_lt_modulus hv (hA hn)
      simpa [ZMod.val_cast_of_lt hnlt] using hn
  rw [hS]
  have hinj : Set.InjOn (fun n : ℕ => (n : ZMod (2 * N + v))) A := by
    intro a ha b hb hab
    have ha' : a < 2 * N + v := mem_Icc_lt_modulus hv (hA ha)
    have hb' : b < 2 * N + v := mem_Icc_lt_modulus hv (hA hb)
    have := congrArg ZMod.val hab
    simpa [ZMod.val_cast_of_lt ha', ZMod.val_cast_of_lt hb'] using this
  rw [card_image_of_injOn hinj]

lemma supportedMass_scaledInd {N v : ℕ} [NeZero (2 * N + v)]
    (hN : 0 < N) (hv : 0 < v) {A : Finset ℕ} (hA : A ⊆ Icc 1 N)
    (hne : A.Nonempty) :
    SupportedMass N v (scaledInd N v A) := by
  have hcard : (A.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hne).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    simp [scaledInd, indicator_im]
  · intro x
    have : 0 ≤ (N : ℝ) / A.card := by positivity
    have hind := indicator_re_nonneg (2 * N + v) A x
    simp only [scaledInd, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      indicator_im, mul_zero, sub_zero]
    exact mul_nonneg this hind
  · intro x hx
    have hxA : x.val ∈ A := by
      by_contra hxA
      have : indicatorZMod (2 * N + v) A x = 0 := by
        simp [indicatorZMod, hxA]
      simp [scaledInd, this] at hx
    have := mem_Icc.mp (hA hxA)
    exact ⟨this.1, this.2⟩
  · have hsum := sum_indicator (N := N) hv hA
    simp only [scaledInd]
    rw [← mul_sum, hsum]
    have hmul : ((N : ℝ) / A.card) * A.card = N := by
      field_simp [hcard]
    exact_mod_cast hmul

/-! ## Fourier transforms of the indicators -/

lemma fhat_indicator {N v : ℕ} [NeZero (2 * N + v)] (hv : 0 < v)
    {A : Finset ℕ} (hA : A ⊆ Icc 1 N) (r : ZMod (2 * N + v)) :
    fhat (indicatorZMod (2 * N + v) A) r =
      ∑ a ∈ A, omega (2 * N + v) ^ (r.val * a) := by
  rw [fhat_eq_zmod]
  have hterm : ∀ x : ZMod (2 * N + v),
      indicatorZMod (2 * N + v) A x *
          omega (2 * N + v) ^ (r.val * x.val) =
        if x.val ∈ A then omega (2 * N + v) ^ (r.val * x.val) else 0 := by
    intro x; unfold indicatorZMod; split_ifs <;> simp
  simp_rw [hterm]
  rw [sum_zmod_eq_range]
  have hsupp : ∀ n ∈ range (2 * N + v),
      (if (n : ZMod (2 * N + v)).val ∈ A then
          omega (2 * N + v) ^ (r.val * (n : ZMod (2 * N + v)).val) else 0) =
        if n ∈ A then omega (2 * N + v) ^ (r.val * n) else 0 := by
    intro n hn
    have hnlt : n < 2 * N + v := mem_range.mp hn
    simp [ZMod.val_cast_of_lt hnlt]
  rw [sum_congr rfl hsupp]
  have hAsub : A ⊆ range (2 * N + v) := by
    intro a ha
    exact mem_range.mpr (mem_Icc_lt_modulus hv (hA ha))
  rw [← sum_subset hAsub]
  · refine sum_congr rfl ?_
    intro n hn
    simp [hn]
  · intro n hn hna
    simp [hna]

lemma fhat_interval {M u : ℕ} [NeZero M] (hu : u < M) (r : ZMod M) :
    fhat (intervalInd M u) r =
      ∑ n ∈ Icc 1 u, omega M ^ (r.val * n) := by
  rw [fhat_eq_zmod]
  have hterm : ∀ x : ZMod M,
      intervalInd M u x * omega M ^ (r.val * x.val) =
        if 1 ≤ x.val ∧ x.val ≤ u then omega M ^ (r.val * x.val) else 0 := by
    intro x; unfold intervalInd; split_ifs <;> simp
  simp_rw [hterm]
  rw [sum_zmod_eq_range]
  have hsupp : ∀ n ∈ range M,
      (if 1 ≤ (n : ZMod M).val ∧ (n : ZMod M).val ≤ u then
          omega M ^ (r.val * (n : ZMod M).val) else 0) =
        if 1 ≤ n ∧ n ≤ u then omega M ^ (r.val * n) else 0 := by
    intro n hn
    have hnlt : n < M := mem_range.mp hn
    simp [ZMod.val_cast_of_lt hnlt]
  rw [sum_congr rfl hsupp]
  have hI : Icc 1 u ⊆ range M := by
    intro n hn
    exact mem_range.mpr (lt_of_le_of_lt (mem_Icc.mp hn).2 hu)
  rw [← sum_subset hI]
  · refine sum_congr rfl ?_
    intro n hn
    have := mem_Icc.mp hn
    simp [this]
  · intro n hn hni
    have : ¬ (1 ≤ n ∧ n ≤ u) := by
      intro h; exact hni (mem_Icc.mpr h)
    simp [this]

lemma fhat_scaledInd {N v : ℕ} [NeZero (2 * N + v)] (A : Finset ℕ)
    (r : ZMod (2 * N + v)) :
    fhat (scaledInd N v A) r =
      (((N : ℝ) / A.card : ℝ) : ℂ) *
        fhat (indicatorZMod (2 * N + v) A) r := by
  have hfun : scaledInd N v A =
      fun x => (((N : ℝ) / A.card : ℝ) : ℂ) *
        indicatorZMod (2 * N + v) A x := by
    funext x
    simp [scaledInd]
  rw [hfun]
  exact fhat_smul _ _ _

lemma norm_fhat_scaledInd {N v : ℕ} [NeZero (2 * N + v)]
    {A : Finset ℕ} (hne : A.Nonempty) (r : ZMod (2 * N + v)) :
    ‖fhat (scaledInd N v A) r‖ =
      ((N : ℝ) / A.card) * ‖fhat (indicatorZMod (2 * N + v) A) r‖ := by
  rw [fhat_scaledInd, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg]
  positivity

lemma fhat_indicator_zero {N v : ℕ} [NeZero (2 * N + v)] (hv : 0 < v)
    {A : Finset ℕ} (hA : A ⊆ Icc 1 N) :
    fhat (indicatorZMod (2 * N + v) A) 0 = (A.card : ℂ) := by
  rw [fhat_indicator hv hA]
  simp [omega]

lemma fhat_interval_zero {M u : ℕ} [NeZero M] (hu : u < M) :
    fhat (intervalInd M u) 0 = (u : ℂ) := by
  rw [fhat_interval hu]
  simp [omega]

lemma lowEnergy_scaledInd {N v X : ℕ} [NeZero (2 * N + v)]
    {A : Finset ℕ} (hne : A.Nonempty) :
    lowEnergy N v X (scaledInd N v A) =
      ((N : ℝ) / A.card) ^ 4 *
        lowEnergy N v X (indicatorZMod (2 * N + v) A) := by
  unfold lowEnergy
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro r _
  rw [norm_fhat_scaledInd hne]
  ring

/-! ## Lemma 14: the interval transform is close to `u` at low frequency -/

lemma omega_pow_eq_exp {M k : ℕ} :
    omega M ^ k =
      Complex.exp (Complex.I * ((2 * π * k / M : ℝ) : ℂ)) := by
  rw [omega_pow]
  congr 1
  push_cast
  ring

lemma norm_one_sub_omega_pow {M k : ℕ} (hM : 0 < M) :
    ‖(1 : ℂ) - omega M ^ k‖ ≤ 2 * π * k / M := by
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have h := norm_exp_I_mul_ofReal_sub_one_le (x := 2 * π * k / M)
  have heq : omega M ^ k =
      Complex.exp (Complex.I * ((2 * π * k / M : ℝ) : ℂ)) :=
    omega_pow_eq_exp
  have hnorm : ‖(1 : ℂ) - omega M ^ k‖ = ‖omega M ^ k - 1‖ := by
    rw [← norm_neg, neg_sub]
  rw [hnorm, heq]
  have hx : ‖(2 * π * (k : ℝ) / M : ℝ)‖ = 2 * π * k / M := by
    rw [Real.norm_eq_abs, abs_of_nonneg]
    positivity
  exact h.trans_eq hx

lemma norm_one_sub_omega_absFreq {M : ℕ} [NeZero M] (r : ZMod M) (n : ℕ) :
    ‖(1 : ℂ) - omega M ^ (r.val * n)‖ =
      ‖(1 : ℂ) - omega M ^ (absFreq r * n)‖ := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  unfold absFreq
  by_cases h : r.val ≤ M - r.val
  · simp [min_eq_left h]
  · have hge : M - r.val ≤ r.val := le_of_not_ge h
    simp [min_eq_right hge]
    have hs : r.val ≤ M := Nat.le_of_lt (ZMod.val_lt r)
    have hcomp := omega_pow_complement hM hs n
    have hω : omega M ^ (r.val * n) =
        starRingEnd ℂ (omega M ^ ((M - r.val) * n)) := by
      simpa using (congrArg (starRingEnd ℂ) hcomp).symm
    rw [hω]
    have hstar :
        starRingEnd ℂ ((1 : ℂ) - omega M ^ ((M - r.val) * n)) =
          (1 : ℂ) - starRingEnd ℂ (omega M ^ ((M - r.val) * n)) := by
      simp
    rw [← hstar, Complex.norm_conj]

lemma fhat_interval_sub_u {M u : ℕ} [NeZero M] (hu : u < M) (r : ZMod M) :
    ‖(u : ℂ) - fhat (intervalInd M u) r‖ ≤
      ∑ n ∈ Icc 1 u, ‖(1 : ℂ) - omega M ^ (r.val * n)‖ := by
  rw [fhat_interval hu]
  have : (u : ℂ) = ∑ n ∈ Icc 1 u, (1 : ℂ) := by
    simp [Nat.card_Icc]
  rw [this, ← sum_sub_distrib]
  exact norm_sum_le _ _

lemma sum_Icc_one_id_real (u : ℕ) :
    ∑ n ∈ Icc 1 u, (n : ℝ) = (u : ℝ) * (u + 1) / 2 := by
  have h := sum_two_mul_Icc_id u
  have h2 : (2 : ℝ) * ∑ n ∈ Icc 1 u, (n : ℝ) = (u : ℝ) * (u + 1) := by
    rw [← h, mul_sum]
  linarith

lemma lemma14_interval {N v u X : ℕ} [NeZero (2 * N + v)]
    (hN : 0 < N) (hu : 0 < u) (huv : u < v) (_hX : 0 < X)
    {r : ZMod (2 * N + v)} (hr : absFreq r ≤ X) :
    (u : ℝ) - π * X * u ^ 2 / N ≤
      ‖fhat (intervalInd (2 * N + v) u) r‖ := by
  have hM : 0 < 2 * N + v := Nat.pos_of_ne_zero (NeZero.ne _)
  have huM : u < 2 * N + v := by omega
  have hsub := fhat_interval_sub_u (M := 2 * N + v) huM r
  have hterm : ∀ n ∈ Icc 1 u,
      ‖(1 : ℂ) - omega (2 * N + v) ^ (r.val * n)‖ ≤
        2 * π * ((absFreq r * n : ℕ) : ℝ) / ((2 * N + v : ℕ) : ℝ) := by
    intro n _
    rw [norm_one_sub_omega_absFreq]
    simpa using norm_one_sub_omega_pow (M := 2 * N + v) (k := absFreq r * n) hM
  have hsum :
      ∑ n ∈ Icc 1 u, ‖(1 : ℂ) - omega (2 * N + v) ^ (r.val * n)‖ ≤
        ∑ n ∈ Icc 1 u,
          (2 * π * ((absFreq r * n : ℕ) : ℝ) / ((2 * N + v : ℕ) : ℝ)) :=
    sum_le_sum hterm
  have harith :
      ∑ n ∈ Icc 1 u,
          (2 * π * ((absFreq r * n : ℕ) : ℝ) / ((2 * N + v : ℕ) : ℝ)) =
        (2 * π * absFreq r / ((2 * N + v : ℕ) : ℝ)) *
          ∑ n ∈ Icc 1 u, (n : ℝ) := by
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro n _
    push_cast
    ring
  have hsum_n : ∑ n ∈ Icc 1 u, (n : ℝ) = (u : ℝ) * (u + 1) / 2 :=
    sum_Icc_one_id_real u
  have hMℝ : (0 : ℝ) < ((2 * N + v : ℕ) : ℝ) := by exact_mod_cast hM
  have hbound :
      ‖(u : ℂ) - fhat (intervalInd (2 * N + v) u) r‖ ≤
        π * absFreq r * u * (u + 1) / ((2 * N + v : ℕ) : ℝ) := by
    refine hsub.trans (hsum.trans ?_)
    rw [harith, hsum_n]
    have hsimp :
        (2 * π * absFreq r / ((2 * N + v : ℕ) : ℝ)) *
            ((u : ℝ) * (u + 1) / 2) =
          π * absFreq r * u * (u + 1) / ((2 * N + v : ℕ) : ℝ) := by
      field_simp [hMℝ.ne']
    exact hsimp.le
  have hNℝ : (0 : ℝ) < N := by exact_mod_cast hN
  have hloose :
      π * absFreq r * u * (u + 1) / ((2 * N + v : ℕ) : ℝ) ≤
        π * X * u ^ 2 / N := by
    have hMle : (2 * N : ℝ) ≤ ((2 * N + v : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * N ≤ 2 * N + v)
    have hnum :
        π * (absFreq r : ℝ) * u * (u + 1) ≤ π * X * u * (2 * u) := by
      have habs : (absFreq r : ℝ) ≤ X := by exact_mod_cast hr
      have hu2 : (u + 1 : ℝ) ≤ 2 * u := by exact_mod_cast (by omega : u + 1 ≤ 2 * u)
      gcongr
    have hden : (0 : ℝ) < 2 * N := by positivity
    have hleft :
        π * absFreq r * u * (u + 1) / ((2 * N + v : ℕ) : ℝ) ≤
          π * absFreq r * u * (u + 1) / (2 * N) :=
      div_le_div_of_nonneg_left (by positivity) hden hMle
    have hright :
        π * absFreq r * u * (u + 1) / (2 * N) ≤
          π * X * u * (2 * u) / (2 * N) :=
      div_le_div_of_nonneg_right hnum hden.le
    have heq : π * X * u * (2 * u) / (2 * N) = π * X * u ^ 2 / N := by
      field_simp [hNℝ.ne']
    exact (hleft.trans hright).trans_eq heq
  have hrev : (u : ℝ) - ‖fhat (intervalInd (2 * N + v) u) r‖ ≤
      ‖(u : ℂ) - fhat (intervalInd (2 * N + v) u) r‖ := by
    have := abs_norm_sub_norm_le (u : ℂ)
      (fhat (intervalInd (2 * N + v) u) r)
    have huabs : ‖(u : ℂ)‖ = (u : ℝ) := by simp
    rw [huabs] at this
    exact (le_abs_self _).trans this
  linarith [hrev, hbound, hloose]

/-! ## Mixed fourth-moment identity -/

/-- Pair-sum function `A ⋆ A` on `ZMod (2N+v)`. -/
def pairFun (N v : ℕ) [NeZero (2 * N + v)] (A : Finset ℕ) :
    ZMod (2 * N + v) → ℂ :=
  conv (indicatorZMod (2 * N + v) A) (indicatorZMod (2 * N + v) A)

/-- Mixed fourth moment `Σ_r |Â(r)|⁴ |Î(r)|²`. -/
def mixedMoment (N v u : ℕ) [NeZero (2 * N + v)] (A : Finset ℕ) : ℝ :=
  ∑ r : ZMod (2 * N + v),
    ‖fhat (indicatorZMod (2 * N + v) A) r‖ ^ 4 *
      ‖fhat (intervalInd (2 * N + v) u) r‖ ^ 2

lemma mixedMoment_eq_parseval {N v u : ℕ} [NeZero (2 * N + v)]
    (A : Finset ℕ) :
    mixedMoment N v u A =
      ((2 * N + v : ℕ) : ℝ) *
        ∑ z : ZMod (2 * N + v),
          ‖conv (pairFun N v A) (intervalInd (2 * N + v) u) z‖ ^ 2 := by
  have hP := parseval_fhat
    (conv (pairFun N v A) (intervalInd (2 * N + v) u))
  rw [← hP]
  unfold mixedMoment
  refine sum_congr rfl ?_
  intro r _
  rw [fhat_conv, pairFun, fhat_conv]
  simp only [norm_mul]
  ring

lemma pairFun_eq_count {N v : ℕ} [NeZero (2 * N + v)] (A : Finset ℕ)
    (z : ZMod (2 * N + v)) :
    pairFun N v A z = (circPairCount A z : ℂ) :=
  conv_indicator_eq_count A z

lemma pairFun_re_nonneg {N v : ℕ} [NeZero (2 * N + v)] (A : Finset ℕ)
    (z : ZMod (2 * N + v)) : 0 ≤ (pairFun N v A z).re := by
  rw [pairFun_eq_count]; simp

lemma pairFun_im {N v : ℕ} [NeZero (2 * N + v)] (A : Finset ℕ)
    (z : ZMod (2 * N + v)) : (pairFun N v A z).im = 0 := by
  rw [pairFun_eq_count]; simp

/-- Integer interval-difference count `#{(i,j)∈{1,…,u}² : i-j = x}`. -/
def intervalDiff (u : ℕ) (x : ℤ) : ℕ :=
  ((Icc 1 u ×ˢ Icc 1 u).filter fun p => (p.1 : ℤ) - p.2 = x).card

lemma intervalDiff_le (u : ℕ) (x : ℤ) : intervalDiff u x ≤ u := by
  classical
  unfold intervalDiff
  have hmaps :
      ∀ p ∈ (Icc 1 u ×ˢ Icc 1 u).filter (fun p => (p.1 : ℤ) - p.2 = x),
        p.1 ∈ Icc 1 u := by
    intro p hp
    exact (mem_product.mp (mem_filter.mp hp).1).1
  have hinj :
      Set.InjOn (fun p : ℕ × ℕ => p.1)
        ((Icc 1 u ×ˢ Icc 1 u).filter fun p => (p.1 : ℤ) - p.2 = x) := by
    intro p hp q hq hpq
    have hp' := (mem_filter.mp hp).2
    have hq' := (mem_filter.mp hq).2
    have : p.2 = q.2 := by
      have : (p.1 : ℤ) = q.1 := by simp [hpq]
      omega
    exact Prod.ext hpq this
  have := card_le_card_of_injOn (fun p : ℕ × ℕ => p.1) hmaps hinj
  refine this.trans ?_
  simp [Nat.card_Icc]

lemma sum_intervalDiff (u : ℕ) :
    ∑ x ∈ (Icc (-(u : ℤ) + 1) ((u : ℤ) - 1)), intervalDiff u x = u ^ 2 := by
  classical
  have hmaps : ∀ p ∈ Icc 1 u ×ˢ Icc 1 u,
      (p.1 : ℤ) - p.2 ∈ Icc (-(u : ℤ) + 1) ((u : ℤ) - 1) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_product.mp hp
    have h1 := mem_Icc.mp hp1
    have h2 := mem_Icc.mp hp2
    simp only [mem_Icc]
    omega
  have hcard : (Icc 1 u ×ˢ Icc 1 u).card = u ^ 2 := by
    simp [card_product, Nat.card_Icc]
    ring
  have := card_eq_sum_card_fiberwise
    (s := Icc 1 u ×ˢ Icc 1 u)
    (t := Icc (-(u : ℤ) + 1) ((u : ℤ) - 1))
    (f := fun p : ℕ × ℕ => (p.1 : ℤ) - p.2) hmaps
  rw [hcard] at this
  convert this.symm using 1
  refine sum_congr rfl ?_
  intro x _
  simp [intervalDiff]

/-! ## Convolution L² and the integer mixed count -/

def AZ (A : Finset ℕ) : Finset ℤ := A.image fun n : ℕ => (n : ℤ)

lemma card_AZ (A : Finset ℕ) : (AZ A).card = A.card :=
  GreenB3.card_image_natCast A

/-- Integer mixed count `#{a+b+i = c+d+j}`. -/
def mixedInt (A : Finset ℕ) (u : ℕ) : ℕ :=
  ∑ i ∈ Icc 1 u, ∑ j ∈ Icc 1 u,
    GreenB3.quadCount (AZ A) ((j : ℤ) - i)

lemma intervalInd_natCast {M u i : ℕ} [NeZero M] (hi : i < M) :
    intervalInd M u (i : ZMod M) = if 1 ≤ i ∧ i ≤ u then 1 else 0 := by
  simp [intervalInd, ZMod.val_cast_of_lt hi]

lemma conv_pair_interval {N v u : ℕ} [NeZero (2 * N + v)]
    (huM : u < 2 * N + v) (A : Finset ℕ) (z : ZMod (2 * N + v)) :
    conv (pairFun N v A) (intervalInd (2 * N + v) u) z =
      ∑ i ∈ Icc 1 u, pairFun N v A (z - (i : ZMod (2 * N + v))) := by
  simp only [conv]
  have hre :
      ∑ x : ZMod (2 * N + v),
          pairFun N v A x * intervalInd (2 * N + v) u (z - x) =
        ∑ y : ZMod (2 * N + v),
          intervalInd (2 * N + v) u y * pairFun N v A (z - y) := by
    refine Fintype.sum_equiv (Equiv.subLeft z) _ _ ?_
    intro x
    simp [Equiv.subLeft, sub_sub_cancel]
    ring
  rw [hre]
  have hsupp : ∀ y : ZMod (2 * N + v),
      intervalInd (2 * N + v) u y * pairFun N v A (z - y) =
        if 1 ≤ y.val ∧ y.val ≤ u then pairFun N v A (z - y) else 0 := by
    intro y; unfold intervalInd; split_ifs <;> simp
  simp_rw [hsupp]
  rw [sum_zmod_eq_range]
  have hterm : ∀ n ∈ range (2 * N + v),
      (if 1 ≤ (n : ZMod (2 * N + v)).val ∧
            (n : ZMod (2 * N + v)).val ≤ u then
          pairFun N v A (z - (n : ZMod (2 * N + v))) else 0) =
        if 1 ≤ n ∧ n ≤ u then
          pairFun N v A (z - (n : ZMod (2 * N + v))) else 0 := by
    intro n hn
    simp [ZMod.val_cast_of_lt (mem_range.mp hn)]
  rw [sum_congr rfl hterm]
  have hI : Icc 1 u ⊆ range (2 * N + v) := by
    intro n hn
    exact mem_range.mpr (lt_of_le_of_lt (mem_Icc.mp hn).2 huM)
  rw [← sum_subset hI]
  · refine sum_congr rfl ?_
    intro n hn
    have := mem_Icc.mp hn
    simp [this]
  · intro n hn hni
    have : ¬ (1 ≤ n ∧ n ≤ u) := fun h => hni (mem_Icc.mpr h)
    simp [this]



/-! ## Pair counts, fibres, and the mixed convolution -/

lemma mem_pair_prod {A : Finset ℕ} {p : ℕ × ℕ} :
    p ∈ A ×ˢ A ↔ p.1 ∈ A ∧ p.2 ∈ A :=
  mem_product

lemma mem_triple_prod {A : Finset ℕ} {u : ℕ} {p : ℕ × ℕ × ℕ} :
    p ∈ A ×ˢ A ×ˢ Icc 1 u ↔ p.1 ∈ A ∧ p.2.1 ∈ A ∧ p.2.2 ∈ Icc 1 u := by
  simp [mem_product]

lemma circPairCount_eq_pairs {N v : ℕ} [NeZero (2 * N + v)]
    (hv : 0 < v) {A : Finset ℕ} (hA : A ⊆ Icc 1 N)
    (w : ZMod (2 * N + v)) :
    circPairCount A w =
      ((A ×ˢ A).filter fun p =>
        ((p.1 + p.2 : ℕ) : ZMod (2 * N + v)) = w).card := by
  classical
  let M := 2 * N + v
  let S := (univ : Finset (ZMod M)).filter fun x =>
    x.val ∈ A ∧ (w - x).val ∈ A
  let T := (A ×ˢ A).filter fun p => ((p.1 + p.2 : ℕ) : ZMod M) = w
  change S.card = T.card
  refine card_nbij'
    (fun x : ZMod M => (x.val, (w - x).val))
    (fun p : ℕ × ℕ => (p.1 : ZMod M)) ?_ ?_ ?_ ?_
  · intro x hx
    have hxS : x ∈ S := hx
    simp only [S, mem_filter, mem_univ, true_and] at hxS
    obtain ⟨hxA, hyA⟩ := hxS
    have hsumlt : x.val + (w - x).val < M := no_wrap_sum hv hA hxA hyA
    have hsumeq : x.val + (w - x).val = w.val := by
      have hval : (x + (w - x)).val = x.val + (w - x).val :=
        ZMod.val_add_of_lt hsumlt
      have : x + (w - x) = w := by ring
      rw [← hval, this]
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨hxA, hyA⟩, ?_⟩)
    have hcast : ((x.val + (w - x).val : ℕ) : ZMod M) = (w.val : ZMod M) := by
      rw [hsumeq]
    rw [hcast, ZMod.natCast_zmod_val]
  · intro p hp
    have hpT : p ∈ T := hp
    simp only [T, mem_filter, mem_product] at hpT
    obtain ⟨⟨ha, hb⟩, hsum⟩ := hpT
    have haM : p.1 < M := mem_Icc_lt_modulus hv (hA ha)
    have hbM : p.2 < M := mem_Icc_lt_modulus hv (hA hb)
    have hsub : w - (p.1 : ZMod M) = (p.2 : ZMod M) := by
      rw [← hsum, Nat.cast_add]
      ring
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩)
    constructor
    · simp [ZMod.val_cast_of_lt haM, ha]
    · simp [hsub, ZMod.val_cast_of_lt hbM, hb]
  · intro x hx
    exact ZMod.natCast_zmod_val x
  · intro p hp
    have hpT : p ∈ T := hp
    simp only [T, mem_filter, mem_product] at hpT
    obtain ⟨⟨ha, hb⟩, hsum⟩ := hpT
    have haM : p.1 < M := mem_Icc_lt_modulus hv (hA ha)
    have hbM : p.2 < M := mem_Icc_lt_modulus hv (hA hb)
    have hsub : w - (p.1 : ZMod M) = (p.2 : ZMod M) := by
      rw [← hsum, Nat.cast_add]
      ring
    simp [ZMod.val_cast_of_lt haM, hsub, ZMod.val_cast_of_lt hbM]

lemma sum_interval_circ_eq {N v u : ℕ} [NeZero (2 * N + v)]
    (hv : 0 < v) (_huM : u < 2 * N + v) {A : Finset ℕ}
    (hA : A ⊆ Icc 1 N) (z : ZMod (2 * N + v)) :
    ∑ i ∈ Icc 1 u, circPairCount A (z - (i : ZMod (2 * N + v))) =
      ((A ×ˢ A ×ˢ Icc 1 u).filter fun p =>
        ((p.1 + p.2.1 + p.2.2 : ℕ) : ZMod (2 * N + v)) = z).card := by
  classical
  have hterm : ∀ i ∈ Icc 1 u,
      circPairCount A (z - (i : ZMod (2 * N + v))) =
        ((A ×ˢ A).filter fun p =>
          ((p.1 + p.2 + i : ℕ) : ZMod (2 * N + v)) = z).card := by
    intro i _
    rw [circPairCount_eq_pairs hv hA]
    congr 1
    ext p
    simp only [mem_filter, mem_product]
    constructor
    · intro hp
      refine ⟨hp.1, ?_⟩
      have hpw : ((p.1 + p.2 : ℕ) : ZMod (2 * N + v)) =
          z - (i : ZMod (2 * N + v)) := hp.2
      have : ((p.1 + p.2 + i : ℕ) : ZMod (2 * N + v)) = z := by
        rw [Nat.cast_add, hpw]
        ring
      exact this
    · intro hp
      refine ⟨hp.1, ?_⟩
      have hpw : ((p.1 + p.2 + i : ℕ) : ZMod (2 * N + v)) = z := hp.2
      have : ((p.1 + p.2 : ℕ) : ZMod (2 * N + v)) =
          z - (i : ZMod (2 * N + v)) := by
        rw [← hpw]
        simp [Nat.cast_add]
      exact this
  rw [sum_congr rfl hterm]
  have hmaps :
      ∀ p ∈ (A ×ˢ A ×ˢ Icc 1 u).filter
          (fun p => ((p.1 + p.2.1 + p.2.2 : ℕ) : ZMod (2 * N + v)) = z),
        p.2.2 ∈ Icc 1 u := by
    intro p hp
    exact (mem_triple_prod.mp (mem_filter.mp hp).1).2.2
  have hcard := card_eq_sum_card_fiberwise
    (s := (A ×ˢ A ×ˢ Icc 1 u).filter fun p =>
      ((p.1 + p.2.1 + p.2.2 : ℕ) : ZMod (2 * N + v)) = z)
    (t := Icc 1 u) (f := fun p : ℕ × ℕ × ℕ => p.2.2) hmaps
  rw [hcard]
  refine sum_congr rfl ?_
  intro i hi
  refine card_nbij'
    (fun p : ℕ × ℕ => (p.1, p.2, i))
    (fun q : ℕ × ℕ × ℕ => (q.1, q.2.1)) ?_ ?_ ?_ ?_
  · intro p hp
    have hp' : p ∈ (A ×ˢ A).filter
        (fun p => ((p.1 + p.2 + i : ℕ) : ZMod (2 * N + v)) = z) := hp
    obtain ⟨hpA, hsum⟩ := mem_filter.mp hp'
    obtain ⟨ha, hb⟩ := mem_product.mp hpA
    refine mem_coe.mpr (mem_filter.mpr ⟨?_, rfl⟩)
    refine mem_filter.mpr ⟨mem_triple_prod.mpr ⟨ha, hb, hi⟩, hsum⟩
  · intro q hq
    have hq' :
        q ∈ ((A ×ˢ A ×ˢ Icc 1 u).filter fun p =>
          ((p.1 + p.2.1 + p.2.2 : ℕ) : ZMod (2 * N + v)) = z).filter
            (fun q => q.2.2 = i) := hq
    obtain ⟨hqF, hqi⟩ := mem_filter.mp hq'
    obtain ⟨hqA, hsum⟩ := mem_filter.mp hqF
    obtain ⟨ha, hb, _⟩ := mem_triple_prod.mp hqA
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, ?_⟩)
    simpa [hqi] using hsum
  · intro p _; rfl
  · intro q hq
    have hq' :
        q ∈ ((A ×ˢ A ×ˢ Icc 1 u).filter fun p =>
          ((p.1 + p.2.1 + p.2.2 : ℕ) : ZMod (2 * N + v)) = z).filter
            (fun q => q.2.2 = i) := hq
    have hqi : q.2.2 = i := (mem_filter.mp hq').2
    exact Prod.ext rfl (Prod.ext rfl hqi.symm)

lemma sum_card_fiber_sq {α : Type*} [DecidableEq α]
    {β : Type*} [Fintype β] [DecidableEq β]
    (S : Finset α) (f : α → β) :
    ∑ z : β, ((S.filter fun x => f x = z).card) ^ 2 =
      ((S ×ˢ S).filter fun p => f p.1 = f p.2).card := by
  classical
  have hmaps :
      ∀ p ∈ (S ×ˢ S).filter (fun p => f p.1 = f p.2),
        f p.1 ∈ (univ : Finset β) := by
    intro p _; exact mem_univ _
  have hcount :
      ((S ×ˢ S).filter fun p => f p.1 = f p.2).card =
        ∑ z : β,
          ((S.filter fun x => f x = z).card) *
            ((S.filter fun x => f x = z).card) := by
    rw [card_eq_sum_card_fiberwise hmaps]
    refine sum_congr rfl ?_
    intro z _
    have hfib :
        (((S ×ˢ S).filter fun p => f p.1 = f p.2).filter fun p => f p.1 = z) =
          (S.filter fun x => f x = z) ×ˢ (S.filter fun y => f y = z) := by
      ext p
      simp only [mem_filter, mem_product]
      constructor
      · intro hp
        obtain ⟨⟨⟨hx, hy⟩, heq⟩, hz⟩ := hp
        exact ⟨⟨hx, hz⟩, ⟨hy, heq ▸ hz⟩⟩
      · intro hp
        obtain ⟨⟨hx, hxz⟩, ⟨hy, hyz⟩⟩ := hp
        exact ⟨⟨⟨hx, hy⟩, hxz.trans hyz.symm⟩, hxz⟩
    rw [hfib, card_product]
  simpa [pow_two] using hcount.symm

lemma conv_pair_interval_nat {N v u : ℕ} [NeZero (2 * N + v)]
    (huM : u < 2 * N + v) (A : Finset ℕ) (z : ZMod (2 * N + v)) :
    conv (pairFun N v A) (intervalInd (2 * N + v) u) z =
      ((∑ i ∈ Icc 1 u, circPairCount A (z - (i : ZMod (2 * N + v))) : ℕ) : ℂ) := by
  rw [conv_pair_interval huM]
  simp_rw [pairFun_eq_count]
  simp [Nat.cast_sum]

lemma mixedMoment_eq_M_modCount {N v u : ℕ} [NeZero (2 * N + v)]
    (hv : 0 < v) (huM : u < 2 * N + v) {A : Finset ℕ}
    (hA : A ⊆ Icc 1 N) :
    mixedMoment N v u A =
      ((2 * N + v : ℕ) : ℝ) *
        ((((A ×ˢ A ×ˢ Icc 1 u) ×ˢ (A ×ˢ A ×ˢ Icc 1 u)).filter fun p =>
          ((p.1.1 + p.1.2.1 + p.1.2.2 : ℕ) : ZMod (2 * N + v)) =
            ((p.2.1 + p.2.2.1 + p.2.2.2 : ℕ) : ZMod (2 * N + v))).card : ℝ) := by
  classical
  rw [mixedMoment_eq_parseval]
  congr 1
  have hnorm : ∀ z : ZMod (2 * N + v),
      ‖conv (pairFun N v A) (intervalInd (2 * N + v) u) z‖ ^ 2 =
        ((∑ i ∈ Icc 1 u,
            circPairCount A (z - (i : ZMod (2 * N + v))) : ℕ) : ℝ) ^ 2 := by
    intro z
    rw [conv_pair_interval_nat huM, Complex.norm_natCast]
  simp_rw [hnorm]
  have hsum :
      ∑ z : ZMod (2 * N + v),
          ((∑ i ∈ Icc 1 u,
              circPairCount A (z - (i : ZMod (2 * N + v))) : ℕ) : ℝ) ^ 2 =
        ∑ z : ZMod (2 * N + v),
          ((((A ×ˢ A ×ˢ Icc 1 u).filter fun p =>
              ((p.1 + p.2.1 + p.2.2 : ℕ) : ZMod (2 * N + v)) = z).card : ℕ) : ℝ) ^ 2 := by
    refine sum_congr rfl ?_
    intro z _
    rw [sum_interval_circ_eq hv huM hA]
  rw [hsum]
  have hsq := sum_card_fiber_sq
    (S := A ×ˢ A ×ˢ Icc 1 u)
    (f := fun p : ℕ × ℕ × ℕ =>
      ((p.1 + p.2.1 + p.2.2 : ℕ) : ZMod (2 * N + v)))
  exact_mod_cast hsq

lemma no_wrap_triple {N v u a b i : ℕ} (huv : u < v)
    (ha : a ∈ Icc 1 N) (hb : b ∈ Icc 1 N) (hi : i ∈ Icc 1 u) :
    a + b + i < 2 * N + v := by
  have := mem_Icc.mp ha
  have := mem_Icc.mp hb
  have := mem_Icc.mp hi
  omega

lemma modCount_eq_intCount {N v u : ℕ} [NeZero (2 * N + v)]
    (huv : u < v) {A : Finset ℕ} (hA : A ⊆ Icc 1 N) :
    (((A ×ˢ A ×ˢ Icc 1 u) ×ˢ (A ×ˢ A ×ˢ Icc 1 u)).filter fun p =>
        ((p.1.1 + p.1.2.1 + p.1.2.2 : ℕ) : ZMod (2 * N + v)) =
          ((p.2.1 + p.2.2.1 + p.2.2.2 : ℕ) : ZMod (2 * N + v))).card =
      (((A ×ˢ A ×ˢ Icc 1 u) ×ˢ (A ×ˢ A ×ˢ Icc 1 u)).filter fun p =>
        p.1.1 + p.1.2.1 + p.1.2.2 = p.2.1 + p.2.2.1 + p.2.2.2).card := by
  classical
  refine congrArg card (Finset.filter_congr ?_)
  intro p hp
  obtain ⟨hp1, hp2⟩ := mem_product.mp hp
  obtain ⟨ha, hb, hi⟩ := mem_triple_prod.mp hp1
  obtain ⟨hc, hd, hj⟩ := mem_triple_prod.mp hp2
  have h1 := no_wrap_triple huv (hA ha) (hA hb) hi
  have h2 := no_wrap_triple huv (hA hc) (hA hd) hj
  constructor
  · intro h
    have hval := congrArg ZMod.val h
    rwa [ZMod.val_cast_of_lt h1, ZMod.val_cast_of_lt h2] at hval
  · intro h; rw [h]

lemma intCount_eq_mixedInt (A : Finset ℕ) (u : ℕ) :
    (((A ×ˢ A ×ˢ Icc 1 u) ×ˢ (A ×ˢ A ×ˢ Icc 1 u)).filter fun p =>
        p.1.1 + p.1.2.1 + p.1.2.2 = p.2.1 + p.2.2.1 + p.2.2.2).card =
      mixedInt A u := by
  classical
  unfold mixedInt GreenB3.quadCount AZ
  let S := ((A ×ˢ A ×ˢ Icc 1 u) ×ˢ (A ×ˢ A ×ˢ Icc 1 u)).filter fun p =>
    p.1.1 + p.1.2.1 + p.1.2.2 = p.2.1 + p.2.2.1 + p.2.2.2
  have hmaps : ∀ p ∈ S, (p.1.2.2, p.2.2.2) ∈ Icc 1 u ×ˢ Icc 1 u := by
    intro p hp
    obtain ⟨hp', _⟩ := mem_filter.mp hp
    obtain ⟨hL, hR⟩ := mem_product.mp hp'
    exact mem_product.mpr
      ⟨(mem_triple_prod.mp hL).2.2, (mem_triple_prod.mp hR).2.2⟩
  have hcard := card_eq_sum_card_fiberwise (s := S)
    (t := Icc 1 u ×ˢ Icc 1 u) (f := fun p => (p.1.2.2, p.2.2.2)) hmaps
  change S.card = _
  rw [hcard, sum_product]
  refine sum_congr rfl ?_
  intro i hi
  refine sum_congr rfl ?_
  intro j hj
  refine card_nbij'
    (fun p => ((p.1.1 : ℤ), (p.1.2.1 : ℤ), (p.2.1 : ℤ), (p.2.2.1 : ℤ)))
    (fun q => ((q.1.toNat, q.2.1.toNat, i), (q.2.2.1.toNat, q.2.2.2.toNat, j)))
    ?_ ?_ ?_ ?_
  · intro p hp
    have hpS : p ∈ S.filter (fun p => (p.1.2.2, p.2.2.2) = (i, j)) := hp
    obtain ⟨hpS', hij⟩ := mem_filter.mp hpS
    obtain ⟨hpProd, heq⟩ := mem_filter.mp hpS'
    obtain ⟨hL, hR⟩ := mem_product.mp hpProd
    obtain ⟨ha, hb, _⟩ := mem_triple_prod.mp hL
    obtain ⟨hc, hd, _⟩ := mem_triple_prod.mp hR
    have hi' : p.1.2.2 = i := congrArg Prod.fst hij
    have hj' : p.2.2.2 = j := congrArg Prod.snd hij
    refine mem_coe.mpr (mem_filter.mpr ⟨?_, ?_⟩)
    · exact mem_product.mpr
        ⟨mem_image.mpr ⟨p.1.1, ha, rfl⟩,
          mem_product.mpr
            ⟨mem_image.mpr ⟨p.1.2.1, hb, rfl⟩,
              mem_product.mpr
                ⟨mem_image.mpr ⟨p.2.1, hc, rfl⟩,
                  mem_image.mpr ⟨p.2.2.1, hd, rfl⟩⟩⟩⟩
    · simp only
      omega
  · intro q hq
    have hq' :
        q ∈ ((A.image fun n : ℕ => (n : ℤ)) ×ˢ (A.image fun n : ℕ => (n : ℤ)) ×ˢ
          (A.image fun n : ℕ => (n : ℤ)) ×ˢ (A.image fun n : ℕ => (n : ℤ))).filter
            (fun q => q.1 + q.2.1 - q.2.2.1 - q.2.2.2 = (j : ℤ) - i) := hq
    obtain ⟨hqA, hdiff⟩ := mem_filter.mp hq'
    -- nested image product
    have hq1 : q.1 ∈ A.image fun n : ℕ => (n : ℤ) := (mem_product.mp hqA).1
    have hq2 : q.2 ∈ (A.image fun n : ℕ => (n : ℤ)) ×ˢ
        (A.image fun n : ℕ => (n : ℤ)) ×ˢ (A.image fun n : ℕ => (n : ℤ)) :=
      (mem_product.mp hqA).2
    have hq21 : q.2.1 ∈ A.image fun n : ℕ => (n : ℤ) := (mem_product.mp hq2).1
    have hq22 : q.2.2 ∈ (A.image fun n : ℕ => (n : ℤ)) ×ˢ
        (A.image fun n : ℕ => (n : ℤ)) := (mem_product.mp hq2).2
    have hq221 : q.2.2.1 ∈ A.image fun n : ℕ => (n : ℤ) := (mem_product.mp hq22).1
    have hq222 : q.2.2.2 ∈ A.image fun n : ℕ => (n : ℤ) := (mem_product.mp hq22).2
    obtain ⟨a, ha, hae⟩ := mem_image.mp hq1
    obtain ⟨b, hb, hbe⟩ := mem_image.mp hq21
    obtain ⟨c, hc, hce⟩ := mem_image.mp hq221
    obtain ⟨d, hd, hde⟩ := mem_image.mp hq222
    refine mem_coe.mpr (mem_filter.mpr ⟨?_, rfl⟩)
    refine mem_filter.mpr ⟨?_, ?_⟩
    · have ha' : q.1.toNat = a := by rw [← hae]; exact Int.toNat_natCast a
      have hb' : q.2.1.toNat = b := by rw [← hbe]; exact Int.toNat_natCast b
      have hc' : q.2.2.1.toNat = c := by rw [← hce]; exact Int.toNat_natCast c
      have hd' : q.2.2.2.toNat = d := by rw [← hde]; exact Int.toNat_natCast d
      have ha_mem : q.1.toNat ∈ A := by simpa [ha'] using ha
      have hb_mem : q.2.1.toNat ∈ A := by simpa [hb'] using hb
      have hc_mem : q.2.2.1.toNat ∈ A := by simpa [hc'] using hc
      have hd_mem : q.2.2.2.toNat ∈ A := by simpa [hd'] using hd
      exact mem_product.mpr
        ⟨mem_triple_prod.mpr ⟨ha_mem, hb_mem, hi⟩,
          mem_triple_prod.mpr ⟨hc_mem, hd_mem, hj⟩⟩
    · have hdiff' : (a : ℤ) + b - c - d = (j : ℤ) - i := by
        simpa [hae, hbe, hce, hde] using hdiff
      have ha' : q.1.toNat = a := by rw [← hae]; exact Int.toNat_natCast a
      have hb' : q.2.1.toNat = b := by rw [← hbe]; exact Int.toNat_natCast b
      have hc' : q.2.2.1.toNat = c := by rw [← hce]; exact Int.toNat_natCast c
      have hd' : q.2.2.2.toNat = d := by rw [← hde]; exact Int.toNat_natCast d
      simp [ha', hb', hc', hd']
      omega
  · intro p hp
    have hpS : p ∈ S.filter (fun p => (p.1.2.2, p.2.2.2) = (i, j)) := hp
    have hij : (p.1.2.2, p.2.2.2) = (i, j) := (mem_filter.mp hpS).2
    have hi' : p.1.2.2 = i := congrArg Prod.fst hij
    have hj' : p.2.2.2 = j := congrArg Prod.snd hij
    exact Prod.ext (Prod.ext rfl (Prod.ext rfl hi'.symm))
      (Prod.ext rfl (Prod.ext rfl hj'.symm))
  · intro q hq
    have hq' :
        q ∈ ((A.image fun n : ℕ => (n : ℤ)) ×ˢ (A.image fun n : ℕ => (n : ℤ)) ×ˢ
          (A.image fun n : ℕ => (n : ℤ)) ×ˢ (A.image fun n : ℕ => (n : ℤ))).filter
            (fun q => q.1 + q.2.1 - q.2.2.1 - q.2.2.2 = (j : ℤ) - i) := hq
    obtain ⟨hqA, _⟩ := mem_filter.mp hq'
    have hq1 : q.1 ∈ A.image fun n : ℕ => (n : ℤ) := (mem_product.mp hqA).1
    have hq2 := (mem_product.mp hqA).2
    have hq21 : q.2.1 ∈ A.image fun n : ℕ => (n : ℤ) := (mem_product.mp hq2).1
    have hq22 := (mem_product.mp hq2).2
    have hq221 : q.2.2.1 ∈ A.image fun n : ℕ => (n : ℤ) := (mem_product.mp hq22).1
    have hq222 : q.2.2.2 ∈ A.image fun n : ℕ => (n : ℤ) := (mem_product.mp hq22).2
    obtain ⟨a, _, hae⟩ := mem_image.mp hq1
    obtain ⟨b, _, hbe⟩ := mem_image.mp hq21
    obtain ⟨c, _, hce⟩ := mem_image.mp hq221
    obtain ⟨d, _, hde⟩ := mem_image.mp hq222
    have ha' : q.1.toNat = a := by rw [← hae]; exact Int.toNat_natCast a
    have hb' : q.2.1.toNat = b := by rw [← hbe]; exact Int.toNat_natCast b
    have hc' : q.2.2.1.toNat = c := by rw [← hce]; exact Int.toNat_natCast c
    have hd' : q.2.2.2.toNat = d := by rw [← hde]; exact Int.toNat_natCast d
    simp [ha', hb', hc', hd', hae, hbe, hce, hde]

lemma mixedMoment_eq_M_mixedInt {N v u : ℕ} [NeZero (2 * N + v)]
    (hv : 0 < v) (huv : u < v) {A : Finset ℕ} (hA : A ⊆ Icc 1 N) :
    mixedMoment N v u A =
      ((2 * N + v : ℕ) : ℝ) * mixedInt A u := by
  have huM : u < 2 * N + v := by omega
  rw [mixedMoment_eq_M_modCount hv huM hA, modCount_eq_intCount huv hA,
    intCount_eq_mixedInt]

/-! ## Lemma 16 upper bound -/

lemma mixedInt_le_sum_lemma16 {A : Finset ℕ} {u : ℕ}
    (hB : Erdos241Counting.IsBr 3 A) :
    mixedInt A u ≤
      ∑ i ∈ Icc 1 u, ∑ j ∈ Icc 1 u,
        2 * A.card * (1 + Erdos241Counting.diffCount A ((j : ℤ) - i)) := by
  unfold mixedInt
  refine sum_le_sum ?_
  intro i _
  refine sum_le_sum ?_
  intro j _
  simpa [AZ] using GreenB3.green_lemma16_nat hB ((j : ℤ) - i)

lemma mem_quad_prod {A : Finset ℕ} {u : ℕ} {p : ℕ × ℕ × ℕ × ℕ} :
    p ∈ A ×ˢ A ×ˢ Icc 1 u ×ˢ Icc 1 u ↔
      p.1 ∈ A ∧ p.2.1 ∈ A ∧ p.2.2.1 ∈ Icc 1 u ∧ p.2.2.2 ∈ Icc 1 u := by
  simp [mem_product, and_assoc]

lemma sum_diff_interval_le {A : Finset ℕ} {u : ℕ} :
    ∑ i ∈ Icc 1 u, ∑ j ∈ Icc 1 u,
        Erdos241Counting.diffCount A ((j : ℤ) - i) ≤
      A.card ^ 2 * u := by
  classical
  let S := (A ×ˢ A ×ˢ Icc 1 u ×ˢ Icc 1 u).filter fun p =>
    (p.1 : ℤ) - p.2.1 = (p.2.2.2 : ℤ) - p.2.2.1
  have hS : S.card ≤ A.card ^ 2 * u := by
    have hmaps : ∀ p ∈ S, (p.1, p.2.1, p.2.2.1) ∈ A ×ˢ A ×ˢ Icc 1 u := by
      intro p hp
      obtain ⟨ha, hc, hi, _⟩ := mem_quad_prod.mp (mem_filter.mp hp).1
      exact mem_triple_prod.mpr ⟨ha, hc, hi⟩
    have hinj : Set.InjOn
        (fun p : ℕ × ℕ × ℕ × ℕ => (p.1, p.2.1, p.2.2.1)) S := by
      intro p hp q hq heq
      have hpS : p ∈ S := hp
      have hqS : q ∈ S := hq
      simp only [Prod.mk.injEq] at heq
      have hj : p.2.2.2 = q.2.2.2 := by
        have hp' := (mem_filter.mp hpS).2
        have hq' := (mem_filter.mp hqS).2
        omega
      exact Prod.ext heq.1 (Prod.ext heq.2.1 (Prod.ext heq.2.2 hj))
    have hcard := card_le_card_of_injOn
      (fun p : ℕ × ℕ × ℕ × ℕ => (p.1, p.2.1, p.2.2.1)) hmaps hinj
    refine hcard.trans ?_
    simp [card_product, Nat.card_Icc]
    ring_nf
    exact le_rfl
  have hrewrite :
      ∑ i ∈ Icc 1 u, ∑ j ∈ Icc 1 u,
          Erdos241Counting.diffCount A ((j : ℤ) - i) = S.card := by
    unfold Erdos241Counting.diffCount
    have hL :
        ∑ i ∈ Icc 1 u, ∑ j ∈ Icc 1 u,
            ((A ×ˢ A).filter fun p => (p.1 : ℤ) - p.2 = (j : ℤ) - i).card =
          ∑ ij ∈ Icc 1 u ×ˢ Icc 1 u,
            ((A ×ˢ A).filter fun q =>
              (q.1 : ℤ) - q.2 = (ij.2 : ℤ) - ij.1).card := by
      rw [sum_product]
    rw [hL]
    have hmaps : ∀ r ∈ S, (r.2.2.1, r.2.2.2) ∈ Icc 1 u ×ˢ Icc 1 u := by
      intro r hr
      obtain ⟨_, _, hi, hj⟩ := mem_quad_prod.mp (mem_filter.mp hr).1
      exact mem_product.mpr ⟨hi, hj⟩
    have hcard := card_eq_sum_card_fiberwise (s := S)
      (t := Icc 1 u ×ˢ Icc 1 u)
      (f := fun r : ℕ × ℕ × ℕ × ℕ => (r.2.2.1, r.2.2.2)) hmaps
    rw [hcard]
    refine sum_congr rfl ?_
    intro ij hij
    obtain ⟨hi, hj⟩ := mem_product.mp hij
    refine card_nbij'
      (fun q : ℕ × ℕ => (q.1, q.2, ij.1, ij.2))
      (fun r : ℕ × ℕ × ℕ × ℕ => (r.1, r.2.1)) ?_ ?_ ?_ ?_
    · intro q hq
      have hq' : q ∈ (A ×ˢ A).filter
          (fun q => (q.1 : ℤ) - q.2 = (ij.2 : ℤ) - ij.1) := hq
      obtain ⟨hqA, hdiff⟩ := mem_filter.mp hq'
      obtain ⟨ha, hc⟩ := mem_product.mp hqA
      refine mem_coe.mpr (mem_filter.mpr ⟨?_, rfl⟩)
      exact mem_filter.mpr ⟨mem_quad_prod.mpr ⟨ha, hc, hi, hj⟩, hdiff⟩
    · intro r hr
      have hr' : r ∈ S.filter (fun r => (r.2.2.1, r.2.2.2) = ij) := hr
      obtain ⟨hrS, hrij⟩ := mem_filter.mp hr'
      obtain ⟨hrA, hdiff⟩ := mem_filter.mp hrS
      obtain ⟨ha, hc, _, _⟩ := mem_quad_prod.mp hrA
      have hi' : r.2.2.1 = ij.1 := congrArg Prod.fst hrij
      have hj' : r.2.2.2 = ij.2 := congrArg Prod.snd hrij
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨ha, hc⟩, ?_⟩)
      simpa [hi', hj'] using hdiff
    · intro q _; rfl
    · intro r hr
      have hr' : r ∈ S.filter (fun r => (r.2.2.1, r.2.2.2) = ij) := hr
      have hrij : (r.2.2.1, r.2.2.2) = ij := (mem_filter.mp hr').2
      have hi' : r.2.2.1 = ij.1 := congrArg Prod.fst hrij
      have hj' : r.2.2.2 = ij.2 := congrArg Prod.snd hrij
      exact Prod.ext rfl (Prod.ext rfl (Prod.ext hi'.symm hj'.symm))
  rw [hrewrite]
  exact hS

lemma mixedInt_le_of_isBr3 {A : Finset ℕ} {u : ℕ}
    (hB : Erdos241Counting.IsBr 3 A) :
    mixedInt A u ≤ 2 * A.card * (u ^ 2 + A.card ^ 2 * u) := by
  have h16 := mixedInt_le_sum_lemma16 (u := u) hB
  have hcard : (Icc 1 u).card = u := by simp [Nat.card_Icc]
  have hsplit :
      ∑ i ∈ Icc 1 u, ∑ j ∈ Icc 1 u,
          2 * A.card * (1 + Erdos241Counting.diffCount A ((j : ℤ) - i)) =
        2 * A.card * (u ^ 2 +
          ∑ i ∈ Icc 1 u, ∑ j ∈ Icc 1 u,
            Erdos241Counting.diffCount A ((j : ℤ) - i)) := by
    calc
      ∑ i ∈ Icc 1 u, ∑ j ∈ Icc 1 u,
          2 * A.card * (1 + Erdos241Counting.diffCount A ((j : ℤ) - i))
          = ∑ i ∈ Icc 1 u, ∑ j ∈ Icc 1 u,
              (2 * A.card +
                2 * A.card * Erdos241Counting.diffCount A ((j : ℤ) - i)) := by
            refine sum_congr rfl ?_
            intro i _; refine sum_congr rfl ?_; intro j _; ring
      _ = ∑ i ∈ Icc 1 u, ∑ j ∈ Icc 1 u, 2 * A.card +
            ∑ i ∈ Icc 1 u, ∑ j ∈ Icc 1 u,
              2 * A.card * Erdos241Counting.diffCount A ((j : ℤ) - i) := by
            simp [sum_add_distrib]
      _ = 2 * A.card * u ^ 2 +
            2 * A.card *
              ∑ i ∈ Icc 1 u, ∑ j ∈ Icc 1 u,
                Erdos241Counting.diffCount A ((j : ℤ) - i) := by
            simp [hcard, sum_const, mul_sum, mul_comm, mul_left_comm]
            ring
      _ = 2 * A.card * (u ^ 2 +
            ∑ i ∈ Icc 1 u, ∑ j ∈ Icc 1 u,
              Erdos241Counting.diffCount A ((j : ℤ) - i)) := by
            ring
  have hdiff := sum_diff_interval_le (A := A) (u := u)
  have hle := h16.trans_eq hsplit
  have hbound :
      2 * A.card * (u ^ 2 +
          ∑ i ∈ Icc 1 u, ∑ j ∈ Icc 1 u,
            Erdos241Counting.diffCount A ((j : ℤ) - i)) ≤
        2 * A.card * (u ^ 2 + A.card ^ 2 * u) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_left hdiff _)
  exact hle.trans hbound

lemma mixedMoment_upper {N v u : ℕ} [NeZero (2 * N + v)]
    (hv : 0 < v) (huv : u < v) {A : Finset ℕ}
    (hA : A ⊆ Icc 1 N) (hB : Erdos241Counting.IsBr 3 A) :
    mixedMoment N v u A ≤
      ((2 * N + v : ℕ) : ℝ) *
        (2 * A.card * (u ^ 2 + A.card ^ 2 * u) : ℕ) := by
  rw [mixedMoment_eq_M_mixedInt hv huv hA]
  exact mul_le_mul_of_nonneg_left
    (by exact_mod_cast mixedInt_le_of_isBr3 (u := u) hB) (by positivity)


/-! ## Lower bound from Theorem 12 and Lemma 14 -/

lemma norm_fhat_eq_absFreq {N v : ℕ} [NeZero (2 * N + v)]
    {f : ZMod (2 * N + v) → ℂ} (hf : ∀ x, (f x).im = 0)
    (r : ZMod (2 * N + v)) :
    ‖fhat f r‖ = ‖fhat f ((absFreq r : ℕ) : ZMod (2 * N + v))‖ := by
  unfold absFreq
  by_cases h : r.val ≤ (2 * N + v) - r.val
  · simp [min_eq_left h]
  · have hge : (2 * N + v) - r.val ≤ r.val := le_of_not_ge h
    simp [min_eq_right hge]
    have hr0 : r ≠ 0 := by
      intro hz; subst hz; simp at h
    have hneg : (-r).val = (2 * N + v) - r.val := by
      rw [ZMod.neg_val, ite_eq_right hr0]
    have hcast : (((2 * N + v) - r.val : ℕ) : ZMod (2 * N + v)) = -r := by
      rw [← hneg, ZMod.natCast_zmod_val]
    rw [hcast, norm_fhat_neg_of_real hf]

lemma lowEnergy_eq_freqLE {N v X : ℕ} [NeZero (2 * N + v)]
    (hX2 : 2 * X < 2 * N + v) {f : ZMod (2 * N + v) → ℂ}
    (hf : ∀ x, (f x).im = 0) :
    lowEnergy N v X f =
      ∑ r ∈ freqLE N v X, ‖fhat f r‖ ^ 4 := by
  rw [lowEnergy_eq_two_sum hX2 hf]
  have hpair :=
    sum_freqLE_pair (N := N) (v := v) hX2
      (fun k => ‖fhat f ((k : ℕ) : ZMod (2 * N + v))‖ ^ 4)
  have hcongr :
      ∑ r ∈ freqLE N v X, ‖fhat f r‖ ^ 4 =
        ∑ r ∈ freqLE N v X,
          ‖fhat f ((absFreq r : ℕ) : ZMod (2 * N + v))‖ ^ 4 := by
    refine sum_congr rfl ?_
    intro r _
    rw [norm_fhat_eq_absFreq hf]
  rw [hcongr, hpair]

lemma lowEnergy_indicator_of_scaled {N v X : ℕ} [NeZero (2 * N + v)]
    (hN : 0 < N) {A : Finset ℕ} (hne : A.Nonempty)
    (hE : (1 / 7) * (N : ℝ) ^ 4 * (1 - 2048 * thm12Error N v X) ≤
      lowEnergy N v X (scaledInd N v A)) :
    (1 / 7) * (A.card : ℝ) ^ 4 * (1 - 2048 * thm12Error N v X) ≤
      lowEnergy N v X (indicatorZMod (2 * N + v) A) := by
  have hcard : (A.card : ℝ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr hne).ne'
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [lowEnergy_scaledInd hne] at hE
  have hscale : 0 < ((A.card : ℝ) / N) ^ 4 := by positivity
  have := mul_le_mul_of_nonneg_left hE hscale.le
  have hleft :
      ((A.card : ℝ) / N) ^ 4 *
          ((1 / 7) * (N : ℝ) ^ 4 * (1 - 2048 * thm12Error N v X)) =
        (1 / 7) * (A.card : ℝ) ^ 4 * (1 - 2048 * thm12Error N v X) := by
    field_simp [hN0]
  have hright :
      ((A.card : ℝ) / N) ^ 4 *
          (((N : ℝ) / A.card) ^ 4 *
            lowEnergy N v X (indicatorZMod (2 * N + v) A)) =
        lowEnergy N v X (indicatorZMod (2 * N + v) A) := by
    field_simp [hN0, hcard]
  rwa [hleft, hright] at this

lemma mixedMoment_lower {N v u X : ℕ} [NeZero (2 * N + v)]
    (hN : 0 < N) (hv : 0 < v) (hu : 0 < u) (huv : u < v) (hX : 0 < X)
    (hX2 : 2 * X < 2 * N + v) {A : Finset ℕ} (hA : A ⊆ Icc 1 N)
    {ε δ : ℝ} (hε : π * X * u / N ≤ ε) (hε1 : ε < 1) (hδ : δ ≤ 1)
    (hE : (1 / 7) * (A.card : ℝ) ^ 4 * (1 - δ) ≤
      lowEnergy N v X (indicatorZMod (2 * N + v) A)) :
    (A.card : ℝ) ^ 4 * (u : ℝ) ^ 2 *
        (1 + (1 - ε) ^ 2 * ((1 / 7) * (1 - δ))) ≤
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
          ((1 / 7) * (A.card : ℝ) ^ 4 * (1 - δ)) ≤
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
          (1 + (1 - ε) ^ 2 * ((1 / 7) * (1 - δ))) =
        (A.card : ℝ) ^ 4 * (u : ℝ) ^ 2 +
          ((u : ℝ) * (1 - ε)) ^ 2 *
            ((1 / 7) * (A.card : ℝ) ^ 4 * (1 - δ)) := by
    ring
  rw [h0, hrearr]
  linarith [hmulE, htail]

/-! ## Finite comparison -/

lemma card_cube_le_of_assembly {N v u X : ℕ} [NeZero (2 * N + v)]
    (hN : 0 < N) (hv : 0 < v) (hu : 0 < u) (huv : u < v) (hX : 0 < X)
    (hX2 : 2 * X < 2 * N + v) {A : Finset ℕ}
    (hA : A ⊆ Icc 1 N) (hB : Erdos241Counting.IsBr 3 A)
    (hne : A.Nonempty)
    {ε : ℝ} (hε : π * X * u / N ≤ ε) (hε1 : ε < 1)
    (hδ : 2048 * thm12Error N v X ≤ 1)
    (hledger :
      (1 / 7) * (N : ℝ) ^ 4 * (1 - 2048 * thm12Error N v X) ≤
        lowEnergy N v X (scaledInd N v A)) :
    (A.card : ℝ) ^ 3 *
        (1 + (1 - ε) ^ 2 * ((1 / 7) * (1 - 2048 * thm12Error N v X))) ≤
      ((2 * N + v : ℕ) : ℝ) * 2 *
        (1 + (A.card : ℝ) ^ 2 / u) := by
  have hE := lowEnergy_indicator_of_scaled hN hne hledger
  have hlow := mixedMoment_lower hN hv hu huv hX hX2 hA hε hε1 hδ hE
  have hupp := mixedMoment_upper hv huv hA hB
  have hcmp := hlow.trans hupp
  have huℝ : (0 : ℝ) < u := by exact_mod_cast hu
  have hcard : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr hne
  have hden : 0 < (u : ℝ) ^ 2 := by positivity
  have hdiv := div_le_div_of_nonneg_right hcmp hden.le
  have hL :
      ((A.card : ℝ) ^ 4 * (u : ℝ) ^ 2 *
          (1 + (1 - ε) ^ 2 * ((1 / 7) * (1 - 2048 * thm12Error N v X)))) /
          (u : ℝ) ^ 2 =
        (A.card : ℝ) ^ 4 *
          (1 + (1 - ε) ^ 2 * ((1 / 7) * (1 - 2048 * thm12Error N v X))) := by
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
          (1 + (1 - ε) ^ 2 * ((1 / 7) * (1 - 2048 * thm12Error N v X))) *
          (A.card : ℝ)⁻¹ =
        (A.card : ℝ) ^ 3 *
          (1 + (1 - ε) ^ 2 * ((1 / 7) * (1 - 2048 * thm12Error N v X))) := by
    field_simp [hcard.ne']
  have hsimpR :
      ((2 * N + v : ℕ) : ℝ) * 2 * A.card *
          (1 + (A.card : ℝ) ^ 2 / u) * (A.card : ℝ)⁻¹ =
        ((2 * N + v : ℕ) : ℝ) * 2 * (1 + (A.card : ℝ) ^ 2 / u) := by
    field_simp [hcard.ne']
  rwa [hsimp, hsimpR] at hmul


/-! ## Parameter choice `u, v, X` -/

/-- `v = 4 ⌊N^{7/8}⌋`, forced even enough for `4 ∣ v`. -/
noncomputable def greenV (N : ℕ) : ℕ :=
  4 * max 1 ⌊(N : ℝ) ^ (7 / 8 : ℝ)⌋₊

/-- `X = max 1 ⌊N^{2/7}⌋`. -/
noncomputable def greenX (N : ℕ) : ℕ :=
  max 1 ⌊(N : ℝ) ^ (2 / 7 : ℝ)⌋₊

/-- `u = max 1 ⌊N^{7/10}⌋`. -/
noncomputable def greenU (N : ℕ) : ℕ :=
  max 1 ⌊(N : ℝ) ^ (7 / 10 : ℝ)⌋₊

lemma greenV_pos (N : ℕ) : 0 < greenV N := by
  unfold greenV; omega

lemma greenX_pos (N : ℕ) : 0 < greenX N := by
  unfold greenX; omega

lemma greenU_pos (N : ℕ) : 0 < greenU N := by
  unfold greenU; omega

lemma four_dvd_greenV (N : ℕ) : 4 ∣ greenV N :=
  ⟨max 1 ⌊(N : ℝ) ^ (7 / 8 : ℝ)⌋₊, rfl⟩

lemma floor_rpow_le {N : ℕ} {α : ℝ} :
    (⌊(N : ℝ) ^ α⌋₊ : ℝ) ≤ (N : ℝ) ^ α :=
  Nat.floor_le (by positivity)


lemma greenV_le {N : ℕ} (hN : 1 ≤ N) :
    (greenV N : ℝ) ≤ 4 * (N : ℝ) ^ (7 / 8 : ℝ) := by
  have hfloor : 1 ≤ ⌊(N : ℝ) ^ (7 / 8 : ℝ)⌋₊ := by
    have : (1 : ℝ) ≤ (N : ℝ) ^ (7 / 8 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
    exact Nat.le_floor (by exact_mod_cast this)
  have hmax : max 1 ⌊(N : ℝ) ^ (7 / 8 : ℝ)⌋₊ = ⌊(N : ℝ) ^ (7 / 8 : ℝ)⌋₊ :=
    max_eq_right hfloor
  unfold greenV
  rw [hmax]
  have := floor_rpow_le (N := N) (α := (7 / 8 : ℝ))
  push_cast
  nlinarith

lemma greenX_le {N : ℕ} (hN : 1 ≤ N) :
    (greenX N : ℝ) ≤ (N : ℝ) ^ (2 / 7 : ℝ) := by
  have hfloor : 1 ≤ ⌊(N : ℝ) ^ (2 / 7 : ℝ)⌋₊ := by
    have : (1 : ℝ) ≤ (N : ℝ) ^ (2 / 7 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
    exact Nat.le_floor (by exact_mod_cast this)
  unfold greenX
  rw [max_eq_right hfloor]
  exact floor_rpow_le

lemma greenU_le {N : ℕ} (hN : 1 ≤ N) :
    (greenU N : ℝ) ≤ (N : ℝ) ^ (7 / 10 : ℝ) := by
  have hfloor : 1 ≤ ⌊(N : ℝ) ^ (7 / 10 : ℝ)⌋₊ := by
    have : (1 : ℝ) ≤ (N : ℝ) ^ (7 / 10 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
    exact Nat.le_floor (by exact_mod_cast this)
  unfold greenU
  rw [max_eq_right hfloor]
  exact floor_rpow_le

lemma greenV_ge {N : ℕ} (hN : 1 ≤ N) :
    4 * ((N : ℝ) ^ (7 / 8 : ℝ) - 1) ≤ (greenV N : ℝ) := by
  have hfloor : 1 ≤ ⌊(N : ℝ) ^ (7 / 8 : ℝ)⌋₊ := by
    have : (1 : ℝ) ≤ (N : ℝ) ^ (7 / 8 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
    exact Nat.le_floor (by exact_mod_cast this)
  have hmax : max 1 ⌊(N : ℝ) ^ (7 / 8 : ℝ)⌋₊ = ⌊(N : ℝ) ^ (7 / 8 : ℝ)⌋₊ :=
    max_eq_right hfloor
  unfold greenV
  rw [hmax]
  have hlt : (N : ℝ) ^ (7 / 8 : ℝ) < (⌊(N : ℝ) ^ (7 / 8 : ℝ)⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  push_cast
  nlinarith

lemma greenX_ge {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) ^ (2 / 7 : ℝ) - 1 ≤ (greenX N : ℝ) := by
  have hfloor : 1 ≤ ⌊(N : ℝ) ^ (2 / 7 : ℝ)⌋₊ := by
    have : (1 : ℝ) ≤ (N : ℝ) ^ (2 / 7 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
    exact Nat.le_floor (by exact_mod_cast this)
  unfold greenX
  rw [max_eq_right hfloor]
  have := Nat.lt_floor_add_one ((N : ℝ) ^ (2 / 7 : ℝ))
  linarith

lemma greenU_ge {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) ^ (7 / 10 : ℝ) - 1 ≤ (greenU N : ℝ) := by
  have hfloor : 1 ≤ ⌊(N : ℝ) ^ (7 / 10 : ℝ)⌋₊ := by
    have : (1 : ℝ) ≤ (N : ℝ) ^ (7 / 10 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
    exact Nat.le_floor (by exact_mod_cast this)
  unfold greenU
  rw [max_eq_right hfloor]
  have := Nat.lt_floor_add_one ((N : ℝ) ^ (7 / 10 : ℝ))
  linarith


lemma tendsto_nat_rpow_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ α) atTop atTop :=
  (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop

lemma tendsto_nat_rpow_neg {α : ℝ} (hα : 0 < α) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ (-α)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop

lemma eventually_const_le_rpow {C α : ℝ} (hα : 0 < α) :
    ∀ᶠ N : ℕ in atTop, C ≤ (N : ℝ) ^ α :=
  (tendsto_nat_rpow_atTop hα).eventually (eventually_ge_atTop C)

lemma eventually_rpow_neg_lt {C α : ℝ} (hC : 0 < C) (hα : 0 < α) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (-α) < C :=
  (tendsto_nat_rpow_neg hα).eventually (gt_mem_nhds hC)

lemma eventually_one_le : ∀ᶠ N : ℕ in atTop, 1 ≤ N :=
  eventually_ge_atTop 1

lemma eventually_green_hypotheses :
    ∀ᶠ N : ℕ in atTop,
      0 < N ∧ 1 ≤ N ∧ 0 < greenV N ∧ 4 ∣ greenV N ∧ 0 < greenX N ∧
        2 * greenX N < 2 * N + greenV N ∧ 0 < greenU N ∧ greenU N < greenV N ∧
        2 * (N : ℝ) ^ (7 / 8 : ℝ) ≤ greenV N ∧
        (1 / 2) * (N : ℝ) ^ (2 / 7 : ℝ) ≤ greenX N ∧
        (1 / 2) * (N : ℝ) ^ (7 / 10 : ℝ) ≤ greenU N := by
  filter_upwards [eventually_one_le,
    eventually_const_le_rpow (C := 2) (α := (7 / 8 : ℝ)) (by norm_num),
    eventually_const_le_rpow (C := 2) (α := (2 / 7 : ℝ)) (by norm_num),
    eventually_const_le_rpow (C := 2) (α := (7 / 10 : ℝ)) (by norm_num),
    eventually_const_le_rpow (C := 2) (α := (7 / 40 : ℝ)) (by norm_num)]
    with N hN hV2 hX2 hU2 hsep
  have hNpos : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hXle := greenX_le hN
  have hUle := greenU_le hN
  have hVge := greenV_ge hN
  have hXge := greenX_ge hN
  have hUge := greenU_ge hN
  have hX2mod : 2 * greenX N < 2 * N + greenV N := by
    have hpow : (N : ℝ) ^ (2 / 7 : ℝ) ≤ N := by
      have := Real.rpow_le_rpow_of_exponent_le (x := (N : ℝ))
        (by exact_mod_cast hN) (by norm_num : (2 / 7 : ℝ) ≤ 1)
      simpa using this
    have : (greenX N : ℝ) ≤ N := hXle.trans hpow
    have : greenX N ≤ N := by exact_mod_cast this
    have := greenV_pos N
    omega
  have hVlo : 2 * (N : ℝ) ^ (7 / 8 : ℝ) ≤ greenV N := by
    nlinarith [hVge, hV2]
  have hXlo : (1 / 2) * (N : ℝ) ^ (2 / 7 : ℝ) ≤ greenX N := by
    nlinarith [hXge, hX2]
  have hUlo : (1 / 2) * (N : ℝ) ^ (7 / 10 : ℝ) ≤ greenU N := by
    nlinarith [hUge, hU2]
  have huv : greenU N < greenV N := by
    have hsep' : (N : ℝ) ^ (7 / 8 : ℝ) =
        (N : ℝ) ^ (7 / 10 : ℝ) * (N : ℝ) ^ (7 / 40 : ℝ) := by
      rw [← Real.rpow_add hNR]; norm_num
    have hU' : (greenU N : ℝ) ≤ (N : ℝ) ^ (7 / 10 : ℝ) := hUle
    have hcmp : (N : ℝ) ^ (7 / 10 : ℝ) < 2 * (N : ℝ) ^ (7 / 8 : ℝ) := by
      rw [hsep']
      have hpos : 0 < (N : ℝ) ^ (7 / 10 : ℝ) := by positivity
      nlinarith [hsep, hpos]
    have : (greenU N : ℝ) < greenV N :=
      hU'.trans_lt (hcmp.trans_le hVlo)
    exact_mod_cast this
  exact ⟨hNpos, hN, greenV_pos N, four_dvd_greenV N, greenX_pos N, hX2mod,
    greenU_pos N, huv, hVlo, hXlo, hUlo⟩

lemma tendsto_interval_error :
    Tendsto (fun N : ℕ => π * greenX N * greenU N / N) atTop (𝓝 0) := by
  have hbound : ∀ᶠ N : ℕ in atTop,
      0 ≤ π * greenX N * greenU N / N ∧
        π * greenX N * greenU N / N ≤
          π * (N : ℝ) ^ (-(1 / 70 : ℝ)) := by
    filter_upwards [eventually_one_le] with N hN
    have hNpos : 0 < N := lt_of_lt_of_le (by norm_num) hN
    have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
    have hXle := greenX_le hN
    have hUle := greenU_le hN
    constructor
    · positivity
    · have hmul : (greenX N : ℝ) * greenU N ≤
          (N : ℝ) ^ (2 / 7 : ℝ) * (N : ℝ) ^ (7 / 10 : ℝ) :=
        mul_le_mul hXle hUle (by positivity) (by positivity)
      have hdiv := div_le_div_of_nonneg_right hmul hNR.le
      have hr :
          ((N : ℝ) ^ (2 / 7 : ℝ) * (N : ℝ) ^ (7 / 10 : ℝ)) / N =
            (N : ℝ) ^ (-(1 / 70 : ℝ)) := by
        rw [← Real.rpow_add hNR, ← Real.rpow_sub_one hNR.ne']
        congr 1
        norm_num
      have := mul_le_mul_of_nonneg_left (hdiv.trans_eq hr) Real.pi_pos.le
      convert this using 1
      ring
  have hπ : Tendsto (fun N : ℕ => π * (N : ℝ) ^ (-(1 / 70 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_nat_rpow_neg (α := (1 / 70 : ℝ)) (by norm_num)).const_mul π
  refine squeeze_zero' ?_ ?_ hπ
  · exact hbound.mono fun N hN => hN.1
  · exact hbound.mono fun N hN => hN.2

lemma tendsto_thm12Error_params :
    Tendsto (fun N : ℕ => thm12Error N (greenV N) (greenX N)) atTop (𝓝 0) := by
  have hbound : ∀ᶠ N : ℕ in atTop,
      0 ≤ thm12Error N (greenV N) (greenX N) ∧
        thm12Error N (greenV N) (greenX N) ≤
          4 * (N : ℝ) ^ (-(1 / 8 : ℝ)) + (N : ℝ) ^ (-(1 / 28 : ℝ)) +
            (N : ℝ) ^ (-(3 / 7 : ℝ)) := by
    filter_upwards [eventually_green_hypotheses] with N hN
    obtain ⟨hNpos, hN1, hV, _, hX, _, _, _, hVlo, hXlo, _⟩ := hN
    have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
    have hVle := greenV_le hN1
    have hXle := greenX_le hN1
    constructor
    · exact thm12Error_nonneg hNpos hV hX
    · unfold thm12Error
      have hvN : (greenV N : ℝ) / N ≤ 4 * (N : ℝ) ^ (-(1 / 8 : ℝ)) := by
        have := div_le_div_of_nonneg_right hVle hNR.le
        have hr : 4 * (N : ℝ) ^ (7 / 8 : ℝ) / N =
            4 * (N : ℝ) ^ (-(1 / 8 : ℝ)) := by
          rw [mul_div_assoc, ← Real.rpow_sub_one hNR.ne']
          norm_num
        exact this.trans_eq hr
      have hX2N : (greenX N : ℝ) ^ 2 / N ≤ (N : ℝ) ^ (-(3 / 7 : ℝ)) := by
        have hsq : (greenX N : ℝ) ^ 2 ≤ ((N : ℝ) ^ (2 / 7 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hXle 2
        have := div_le_div_of_nonneg_right hsq hNR.le
        have hr : ((N : ℝ) ^ (2 / 7 : ℝ)) ^ 2 / N =
            (N : ℝ) ^ (-(3 / 7 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            ← Real.rpow_sub_one hNR.ne']
          norm_num
        exact this.trans_eq hr
      have hmid :
          (N : ℝ) ^ 2 / ((greenV N : ℝ) ^ 2 * greenX N) ≤
            (N : ℝ) ^ (-(1 / 28 : ℝ)) := by
        have hden :
            (2 * (N : ℝ) ^ (7 / 8 : ℝ)) ^ 2 *
                ((1 / 2) * (N : ℝ) ^ (2 / 7 : ℝ)) ≤
              (greenV N : ℝ) ^ 2 * greenX N := by
          gcongr
        have hposlo :
            0 < (2 * (N : ℝ) ^ (7 / 8 : ℝ)) ^ 2 *
              ((1 / 2) * (N : ℝ) ^ (2 / 7 : ℝ)) := by positivity
        have hdiv := div_le_div_of_nonneg_left
          (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ 2) hposlo hden
        have hcalc :
            (N : ℝ) ^ 2 /
                ((2 * (N : ℝ) ^ (7 / 8 : ℝ)) ^ 2 *
                  ((1 / 2) * (N : ℝ) ^ (2 / 7 : ℝ))) =
              (1 / 2) * (N : ℝ) ^ (-(1 / 28 : ℝ)) := by
          have hpow :
              (2 * (N : ℝ) ^ (7 / 8 : ℝ)) ^ 2 *
                  ((1 / 2) * (N : ℝ) ^ (2 / 7 : ℝ)) =
                2 * (N : ℝ) ^ (7 / 4 + 2 / 7 : ℝ) := by
            rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (7 / 8 : ℝ)) 2,
              ← Real.rpow_mul (by positivity)]
            ring_nf
            rw [← Real.rpow_add hNR]
            ring
          rw [hpow]
          have : (N : ℝ) ^ 2 / (2 * (N : ℝ) ^ (7 / 4 + 2 / 7 : ℝ)) =
              (1 / 2) * ((N : ℝ) ^ 2 / (N : ℝ) ^ (7 / 4 + 2 / 7 : ℝ)) := by
            field_simp
          rw [this, ← Real.rpow_two, ← Real.rpow_sub hNR]
          congr 1
          norm_num
        have hhalf : (1 / 2) * (N : ℝ) ^ (-(1 / 28 : ℝ)) ≤
            (N : ℝ) ^ (-(1 / 28 : ℝ)) := by
          have : 0 ≤ (N : ℝ) ^ (-(1 / 28 : ℝ)) := by positivity
          nlinarith
        exact hdiv.trans (hcalc.trans_le hhalf)
      gcongr
  have hlim :
      Tendsto (fun N : ℕ =>
        4 * (N : ℝ) ^ (-(1 / 8 : ℝ)) + (N : ℝ) ^ (-(1 / 28 : ℝ)) +
          (N : ℝ) ^ (-(3 / 7 : ℝ))) atTop (𝓝 0) := by
    have h1 := (tendsto_nat_rpow_neg (α := (1 / 8 : ℝ)) (by norm_num)).const_mul (4 : ℝ)
    have h2 := tendsto_nat_rpow_neg (α := (1 / 28 : ℝ)) (by norm_num)
    have h3 := tendsto_nat_rpow_neg (α := (3 / 7 : ℝ)) (by norm_num)
    simpa using (h1.add h2).add h3
  refine squeeze_zero' ?_ ?_ hlim
  · exact hbound.mono fun N hN => hN.1
  · exact hbound.mono fun N hN => hN.2

lemma card_sq_le_of_cube {N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Icc 1 N) (hB : Erdos241Counting.IsBr 3 A) (hN : 1 ≤ N) :
    (A.card : ℝ) ^ 2 ≤ (18 * N : ℝ) ^ ((2 : ℝ) / 3) := by
  have hcube : (A.card : ℝ) ^ 3 ≤ 18 * N := by
    exact_mod_cast Erdos241Counting.cube_le hA hB
  have hcard0 : (0 : ℝ) ≤ A.card := by positivity
  have hN0 : (0 : ℝ) ≤ 18 * N := by positivity
  have := Real.rpow_le_rpow (by positivity) hcube (by norm_num : (0 : ℝ) ≤ 2 / 3)
  have hpow : ((A.card : ℝ) ^ 3) ^ ((2 : ℝ) / 3) = (A.card : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hcard0]
    norm_num
  rwa [hpow] at this

lemma tendsto_card_sq_div_u :
    Tendsto (fun N : ℕ => (18 * N : ℝ) ^ ((2 : ℝ) / 3) / greenU N) atTop (𝓝 0) := by
  have hbound : ∀ᶠ N : ℕ in atTop,
      0 ≤ (18 * N : ℝ) ^ ((2 : ℝ) / 3) / greenU N ∧
        (18 * N : ℝ) ^ ((2 : ℝ) / 3) / greenU N ≤
          2 * (18 : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ (-(1 / 30 : ℝ)) := by
    filter_upwards [eventually_green_hypotheses] with N hN
    obtain ⟨hNpos, hN1, _, _, _, _, hU, _, _, _, hUlo⟩ := hN
    have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
    have hUpos : (0 : ℝ) < greenU N := by exact_mod_cast hU
    constructor
    · positivity
    · have hdiv :
          (18 * N : ℝ) ^ ((2 : ℝ) / 3) / greenU N ≤
            (18 * N : ℝ) ^ ((2 : ℝ) / 3) /
              ((1 / 2) * (N : ℝ) ^ (7 / 10 : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hUlo
      have hrew :
          (18 * N : ℝ) ^ ((2 : ℝ) / 3) /
              ((1 / 2) * (N : ℝ) ^ (7 / 10 : ℝ)) =
            2 * (18 : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ (-(1 / 30 : ℝ)) := by
        have hmul : (18 * (N : ℝ)) ^ ((2 : ℝ) / 3) =
            (18 : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ ((2 : ℝ) / 3) :=
          Real.mul_rpow (by norm_num) hNR.le
        rw [hmul]
        field_simp
        rw [← Real.rpow_add hNR]
        norm_num
      exact hdiv.trans_eq hrew
  have hlim :
      Tendsto (fun N : ℕ =>
        2 * (18 : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ (-(1 / 30 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_nat_rpow_neg (α := (1 / 30 : ℝ)) (by norm_num)).const_mul
      (2 * (18 : ℝ) ^ ((2 : ℝ) / 3))
  refine squeeze_zero' ?_ ?_ hlim
  · exact hbound.mono fun N hN => hN.1
  · exact hbound.mono fun N hN => hN.2

/-! ## Assembly into `GreenWhiteInput (4/7)` -/

lemma eventually_small_errors :
    ∀ᶠ N : ℕ in atTop,
      π * greenX N * greenU N / N < 1 / 2 ∧
        2048 * thm12Error N (greenV N) (greenX N) < 1 / 2 := by
  have h1 := tendsto_interval_error.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have h2 := (tendsto_thm12Error_params.const_mul (2048 : ℝ)).eventually
    (gt_mem_nhds (by norm_num : (2048 : ℝ) * 0 < 1 / 2))
  filter_upwards [h1, h2] with N hN1 hN2
  exact ⟨hN1, by simpa using hN2⟩

lemma card_cube_bound_eventually
    (hledgerAll :
      ∀ (N v X : ℕ) (_ : NeZero (2 * N + v)) (f : ZMod (2 * N + v) → ℂ),
        0 < N → 0 < v → 4 ∣ v → 0 < X → 2 * X < 2 * N + v →
        SupportedMass N v f →
        (1 / 7) * (N : ℝ) ^ 4 * (1 - 2048 * thm12Error N v X) ≤
          lowEnergy N v X f) :
    ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Icc 1 N → Erdos241Counting.IsBr 3 A →
      (A.card : ℝ) ^ 3 ≤
        ((2 * N + greenV N : ℕ) : ℝ) * 2 *
            (1 + (A.card : ℝ) ^ 2 / greenU N) /
          (1 + (1 - π * greenX N * greenU N / N) ^ 2 *
            ((1 / 7) * (1 - 2048 * thm12Error N (greenV N) (greenX N)))) := by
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
    have hfin := card_cube_le_of_assembly hNpos hV hU huv hX hX2 hA hB hne
      (le_rfl) hε1 hδ1 hledger
    have hden :
        0 < 1 + (1 - π * greenX N * greenU N / N) ^ 2 *
          ((1 / 7) * (1 - 2048 * thm12Error N (greenV N) (greenX N))) := by
      have : 0 ≤ (1 - π * greenX N * greenU N / N) ^ 2 := sq_nonneg _
      have : 0 ≤ 1 - 2048 * thm12Error N (greenV N) (greenX N) := by linarith
      nlinarith
    exact (le_div_iff₀ hden).mpr hfin
  · have : A = ∅ := not_nonempty_iff_eq_empty.mp hne
    subst this
    have hden :
        0 < 1 + (1 - π * greenX N * greenU N / N) ^ 2 *
          ((1 / 7) * (1 - 2048 * thm12Error N (greenV N) (greenX N))) := by
      nlinarith [sq_nonneg (1 - π * (greenX N : ℝ) * greenU N / N), hε, hδ]
    have hnum : (0 : ℝ) ≤ ((2 * N + greenV N : ℕ) : ℝ) * 2 := by positivity
    simpa using div_nonneg hnum hden.le

lemma tendsto_assembly_ratio :
    Tendsto (fun N : ℕ =>
      ((2 * N + greenV N : ℕ) : ℝ) * 2 *
          (1 + (18 * N : ℝ) ^ ((2 : ℝ) / 3) / greenU N) /
        (1 + (1 - π * greenX N * greenU N / N) ^ 2 *
          ((1 / 7) * (1 - 2048 * thm12Error N (greenV N) (greenX N)))) /
        N) atTop (𝓝 (7 / 2)) := by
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
          ((1 / 7) * (1 - 2048 * thm12Error N (greenV N) (greenX N))))
        atTop (𝓝 (8 / 7)) := by
    have h1ε : Tendsto (fun N : ℕ => 1 - π * greenX N * greenU N / N)
        atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hε
    have h1δ : Tendsto (fun N : ℕ =>
        1 - 2048 * thm12Error N (greenV N) (greenX N)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hδ.const_mul 2048)
    have := ((h1ε.pow 2).mul (h1δ.const_mul (1 / 7))).const_add 1
    convert this using 1
    norm_num
  have hden0 : (8 / 7 : ℝ) ≠ 0 := by norm_num
  have := hnum.div hden hden0
  have hrew : ∀ᶠ N : ℕ in atTop,
      ((2 * N + greenV N : ℕ) : ℝ) * 2 *
          (1 + (18 * N : ℝ) ^ ((2 : ℝ) / 3) / greenU N) /
        (1 + (1 - π * greenX N * greenU N / N) ^ 2 *
          ((1 / 7) * (1 - 2048 * thm12Error N (greenV N) (greenX N)))) /
        N =
      (((2 * N + greenV N : ℕ) : ℝ) / N * 2 *
          (1 + (18 * N : ℝ) ^ ((2 : ℝ) / 3) / greenU N)) /
        (1 + (1 - π * greenX N * greenU N / N) ^ 2 *
          ((1 / 7) * (1 - 2048 * thm12Error N (greenV N) (greenX N)))) := by
    filter_upwards [eventually_one_le] with N hN
    have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    field_simp [hNR]
  have hlim := Tendsto.congr' (hrew.mono fun N hN => hN.symm) this
  convert hlim using 1
  norm_num

/-- The §6 interval assembly: a completed Theorem 12 ledger yields
`GreenWhiteInput (4/7)`. -/
theorem greenB3IntervalAssembly : Green241Assembly.GreenB3IntervalAssembly := by
  intro hledger
  -- The landed ledger is the hypothesis; the argument below uses it only
  -- through the scaled indicator, which satisfies `SupportedMass`.
  have hratio := tendsto_assembly_ratio
  have hcube := card_cube_bound_eventually hledger
  -- Build the little-o error from the ratio tending to `7/2`.
  let ratio : ℕ → ℝ := fun N =>
    ((2 * N + greenV N : ℕ) : ℝ) * 2 *
        (1 + (18 * N : ℝ) ^ ((2 : ℝ) / 3) / greenU N) /
      (1 + (1 - π * greenX N * greenU N / N) ^ 2 *
        ((1 / 7) * (1 - 2048 * thm12Error N (greenV N) (greenX N)))) /
      N
  have hratio' : Tendsto ratio atTop (𝓝 (7 / 2)) := hratio
  let η : ℕ → ℝ := fun N => max (ratio N / (7 / 2) - 1) 0
  have hη : Tendsto η atTop (𝓝 0) := by
    have hdiv : Tendsto (fun N => ratio N / (7 / 2)) atTop (𝓝 1) := by
      simpa using hratio'.div_const (7 / 2)
    have hsub : Tendsto (fun N => ratio N / (7 / 2) - 1) atTop (𝓝 0) := by
      simpa using hdiv.sub_const 1
    have hmax : Tendsto (fun N => max (ratio N / (7 / 2) - 1) 0) atTop (𝓝 0) := by
      simpa only [max_self] using
        hsub.max (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    simpa [η] using hmax
  let ε : ℕ → ℝ := fun N =>
    (7 / 2 : ℝ) ^ ((1 : ℝ) / 3) * ((1 + η N) ^ ((1 : ℝ) / 3) - 1)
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
      simpa [ε] using hsub.const_mul ((7 / 2 : ℝ) ^ ((1 : ℝ) / 3))
    exact (Asymptotics.isLittleO_one_iff ℝ).2 hεt
  refine ⟨ε, hεo, ?_⟩
  filter_upwards [hcube, eventually_green_hypotheses, eventually_small_errors,
    hratio'.eventually (Metric.ball_mem_nhds (7 / 2) (by norm_num : (0 : ℝ) < 1))]
    with N hbound hhyp hsmall hball
  obtain ⟨A, hA, hB, hcard⟩ := Erdos241Counting.exists_maximizer N 3
  have hNpos : 0 < N := hhyp.1
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hratio_pos : 0 < ratio N := by
    have : ratio N ∈ Metric.ball (7 / 2) 1 := hball
    have := Metric.mem_ball.mp this
    have : |(ratio N) - 7 / 2| < 1 := by simpa [Real.dist_eq] using this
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
            ((1 / 7) * (1 - 2048 * thm12Error N (greenV N) (greenX N))) := by
        have hε' : π * greenX N * greenU N / N < 1 / 2 := hsmall.1
        have hδ' : 2048 * thm12Error N (greenV N) (greenX N) < 1 / 2 := hsmall.2
        nlinarith [sq_nonneg (1 - π * greenX N * greenU N / N)]
      have hle :
          ((2 * N + greenV N : ℕ) : ℝ) * 2 *
              (1 + (A.card : ℝ) ^ 2 / greenU N) /
            (1 + (1 - π * greenX N * greenU N / N) ^ 2 *
              ((1 / 7) * (1 - 2048 * thm12Error N (greenV N) (greenX N)))) ≤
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
                ((1 / 7) * (1 - 2048 * thm12Error N (greenV N) (greenX N)))) := by
          unfold ratio
          field_simp [hNR.ne']
        rwa [hratio_eq]
      exact h1.trans hle
    · have : A.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hne)
      simp [this]
      positivity
  have hf : (Erdos241Counting.f N 3 : ℝ) = A.card := by exact_mod_cast hcard.symm
  have hηge : ratio N ≤ (7 / 2) * (1 + η N) := by
    have : ratio N / (7 / 2) - 1 ≤ η N := le_max_left _ _
    have h72 : (0 : ℝ) < 7 / 2 := by norm_num
    nlinarith
  have hcube' : (Erdos241Counting.f N 3 : ℝ) ^ 3 ≤
      (7 / 2) * (1 + η N) * N := by
    rw [hf]
    exact hA3.trans (mul_le_mul_of_nonneg_right hηge hNR.le)
  have hroot :
      (Erdos241Counting.f N 3 : ℝ) ≤
        ((7 / 2) * (1 + η N) * N) ^ ((1 : ℝ) / 3) := by
    have hf0 : (0 : ℝ) ≤ Erdos241Counting.f N 3 := by positivity
    have hrhs : 0 ≤ (7 / 2) * (1 + η N) * N := by
      have : 0 ≤ η N := le_max_right _ _
      positivity
    have := Real.rpow_le_rpow (by positivity) hcube' (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hpow : ((Erdos241Counting.f N 3 : ℝ) ^ 3) ^ ((1 : ℝ) / 3) =
        Erdos241Counting.f N 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hf0]
      norm_num
    rwa [hpow] at this
  have hsplit :
      ((7 / 2) * (1 + η N) * N) ^ ((1 : ℝ) / 3) =
        (7 / 2 : ℝ) ^ ((1 : ℝ) / 3) * (1 + η N) ^ ((1 : ℝ) / 3) *
          (N : ℝ) ^ ((1 : ℝ) / 3) := by
    have hη0 : 0 ≤ 1 + η N := by
      have : 0 ≤ η N := le_max_right _ _
      linarith
    rw [Real.mul_rpow (by positivity) hNR.le, Real.mul_rpow (by norm_num) hη0]
  have hεeq :
      (7 / 2 : ℝ) ^ ((1 : ℝ) / 3) * (1 + η N) ^ ((1 : ℝ) / 3) =
        (7 / 2 : ℝ) ^ ((1 : ℝ) / 3) + ε N := by
    unfold ε
    ring
  have hconst : (2 / (4 / 7 : ℝ)) ^ ((1 : ℝ) / 3) = (7 / 2 : ℝ) ^ ((1 : ℝ) / 3) := by
    norm_num
  rw [hconst]
  refine hroot.trans ?_
  rw [hsplit, ← hεeq]

/-- Unconditional Green–White input at constant `4/7`. -/
theorem greenWhiteInput_four_sevenths :
    Erdos241Counting.GreenWhiteInput (4 / 7) :=
  Green241Assembly.green_b3_upper_bound_of_assembly greenB3IntervalAssembly

/-- Green's counting bound `f(N) ≤ ((7/2)^{1/3} + o(1)) N^{1/3}`. -/
theorem green_b3_counting_bound :
    ∃ ε : ℕ → ℝ, ε =o[atTop] (fun _ ↦ (1 : ℝ)) ∧
      ∀ᶠ N in atTop, (Erdos241Counting.f N 3 : ℝ) ≤
        ((7 / 2 : ℝ) ^ ((1 : ℝ) / 3) + ε N) * (N : ℝ) ^ ((1 : ℝ) / 3) := by
  obtain ⟨ε, hε, hbound⟩ := greenWhiteInput_four_sevenths
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hbound] with N hN
  have hconst : (2 / (4 / 7 : ℝ)) = 7 / 2 := by norm_num
  simpa [hconst] using hN

/-! ## Negative controls -/

/-- Dropping `B₃`: `{1,…,5}` is not a `B₃` set. -/
theorem not_isBr3_Icc_one_five : ¬ Erdos241Counting.IsBr 3 (Icc 1 5) := by
  intro h
  have hsum : ({1, 2, 5} : Multiset ℕ).sum = ({1, 3, 4} : Multiset ℕ).sum := by
    decide
  have hne : ({1, 2, 5} : Multiset ℕ) ≠ {1, 3, 4} := by decide
  exact hne (h {1, 2, 5} {1, 3, 4} (by decide) (by decide)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp)
    hsum)

/-- Lemma 16 fails on `{1,…,5}` at difference `1`, so the `B₃` hypothesis is
load-bearing for the mixed-count upper bound. -/
theorem lemma16_fails_without_b3 :
    ¬ (GreenB3.quadCount (AZ (Icc 1 5)) 1 ≤
        2 * (Icc 1 5).card * (1 + Erdos241Counting.diffCount (Icc 1 5) 1)) := by
  decide

/-- The counting conclusion fails without `B₃`: `|{1,…,8}|³ = 512 > (7/2)·8`. -/
theorem counting_bound_needs_b3 :
    ¬ ((Icc 1 8).card ^ 3 ≤ (7 / 2 : ℝ) * 8) := by
  norm_num [Nat.card_Icc]

/-- Wrap control: with `u = v + 3`, two admissible triple sums collide
modulo `2N+v`.  The hypothesis `u < v` is what keeps the residues injective
on the range of `a+b+i`. -/
theorem wrap_collision_of_large_u :
    let N := 5
    let v := 4
    let u := 7
    ((1 + 1 + 1 : ℕ) : ZMod (2 * N + v)) =
        ((1 + 1 + 1 + (2 * N + v) : ℕ) : ZMod (2 * N + v)) ∧
      1 + 1 + 1 ≠ 1 + 1 + 1 + (2 * N + v) ∧
      1 + 1 + (1 + (2 * N + v)) ≤ 2 * N + u := by
  decide

/-- The zero interval contributes no mixed smoothing: `u = 0` makes the
interval transform vanish, so Lemma 14 cannot supply a positive lower bound. -/
theorem interval_zero_fhat (N v : ℕ) [NeZero (2 * N + v)]
    (r : ZMod (2 * N + v)) :
    fhat (intervalInd (2 * N + v) 0) r = 0 := by
  rw [fhat_interval (M := 2 * N + v) (u := 0)
    (Nat.pos_of_ne_zero (NeZero.ne _))]
  simp

end

end Green241B3Interval

#print axioms Green241B3Interval.greenB3IntervalAssembly
#print axioms Green241B3Interval.greenWhiteInput_four_sevenths
#print axioms Green241B3Interval.green_b3_counting_bound
#print axioms Green241B3Interval.not_isBr3_Icc_one_five
#print axioms Green241B3Interval.lemma16_fails_without_b3
#print axioms Green241B3Interval.counting_bound_needs_b3
#print axioms Green241B3Interval.wrap_collision_of_large_u
#print axioms Green241B3Interval.interval_zero_fhat
#print axioms Green241B3Interval.mixedMoment_eq_M_mixedInt
#print axioms Green241B3Interval.mixedInt_le_of_isBr3
#print axioms Green241B3Interval.card_cube_le_of_assembly
