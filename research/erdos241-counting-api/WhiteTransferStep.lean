/-
Erdős #241 — transfer certificate, analytic half: the step-profile
discretization bound.

Label: THEOREM (unconditional, Fourier-free).

Classical ingredient (credited, not ours): the discretization step in
White's Corollary 3 (E. P. White, "An optimal L² autoconvolution
inequality", Canad. Math. Bull. 67 (2024) 108–121): a finite multiset of
grid positions becomes an admissible step profile whose autoconvolution
energy is controlled by the additive energy of the positions.

Statement.  Let `P` be a nonempty finite index set, `σ : ι → ℕ` grid
positions with `σ p + 1 ≤ L`, `h = 1/L`, and

  `stepF P σ L x = (L/|P|) · Σ_{p∈P} 1_{[0,h)}(x + 1/2 - σ p · h)`.

Then `stepF` is admissible (`White241Mu2.Admissible`: integrable,
nonnegative, supported in `[-1/2,1/2]`, bounded, mass `1`) and

  `energy (stepF P σ L) ≤ L · Q / |P|⁴`,
  `Q = #{(p,q,p',q') ∈ P⁴ : σ p + σ q = σ p' + σ q'}` (as a real sum).

Proof: `f*f = (L/|P|)² Σ_n c_n T(·+1-nh)` with `T = 1_{[0,h)} ⋆ 1_{[0,h)}`
(translation invariance of Lebesgue measure), pointwise weighted
Cauchy–Schwarz `(Σ c_n T_n)² ≤ (Σ c_n² T_n)(Σ T_n)`, `Σ_n T_n ≤ h`
(disjoint grid cells), `∫ T = h²` (Mathlib `integral_convolution`), and
`Σ_n c_n² = Q`.
-/
import WhiteMu2FirstStep
import Mathlib.Analysis.Convolution
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open MeasureTheory Set Finset
open scoped Convolution
open White241Mu2

namespace White241Transfer

/-! ## The unit box and its self-convolution -/

/-- Indicator of `[0,h)`. -/
noncomputable def box (h : ℝ) : ℝ → ℝ := (Ico (0 : ℝ) h).indicator (fun _ => (1 : ℝ))

theorem box_apply (h x : ℝ) : box h x = if x ∈ Ico (0 : ℝ) h then 1 else 0 := by
  rw [box, Set.indicator_apply]

theorem box_nonneg (h x : ℝ) : 0 ≤ box h x := by
  rw [box_apply]; split_ifs <;> norm_num

theorem box_le_one (h x : ℝ) : box h x ≤ 1 := by
  rw [box_apply]; split_ifs <;> norm_num

theorem box_measurable (h : ℝ) : Measurable (box h) :=
  measurable_const.indicator measurableSet_Ico

theorem box_integrable (h : ℝ) : Integrable (box h) :=
  (integrableOn_const (by simp [Real.volume_Ico])).integrable_indicator measurableSet_Ico

theorem integral_box {h : ℝ} (hh : 0 ≤ h) : ∫ x, box h x = h := by
  rw [box, integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico_of_le hh]
  simp

theorem norm_box_le (h x : ℝ) : ‖box h x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (box_nonneg h x)]; exact box_le_one h x

/-- `T = 1_{[0,h)} ⋆ 1_{[0,h)}` (tent of width `2h`, height `h`). -/
noncomputable def tent (h : ℝ) (s : ℝ) : ℝ := ∫ z, box h z * box h (s - z)

theorem tent_eq_conv (h : ℝ) :
    tent h = box h ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] box h := rfl

theorem tent_nonneg (h s : ℝ) : 0 ≤ tent h s :=
  integral_nonneg fun z => mul_nonneg (box_nonneg h z) (box_nonneg h (s - z))

theorem tent_integrable (h : ℝ) : Integrable (tent h) := by
  rw [tent_eq_conv]
  exact (box_integrable h).integrable_convolution _ (box_integrable h)

theorem integral_tent {h : ℝ} (hh : 0 ≤ h) : ∫ s, tent h s = h ^ 2 := by
  rw [tent_eq_conv, integral_convolution _ (box_integrable h) (box_integrable h),
    integral_box hh]
  simp [sq]

theorem integral_tent_shift {h : ℝ} (hh : 0 ≤ h) (a : ℝ) :
    ∫ s, tent h (s + a) = h ^ 2 := by
  rw [integral_add_right_eq_self (fun s => tent h s) a, integral_tent hh]

theorem integrable_box_mul_box (h a b t : ℝ) :
    Integrable (fun y => box h (y + a) * box h (t - y + b)) := by
  refine ((box_integrable h).comp_add_right a).mul_bdd (c := 1) ?_ ?_
  · exact ((box_measurable h).comp
      ((measurable_const.sub measurable_id).add_const b)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun y => norm_box_le h _

/-- Translation: `∫ 1_{[0,h)}(y+a) 1_{[0,h)}(t-y+b) dy = T(t+a+b)`. -/
theorem integral_box_mul_box (h a b t : ℝ) :
    ∫ y, box h (y + a) * box h (t - y + b) = tent h (t + a + b) := by
  rw [tent, ← integral_add_right_eq_self (fun z => box h z * box h (t + a + b - z)) a]
  congr 1
  funext y
  congr 2
  ring

/-- Disjoint grid cells: `Σ_{n<M} 1_{[0,h)}(x - n h) ≤ 1`. -/
theorem sum_box_shift_le_one {h : ℝ} (hh : 0 < h) (x : ℝ) (M : ℕ) :
    ∑ n ∈ Finset.range M, box h (x - n * h) ≤ 1 := by
  simp_rw [box_apply]
  rw [Finset.sum_boole]
  have hcard : (#{n ∈ Finset.range M | x - ((n : ℕ) : ℝ) * h ∈ Ico (0 : ℝ) h}) ≤ 1 := by
    rw [Finset.card_le_one]
    intro n hn n' hn'
    simp only [Finset.mem_filter, Set.mem_Ico] at hn hn'
    have h1 : (n : ℝ) < n' + 1 := by
      have : (n : ℝ) * h < ((n' : ℝ) + 1) * h := by nlinarith [hn.2.1, hn'.2.2]
      exact lt_of_mul_lt_mul_right this hh.le
    have h2 : (n' : ℝ) < n + 1 := by
      have : (n' : ℝ) * h < ((n : ℝ) + 1) * h := by nlinarith [hn'.2.1, hn.2.2]
      exact lt_of_mul_lt_mul_right this hh.le
    have h1' : n < n' + 1 := by exact_mod_cast h1
    have h2' : n' < n + 1 := by exact_mod_cast h2
    omega
  exact_mod_cast hcard

/-- `Σ_{n<M} T(s - n h) ≤ h`. -/
theorem sum_tent_shift_le {h : ℝ} (hh : 0 < h) (s : ℝ) (M : ℕ) :
    ∑ n ∈ Finset.range M, tent h (s - n * h) ≤ h := by
  have hint : ∀ n ∈ Finset.range M,
      Integrable (fun z => box h z * box h (s - n * h - z)) := by
    intro n _
    have := integrable_box_mul_box h 0 (-(n * h)) s
    refine this.congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [add_zero]
    congr 2; ring
  calc ∑ n ∈ Finset.range M, tent h (s - n * h)
      = ∫ z, ∑ n ∈ Finset.range M, box h z * box h (s - n * h - z) := by
        rw [integral_finsetSum _ hint]; rfl
    _ ≤ ∫ z, box h z := by
        refine integral_mono (integrable_finsetSum _ hint) (box_integrable h) ?_
        intro z
        dsimp only
        rw [← Finset.mul_sum]
        have hsum : ∑ n ∈ Finset.range M, box h (s - n * h - z) ≤ 1 := by
          have := sum_box_shift_le_one hh (s - z) M
          refine le_trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_)) this
          congr 1; ring
        calc box h z * ∑ n ∈ Finset.range M, box h (s - n * h - z) ≤ box h z * 1 :=
              mul_le_mul_of_nonneg_left hsum (box_nonneg h z)
          _ = box h z := mul_one _
    _ = h := integral_box hh.le

/-! ## The step profile -/

variable {ι : Type*}

/-- Step profile with one cell of mass `1/|P|` at each grid position. -/
noncomputable def stepF (P : Finset ι) (σ : ι → ℕ) (L : ℕ) (x : ℝ) : ℝ :=
  ((L : ℝ) / P.card) * ∑ p ∈ P, box (1 / (L : ℝ)) (x + (1 / 2 - σ p * (1 / (L : ℝ))))

theorem stepF_nonneg (P : Finset ι) (σ : ι → ℕ) (L : ℕ) (x : ℝ) :
    0 ≤ stepF P σ L x :=
  mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ => box_nonneg _ _)

theorem stepF_integrable (P : Finset ι) (σ : ι → ℕ) (L : ℕ) :
    Integrable (stepF P σ L) :=
  (integrable_finsetSum _ fun _ _ => (box_integrable _).comp_add_right _).const_mul _

theorem stepF_admissible {P : Finset ι} {σ : ι → ℕ} {L : ℕ} (hL : 0 < L)
    (hP : P.Nonempty) (hσ : ∀ p ∈ P, σ p + 1 ≤ L) : Admissible (stepF P σ L) := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hPr : (0 : ℝ) < P.card := by exact_mod_cast hP.card_pos
  refine ⟨stepF_integrable P σ L, stepF_nonneg P σ L, ?_, ?_, ?_⟩
  · intro x hx
    rw [stepF]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun p hp => ?_)
    rw [box_apply, ite_eq_right]
    rintro ⟨h0, h1⟩
    apply hx
    have hσp : ((σ p : ℝ) + 1) ≤ L := by exact_mod_cast hσ p hp
    have hσ0 : (0 : ℝ) ≤ σ p := Nat.cast_nonneg _
    have hdiv : ((σ p : ℝ) + 1) * (1 / (L : ℝ)) ≤ 1 := by
      rw [mul_one_div, div_le_one hLr]; exact hσp
    have hpos : (0 : ℝ) ≤ σ p * (1 / (L : ℝ)) := by positivity
    constructor <;> nlinarith
  · refine ⟨(L : ℝ) / P.card * P.card, fun x => ?_⟩
    rw [stepF]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hLr.le hPr.le)
    calc ∑ p ∈ P, box (1 / (L : ℝ)) (x + (1 / 2 - σ p * (1 / (L : ℝ))))
        ≤ ∑ _p ∈ P, (1 : ℝ) := Finset.sum_le_sum fun _ _ => box_le_one _ _
      _ = P.card := by simp
  · unfold stepF
    rw [integral_const_mul,
      integral_finsetSum _ fun _ _ => (box_integrable _).comp_add_right _]
    simp_rw [integral_add_right_eq_self (fun x => box (1 / (L : ℝ)) x),
      integral_box (by positivity : (0 : ℝ) ≤ 1 / (L : ℝ))]
    simp only [Finset.sum_const, nsmul_eq_mul]
    field_simp

/-! ## Autoconvolution of the step profile -/

theorem autoconv_stepF (P : Finset ι) (σ : ι → ℕ) (L : ℕ) (t : ℝ) :
    autoconv (stepF P σ L) t =
      ((L : ℝ) / P.card) ^ 2 * ∑ p ∈ P, ∑ q ∈ P,
        tent (1 / (L : ℝ)) (t + 1 - ((σ p + σ q : ℕ) : ℝ) * (1 / (L : ℝ))) := by
  set h : ℝ := 1 / (L : ℝ)
  set K : ℝ := (L : ℝ) / P.card
  rw [autoconv_apply]
  have hpt : ∀ y, stepF P σ L y * stepF P σ L (t - y) =
      K ^ 2 * ∑ p ∈ P, ∑ q ∈ P,
        box h (y + (1 / 2 - σ p * h)) * box h (t - y + (1 / 2 - σ q * h)) := by
    intro y
    simp only [stepF]
    rw [mul_mul_mul_comm, Finset.sum_mul_sum, sq]
  simp_rw [hpt]
  rw [integral_const_mul]
  congr 1
  rw [integral_finsetSum _ fun _ _ =>
    integrable_finsetSum _ fun _ _ => integrable_box_mul_box _ _ _ _]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ fun _ _ => integrable_box_mul_box _ _ _ _]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [integral_box_mul_box]
  congr 1
  push_cast
  ring

/-- Count of pairs with position sum `n`. -/
noncomputable def pairCnt (P : Finset ι) (σ : ι → ℕ) (n : ℕ) : ℝ :=
  ∑ p ∈ P, ∑ q ∈ P, if σ p + σ q = n then 1 else 0

theorem pairCnt_nonneg (P : Finset ι) (σ : ι → ℕ) (n : ℕ) : 0 ≤ pairCnt P σ n :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

/-- Grouping by the position sum. -/
theorem sum_pairs_eq (P : Finset ι) (σ : ι → ℕ) (M : ℕ)
    (hM : ∀ p ∈ P, ∀ q ∈ P, σ p + σ q < M) (F : ℕ → ℝ) :
    ∑ p ∈ P, ∑ q ∈ P, F (σ p + σ q) = ∑ n ∈ Finset.range M, pairCnt P σ n * F n := by
  have h1 : ∀ p ∈ P, ∀ q ∈ P, F (σ p + σ q) =
      ∑ n ∈ Finset.range M, (if σ p + σ q = n then 1 else 0) * F n := by
    intro p hp q hq
    simp_rw [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 (hM p hp q hq))]
  rw [Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => h1 p hp q hq]
  rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [pairCnt, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul]

/-- Quadruple additive energy of the positions, as a real sum. -/
noncomputable def quadEnergy (P : Finset ι) (σ : ι → ℕ) : ℝ :=
  ∑ p ∈ P, ∑ q ∈ P, ∑ p' ∈ P, ∑ q' ∈ P, if σ p + σ q = σ p' + σ q' then 1 else 0

theorem sum_pairCnt_sq (P : Finset ι) (σ : ι → ℕ) (M : ℕ)
    (hM : ∀ p ∈ P, ∀ q ∈ P, σ p + σ q < M) :
    ∑ n ∈ Finset.range M, pairCnt P σ n ^ 2 = quadEnergy P σ := by
  have hsq : ∀ n, pairCnt P σ n ^ 2 = ∑ p ∈ P, ∑ q ∈ P, ∑ p' ∈ P, ∑ q' ∈ P,
      (if σ p + σ q = n then (1 : ℝ) else 0) * (if σ p' + σ q' = n then 1 else 0) := by
    intro n
    rw [sq, pairCnt, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p' _ => ?_
    rw [Finset.mul_sum]
  simp_rw [hsq]
  rw [quadEnergy, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q' _ => ?_
  simp_rw [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 (hM p hp q hq))]
  by_cases h : σ p + σ q = σ p' + σ q'
  · rw [ite_eq_left h.symm, ite_eq_left h]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

/-- Weighted Cauchy–Schwarz for nonnegative weights. -/
theorem sq_sum_le_weighted {s : Finset ℕ} (c T : ℕ → ℝ) (hT : ∀ n ∈ s, 0 ≤ T n) :
    (∑ n ∈ s, c n * T n) ^ 2 ≤ (∑ n ∈ s, c n ^ 2 * T n) * ∑ n ∈ s, T n :=
  Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (fun n hn => mul_nonneg (sq_nonneg _) (hT n hn)) hT (fun n _ => le_of_eq (by ring))

/-- **Step-profile discretization bound** (classical, White Cor. 3
direction): `energy (stepF) ≤ L · Q / |P|⁴`. -/
theorem energy_stepF_le {P : Finset ι} {σ : ι → ℕ} {L : ℕ} (hL : 0 < L)
    (hP : P.Nonempty) (hσ : ∀ p ∈ P, σ p + 1 ≤ L) :
    energy (stepF P σ L) ≤ (L : ℝ) * quadEnergy P σ / (P.card : ℝ) ^ 4 := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hPr : (0 : ℝ) < P.card := by exact_mod_cast hP.card_pos
  have hadm := stepF_admissible hL hP hσ
  set h : ℝ := 1 / (L : ℝ) with hh_def
  have hh : 0 < h := by positivity
  set K : ℝ := (L : ℝ) / P.card with hK
  set M : ℕ := 2 * L
  have hM : ∀ p ∈ P, ∀ q ∈ P, σ p + σ q < M := by
    intro p hp q hq; have := hσ p hp; have := hσ q hq; omega
  set Tn : ℕ → ℝ → ℝ := fun n t => tent h (t + 1 - (n : ℝ) * h)
  have hconv : ∀ t, autoconv (stepF P σ L) t =
      K ^ 2 * ∑ n ∈ Finset.range M, pairCnt P σ n * Tn n t := by
    intro t
    rw [autoconv_stepF]
    congr 1
    exact sum_pairs_eq P σ M hM (fun n => tent h (t + 1 - (n : ℝ) * h))
  set G : ℝ → ℝ := fun t => K ^ 4 * h * ∑ n ∈ Finset.range M, pairCnt P σ n ^ 2 * Tn n t
  have hptw : ∀ t, (autoconv (stepF P σ L) t) ^ 2 ≤ G t := by
    intro t
    rw [hconv, mul_pow]
    have hT0 : ∀ n ∈ Finset.range M, 0 ≤ Tn n t := fun _ _ => tent_nonneg _ _
    have hCS := sq_sum_le_weighted (s := Finset.range M) (pairCnt P σ) (fun n => Tn n t) hT0
    have hsumT : ∑ n ∈ Finset.range M, Tn n t ≤ h := by
      have := sum_tent_shift_le hh (t + 1) M
      simpa [Tn, sub_eq_add_neg, add_assoc] using this
    have hA : 0 ≤ ∑ n ∈ Finset.range M, pairCnt P σ n ^ 2 * Tn n t :=
      Finset.sum_nonneg fun n hn => mul_nonneg (sq_nonneg _) (hT0 n hn)
    calc (K ^ 2) ^ 2 * (∑ n ∈ Finset.range M, pairCnt P σ n * Tn n t) ^ 2
        ≤ (K ^ 2) ^ 2 * ((∑ n ∈ Finset.range M, pairCnt P σ n ^ 2 * Tn n t) * h) := by
          refine mul_le_mul_of_nonneg_left (hCS.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left hsumT hA
      _ = G t := by simp only [G]; ring
  have hTint : ∀ n ∈ Finset.range M, Integrable (fun t => pairCnt P σ n ^ 2 * Tn n t) := by
    intro n _
    exact ((tent_integrable h).comp_add_right (1 - (n : ℝ) * h)).const_mul (pairCnt P σ n ^ 2) |>.congr
      (Filter.Eventually.of_forall fun t => by simp only [Tn, add_sub_assoc])
  have hGint : Integrable G :=
    (integrable_finsetSum _ hTint).const_mul _
  have hG0 : ∀ t, 0 ≤ G t := fun t =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (sq_nonneg _) (tent_nonneg _ _))
  have hIG : ∫ t, G t = K ^ 4 * h * (∑ n ∈ Finset.range M, pairCnt P σ n ^ 2) * h ^ 2 := by
    simp only [G]
    rw [integral_const_mul, integral_finsetSum _ hTint]
    have : ∀ n ∈ Finset.range M, ∫ t, pairCnt P σ n ^ 2 * Tn n t = pairCnt P σ n ^ 2 * h ^ 2 := by
      intro n _
      rw [integral_const_mul]
      congr 1
      have := integral_tent_shift hh.le (1 - (n : ℝ) * h)
      simpa [Tn, add_sub_assoc] using this
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul]
    ring
  calc energy (stepF P σ L)
      = ∫ t in Icc (-1) 1, (autoconv (stepF P σ L) t) ^ 2 := rfl
    _ ≤ ∫ t in Icc (-1) 1, G t :=
        setIntegral_mono_on (integrableOn_autoconv_sq hadm) hGint.integrableOn
          measurableSet_Icc (fun t _ => hptw t)
    _ ≤ ∫ t, G t := setIntegral_le_integral hGint (Filter.Eventually.of_forall hG0)
    _ = K ^ 4 * h * (∑ n ∈ Finset.range M, pairCnt P σ n ^ 2) * h ^ 2 := hIG
    _ = (L : ℝ) * quadEnergy P σ / (P.card : ℝ) ^ 4 := by
        rw [sum_pairCnt_sq P σ M hM, hK, hh_def]
        field_simp

end White241Transfer
