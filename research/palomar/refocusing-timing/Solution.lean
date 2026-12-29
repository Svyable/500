-- SPDX-License-Identifier: 0BSD
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Optimal balanced refocusing schedules

A fixed number of ideal instantaneous sign reversals in a constant gradient
gives piecewise-affine accumulated phase, with slopes alternating between
`1` and `-1`. The normalized diffusion cost in the free-diffusion model is
the integral of the squared phase. We optimize over every nonnegative
interval schedule with zero phase at both ends, including zero intervals.

No stochastic phase law, Bloch--Torrey PDE, finite pulse dynamics, restricted
diffusion, or material model is asserted. A nonnegative coefficient can
multiply the cost; positive coefficients preserve its optimizers.
-/

@[expose] public noncomputable section
open scoped BigOperators
namespace WaveLib.Refocusing

/-- Signed phase slope in interval i. -/
def sign (i : ℕ) : ℝ := (-1 : ℝ) ^ i

/-- Total duration of n+1 intervals, indexed from 0 through n. -/
def duration (n : ℕ) (l : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), l i

/-- The desired effective interval duration. -/
def meanLength (n : ℕ) (l : ℕ → ℝ) : ℝ := duration n l / (n : ℝ)

/-- Half weights on the first and last intervals. -/
def weight (n i : ℕ) : ℝ := if i = 0 ∨ i = n then 1 / 2 else 1

/-- Endpoint lengths are doubled in the weighted cubic identity. -/
def scaledLength (n : ℕ) (l : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = 0 ∨ i = n then 2 * l i else l i

/-- The exact integral cost of an affine unit-slope segment. -/
def segmentCost (l a b : ℝ) : ℝ := l * ((a + b) / 2) ^ 2 + l ^ 3 / 12

/-- Sum of the n+1 segment costs; q specifies the boundary phases. -/
def timingCost (n : ℕ) (l q : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), segmentCost (l i) (q i) (q (i + 1))

/-- Interior midpoint penalty. Endpoint terms have already been absorbed into the cube. -/
def interiorPenalty (n : ℕ) (l q : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1),
    if i = 0 ∨ i = n then 0 else l i * ((q i + q (i + 1)) / 2) ^ 2

/-- Weighted squared deviations from the optimal effective interval. -/
def squaredDeviation (n : ℕ) (l : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), weight n i * (scaledLength n l i - meanLength n l) ^ 2

/-- Nonnegative weighted cubic defect term. -/
def cubeDefect (n : ℕ) (l : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1),
    weight n i * (scaledLength n l i - meanLength n l) ^ 2 *
      (scaledLength n l i + 2 * meanLength n l)

/-- The optimal cost at the actual total duration. -/
def optimum (n : ℕ) (l : ℕ → ℝ) : ℝ :=
  duration n l ^ 3 / (12 * (n : ℝ) ^ 2)

/-- Admissibility: nonnegative intervals, zero initial/final phase, alternating unit slopes. -/
def Balanced (n : ℕ) (l q : ℕ → ℝ) : Prop :=
  (∀ i < n + 1, 0 ≤ l i) ∧ q 0 = 0 ∧ q (n + 1) = 0 ∧
    ∀ i < n + 1, q (i + 1) = q i + sign i * l i

/-- Ideal half-length endpoints and equal-length interiors, with effective duration m. -/
def idealLength (n : ℕ) (m : ℝ) (i : ℕ) : ℝ :=
  if i = 0 ∨ i = n then m / 2 else m

/-- Alternating boundary phases of the ideal schedule. -/
def idealPhase (n : ℕ) (m : ℝ) (i : ℕ) : ℝ :=
  if i = 0 ∨ i = n + 1 then 0 else sign (i - 1) * m / 2

private theorem sign_sq (i : ℕ) : sign i ^ 2 = 1 := by
  unfold sign
  rw [← pow_mul, mul_comm i 2, pow_mul]
  norm_num

private theorem sign_pred (i : ℕ) (hi : 0 < i) : sign i = -sign (i - 1) := by
  unfold sign
  calc
    (-1 : ℝ) ^ i = (-1 : ℝ) ^ ((i - 1) + 1) :=
      congrArg (fun k : ℕ => (-1 : ℝ) ^ k) (by omega)
    _ = -((-1 : ℝ) ^ (i - 1)) := by rw [pow_succ]; ring

private theorem weight_pos (n i : ℕ) : 0 < weight n i := by
  unfold weight
  split <;> norm_num

private theorem weighted_length (n i : ℕ) (l : ℕ → ℝ) :
    weight n i * scaledLength n l i = l i := by
  by_cases h : i = 0 ∨ i = n <;> simp [weight, scaledLength, h]

private theorem scaled_nonneg (n i : ℕ) (l : ℕ → ℝ) (h : 0 ≤ l i) :
    0 ≤ scaledLength n l i := by
  by_cases hi : i = 0 ∨ i = n <;> simp [scaledLength, hi, h]

private theorem scaled_eq_iff (n i : ℕ) (l : ℕ → ℝ) (m : ℝ) :
    scaledLength n l i = m ↔ l i = idealLength n m i := by
  by_cases h : i = 0 ∨ i = n
  · simp only [scaledLength, idealLength, ite_eq_left h]
    constructor <;> intro h' <;> linarith
  · simp [scaledLength, idealLength, h]

/-- The total endpoint/interior weight equals the number of reversals. -/
theorem weight_sum {n : ℕ} (hn : 0 < n) :
    (∑ i ∈ Finset.range (n + 1), weight n i) = (n : ℝ) := by
  classical
  rw [Finset.sum_range_succ]
  have h : (∑ i ∈ Finset.range n, weight n i) = (n : ℝ) - 1 / 2 := by
    calc
      _ = ∑ i ∈ Finset.range n, (1 - if i = 0 then (1 / 2 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hin : i ≠ n := Nat.ne_of_lt (Finset.mem_range.mp hi)
        by_cases h0 : i = 0 <;> simp [weight, h0, hin]; norm_num
      _ = _ := by
        rw [Finset.sum_sub_distrib]
        simp [Finset.mem_range.mpr hn]
  rw [h]
  simp [weight]

private theorem mean_nonneg {n : ℕ} {l q : ℕ → ℝ} (h : Balanced n l q) :
    0 ≤ meanLength n l := by
  unfold meanLength duration
  exact div_nonneg (Finset.sum_nonneg fun i hi => h.1 i (Finset.mem_range.mp hi))
    (Nat.cast_nonneg n)

/-- Integrate a unit-slope segment exactly, with either sign. -/
theorem segment_integral (l a s : ℝ) (hs : s ^ 2 = 1) :
    (∫ t in (0 : ℝ)..l, (a + s * t) ^ 2) = segmentCost l a (a + s * l) := by
  have hf : (fun t : ℝ => (a + s * t) ^ 2) =
      fun t : ℝ => a ^ 2 + (2 * a * s) * t + t ^ 2 := by
    funext t
    calc
      _ = a ^ 2 + (2 * a * s) * t + s ^ 2 * t ^ 2 := by ring
      _ = _ := by rw [hs]; ring
  have h1 : IntervalIntegrable (fun _ : ℝ => a ^ 2) MeasureTheory.volume 0 l :=
    continuous_const.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun t : ℝ => (2 * a * s) * t) MeasureTheory.volume 0 l :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun t : ℝ => t ^ 2) MeasureTheory.volume 0 l :=
    (continuous_id.pow 2).intervalIntegrable _ _
  have hr : segmentCost l a (a + s * l) =
      l * a ^ 2 + a * s * l ^ 2 + s ^ 2 * l ^ 3 / 4 + l ^ 3 / 12 := by
    unfold segmentCost
    ring
  rw [hf, intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
    integral_pow, hr, hs]
  simp [smul_eq_mul]
  ring

/-- The algebraic objective is the sum of actual local interval integrals. -/
theorem timingCost_eq_integrals {n : ℕ} {l q : ℕ → ℝ} (h : Balanced n l q) :
    timingCost n l q =
      ∑ i ∈ Finset.range (n + 1), ∫ t in (0 : ℝ)..(l i), (q i + sign i * t) ^ 2 := by
  unfold timingCost
  apply Finset.sum_congr rfl
  intro i hi
  rw [h.2.2.2 i (Finset.mem_range.mp hi)]
  exact (segment_integral (l i) (q i) (sign i) (sign_sq i)).symm

private theorem cost_decomp {n : ℕ} {l q : ℕ → ℝ} (h : Balanced n l q) :
    timingCost n l q =
      (∑ i ∈ Finset.range (n + 1), weight n i * scaledLength n l i ^ 3) / 12 +
        interiorPenalty n l q := by
  classical
  unfold timingCost interiorPenalty
  calc
    _ = ∑ i ∈ Finset.range (n + 1),
      (weight n i * scaledLength n l i ^ 3 / 12 +
        if i = 0 ∨ i = n then 0 else l i * ((q i + q (i + 1)) / 2) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases h0 : i = 0
      · subst i
        have hq1 : q 1 = l 0 := by
          have hh := h.2.2.2 0 (Nat.zero_lt_succ n)
          simpa [h.2.1, sign] using hh
        simp [segmentCost, h.2.1, hq1, weight, scaledLength]
        ring
      · by_cases hlast : i = n
        · subst i
          have hqn : q n = -(sign n * l n) := by
            have hh := h.2.2.2 n (Nat.lt_succ_self n)
            linarith only [hh, h.2.2.1]
          have hsq : q n ^ 2 = l n ^ 2 := by
            rw [hqn, neg_sq, mul_pow, sign_sq, one_mul]
          have hmid : ((q n + q (n + 1)) / 2) ^ 2 = l n ^ 2 / 4 := by
            rw [h.2.2.1, add_zero, div_pow, hsq]
            norm_num
          simp [segmentCost, hmid, weight, scaledLength]
          ring
        · simp [segmentCost, weight, scaledLength, h0, hlast]
          ring
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_div]

private theorem weighted_cube_identity {n : ℕ} (hn : 0 < n) (l : ℕ → ℝ) :
    cubeDefect n l =
      (∑ i ∈ Finset.range (n + 1), weight n i * scaledLength n l i ^ 3) -
        meanLength n l ^ 3 * (n : ℝ) := by
  have hwu : (∑ i ∈ Finset.range (n + 1), weight n i * scaledLength n l i) =
      duration n l := by
    unfold duration
    exact Finset.sum_congr rfl fun i _ => weighted_length n i l
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hm : meanLength n l * (n : ℝ) = duration n l := by
    unfold meanLength
    exact div_mul_cancel₀ _ hn'
  unfold cubeDefect
  calc
    _ = ∑ i ∈ Finset.range (n + 1),
      (weight n i * scaledLength n l i ^ 3 -
        (3 * meanLength n l ^ 2) * (weight n i * scaledLength n l i) +
        (2 * meanLength n l ^ 3) * weight n i) := by
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hwu, weight_sum hn, ← hm]
      ring

private theorem optimum_mean {n : ℕ} (hn : 0 < n) (l : ℕ → ℝ) :
    optimum n l = meanLength n l ^ 3 * (n : ℝ) / 12 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold optimum meanLength
  field_simp [hn']

/-- Exact nonnegative defect identity relative to equal refocusing timing. -/
theorem timing_gap {n : ℕ} (hn : 0 < n) {l q : ℕ → ℝ} (h : Balanced n l q) :
    timingCost n l q - optimum n l = cubeDefect n l / 12 + interiorPenalty n l q := by
  rw [cost_decomp h, weighted_cube_identity hn l, optimum_mean hn l]
  ring

private theorem deviation_nonneg (n : ℕ) (l : ℕ → ℝ) : 0 ≤ squaredDeviation n l := by
  unfold squaredDeviation
  exact Finset.sum_nonneg fun i _ => mul_nonneg (weight_pos n i).le (sq_nonneg _)

private theorem interior_nonneg {n : ℕ} {l q : ℕ → ℝ} (h : Balanced n l q) :
    0 ≤ interiorPenalty n l q := by
  unfold interiorPenalty
  apply Finset.sum_nonneg
  intro i hi
  split
  · exact le_rfl
  · exact mul_nonneg (h.1 i (Finset.mem_range.mp hi)) (sq_nonneg _)

/-- Quantitative stability: duration-weighted squared displacement of the timings. -/
theorem timing_stability {n : ℕ} (hn : 0 < n) {l q : ℕ → ℝ} (h : Balanced n l q) :
    meanLength n l / 6 * squaredDeviation n l ≤ timingCost n l q - optimum n l := by
  have hbound : 2 * meanLength n l * squaredDeviation n l ≤ cubeDefect n l := by
    unfold squaredDeviation cubeDefect
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hz : 0 ≤ weight n i * (scaledLength n l i - meanLength n l) ^ 2 *
        scaledLength n l i :=
      mul_nonneg (mul_nonneg (weight_pos n i).le (sq_nonneg _))
        (scaled_nonneg n i l (h.1 i (Finset.mem_range.mp hi)))
    nlinarith only [hz]
  rw [timing_gap hn h]
  nlinarith only [hbound, interior_nonneg h]

/-- Every balanced timing has at least the equal-refocusing diffusion cost. -/
theorem timing_optimal {n : ℕ} (hn : 0 < n) {l q : ℕ → ℝ} (h : Balanced n l q) :
    optimum n l ≤ timingCost n l q := by
  have hp : 0 ≤ meanLength n l / 6 * squaredDeviation n l :=
    mul_nonneg (div_nonneg (mean_nonneg h) (by norm_num)) (deviation_nonneg n l)
  linarith only [timing_stability hn h, hp]

private theorem ideal_step {n : ℕ} (hn : 0 < n) (m : ℝ) {i : ℕ} (hi : i < n + 1) :
    idealPhase n m (i + 1) = idealPhase n m i + sign i * idealLength n m i := by
  by_cases h0 : i = 0
  · subst i
    simp [idealPhase, idealLength, sign, hn.ne']
  · have hip : 0 < i := Nat.pos_of_ne_zero h0
    by_cases hlast : i = n
    · subst i
      simp [idealPhase, idealLength, hn.ne', sign_pred n hn]
      ring
    · have hprev : i ≠ n + 1 := by omega
      simp [idealPhase, idealLength, h0, hlast, hprev, sign_pred i hip]
      ring

/-- Explicit ideal alternating phase is admissible, including zero duration. -/
theorem ideal_balanced {n : ℕ} (hn : 0 < n) (m : ℝ) (hm : 0 ≤ m) :
    Balanced n (idealLength n m) (idealPhase n m) := by
  refine ⟨?_, ?_, ?_, fun i hi => ideal_step hn m hi⟩
  · intro i _
    unfold idealLength
    split <;> positivity
  · simp [idealPhase]
  · simp [idealPhase]

/-- The explicit ideal schedule has the requested duration. -/
theorem ideal_duration {n : ℕ} (hn : 0 < n) (m : ℝ) :
    duration n (idealLength n m) = (n : ℝ) * m := by
  unfold duration
  calc
    _ = ∑ i ∈ Finset.range (n + 1), weight n i * m := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i = 0 ∨ i = n <;> simp [weight, idealLength, hi]; ring
    _ = _ := by rw [← Finset.sum_mul, weight_sum hn]

private theorem ideal_midpoint {n : ℕ} (m : ℝ) {i : ℕ} (hi : 0 < i) (hin : i < n) :
    idealPhase n m i + idealPhase n m (i + 1) = 0 := by
  have h0 : i ≠ 0 := hi.ne'
  have hprev : i ≠ n + 1 := by omega
  simp [idealPhase, h0, hprev, hin.ne, sign_pred i hi]
  ring

private theorem phase_agrees {n : ℕ} (hn : 0 < n) {l q : ℕ → ℝ} (h : Balanced n l q)
    (m : ℝ) (hl : ∀ i < n + 1, l i = idealLength n m i) :
    ∀ i ≤ n + 1, q i = idealPhase n m i := by
  intro i
  induction i with
  | zero =>
    intro _
    simp [h.2.1, idealPhase]
  | succ i ih =>
    intro hi
    have hi' : i < n + 1 := by omega
    rw [h.2.2.2 i hi', ideal_step hn m hi', ih (by omega), hl i hi']

private theorem cost_eq_of_ideal {n : ℕ} (hn : 0 < n) {l q : ℕ → ℝ}
    (h : Balanced n l q) (hl : ∀ i < n + 1, l i = idealLength n (meanLength n l) i) :
    timingCost n l q = optimum n l := by
  have hz : cubeDefect n l = 0 := by
    unfold cubeDefect
    apply Finset.sum_eq_zero
    intro i hi
    have he := (scaled_eq_iff n i l (meanLength n l)).2 (hl i (Finset.mem_range.mp hi))
    simp [he]
  have hp : interiorPenalty n l q = 0 := by
    unfold interiorPenalty
    apply Finset.sum_eq_zero
    intro i hi
    by_cases he : i = 0 ∨ i = n
    · simp [he]
    · have hi0 : 0 < i := Nat.pos_of_ne_zero (fun h0 => he (Or.inl h0))
      have hin : i < n := by
        have ht := Finset.mem_range.mp hi
        have hn' : i ≠ n := fun hh => he (Or.inr hh)
        omega
      have hq := phase_agrees hn h (meanLength n l) hl
      rw [ite_eq_right he, hq i (by omega), hq (i + 1) (by omega),
        ideal_midpoint (meanLength n l) hi0 hin]
      ring
  have hg := timing_gap hn h
  rw [hz, hp] at hg
  linarith

/-- All attaining timings are exactly the ideal interval lengths. -/
theorem timing_eq_iff {n : ℕ} (hn : 0 < n) {l q : ℕ → ℝ} (h : Balanced n l q) :
    timingCost n l q = optimum n l ↔
      ∀ i < n + 1, l i = idealLength n (meanLength n l) i := by
  constructor
  · intro he i hi
    have hi' : i ∈ Finset.range (n + 1) := Finset.mem_range.mpr hi
    by_cases hm : 0 < meanLength n l
    · have hv : squaredDeviation n l = 0 := by
        have hb := timing_stability hn h
        rw [he, sub_self] at hb
        have hvn := deviation_nonneg n l
        have hmp : 0 < meanLength n l / 6 := div_pos hm (by norm_num)
        by_contra hne
        have hpos : 0 < squaredDeviation n l := lt_of_le_of_ne hvn (Ne.symm hne)
        exact (not_lt_of_ge hb) (mul_pos hmp hpos)
      have hs : weight n i * (scaledLength n l i - meanLength n l) ^ 2 ≤
          squaredDeviation n l := by
        unfold squaredDeviation
        exact Finset.single_le_sum (fun j _ => mul_nonneg (weight_pos n j).le (sq_nonneg (scaledLength n l j - meanLength n l))) hi'
      rw [hv] at hs
      have hp := weight_pos n i
      have hsq : (scaledLength n l i - meanLength n l) ^ 2 = 0 := by
        apply le_antisymm _ (sq_nonneg _)
        by_contra hnot
        exact (not_lt_of_ge hs) (mul_pos hp (lt_of_not_ge hnot))
      have hdiff : scaledLength n l i - meanLength n l = 0 := by
        simpa only [pow_two, mul_self_eq_zero] using hsq
      have hd : scaledLength n l i = meanLength n l := sub_eq_zero.mp hdiff
      exact (scaled_eq_iff n i l (meanLength n l)).1 hd
    · have hm0 : meanLength n l = 0 := le_antisymm (le_of_not_gt hm) (mean_nonneg h)
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have hT : duration n l = 0 := by
        unfold meanLength at hm0
        exact (div_eq_zero_iff.mp hm0).resolve_right hn'
      have hli : l i ≤ duration n l := by
        unfold duration
        exact Finset.single_le_sum (fun j hj => h.1 j (Finset.mem_range.mp hj)) hi'
      rw [hT] at hli
      have hl0 := le_antisymm hli (h.1 i hi)
      simp [hl0, hm0, idealLength]
  · exact cost_eq_of_ideal hn h

/-- An actual alternating balanced witness attains the lower bound at any nonnegative duration. -/
theorem ideal_attains {n : ℕ} (hn : 0 < n) (T : ℝ) (hT : 0 ≤ T) :
    let m := T / (n : ℝ)
    Balanced n (idealLength n m) (idealPhase n m) ∧
    duration n (idealLength n m) = T ∧
    timingCost n (idealLength n m) (idealPhase n m) = T ^ 3 / (12 * (n : ℝ) ^ 2) := by
  dsimp only
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hm : 0 ≤ T / (n : ℝ) := div_nonneg hT hnpos.le
  have hb := ideal_balanced hn (T / (n : ℝ)) hm
  have ht : duration n (idealLength n (T / (n : ℝ))) = T := by
    rw [ideal_duration hn]
    field_simp [hnpos.ne']
  refine ⟨hb, ht, ?_⟩
  have hlen : ∀ i < n + 1, idealLength n (T / (n : ℝ)) i =
      idealLength n (meanLength n (idealLength n (T / (n : ℝ)))) i := by
    intro i _
    rw [meanLength, ht]
  have he := (timing_eq_iff hn hb).2 hlen
  simpa only [optimum, ht] using he

/-- Nonzero scale factors preserve equality with the ideal cost; zero makes every timing tie. -/
theorem scaled_cost_eq_iff {n : ℕ} (hn : 0 < n) {l q : ℕ → ℝ} (h : Balanced n l q)
    (factor : ℝ) :
    factor * timingCost n l q = factor * optimum n l ↔
      factor = 0 ∨ ∀ i < n + 1, l i = idealLength n (meanLength n l) i := by
  by_cases hz : factor = 0
  · simp [hz]
  · rw [or_iff_right hz, ← timing_eq_iff hn h]
    constructor
    · intro he
      exact mul_left_cancel₀ hz he
    · intro he
      rw [he]

/-- Two reversals with total duration four: an unequal, still balanced schedule is worse. -/
theorem asymmetric_two :
    let l : ℕ → ℝ := fun i => if i = 0 then 3 / 2 else if i = 1 then 2 else 1 / 2
    let q : ℕ → ℝ := fun i => if i = 1 then 3 / 2 else if i = 2 then -1 / 2 else 0
    Balanced 2 l q ∧ duration 2 l = 4 ∧ timingCost 2 l q = 7 / 3 ∧ optimum 2 l = 4 / 3 := by
  dsimp only
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i hi
    interval_cases i <;> norm_num
  · norm_num
  · norm_num
  · intro i hi
    interval_cases i <;> norm_num [sign]
  · norm_num [duration, Finset.sum_range_succ]
  · norm_num [timingCost, Finset.sum_range_succ, segmentCost]
  · norm_num [optimum, duration, Finset.sum_range_succ]

end WaveLib.Refocusing
