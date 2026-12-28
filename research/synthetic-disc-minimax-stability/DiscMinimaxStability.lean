module

public import Mathlib

/-!
# Stability of the disc-geometry minimax integral

The finite simplex formula is from OpenAI, Synthetic Arithmetic Cohomology II,
Part VII, Proposition "Disc geometry from pairwise lengths", pinned at
0364b3e06d1c3b91010358658966a9ae79491f15, build/main.tex lines 40744–40847.
This independently derived robustness estimate studies that formula as a
real optimization problem. It does not verify the Gauss-length hypothesis
or the arithmetic comparison theorem.
-/

@[expose] public section

open Convexity MeasureTheory
open scoped BigOperators NNReal

namespace DiscMinimaxStability

section Weighted
variable {J : Type*} [Fintype J]

/-- A probability-weighted average does not amplify entrywise errors. -/
theorem weighted_error (c c' : J → ℝ) (a : StdSimplex ℝ J) {ε : ℝ}
    (h : ∀ j, |c j - c' j| ≤ ε) :
    |(∑ j, c j * a.weights j) - ∑ j, c' j * a.weights j| ≤ ε := by
  calc
    _ = |∑ j, (c j - c' j) * a.weights j| := by
      congr 1
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ ∑ j, |(c j - c' j) * a.weights j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, ε * a.weights j := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_of_nonneg (a.weights_nonneg j)]
      exact mul_le_mul_of_nonneg_right (h j) (a.weights_nonneg j)
    _ = ε := by rw [← Finset.mul_sum, a.total_of_fintype, mul_one]

end Weighted

section Finite
variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]

/-- Positive part of a single constraint's remaining threshold. -/
noncomputable def residual (C : I → J → ℝ) (d : I → ℝ) (x : ℝ)
    (a : StdSimplex ℝ J) (i : I) : ℝ :=
  max (d i - x * ∑ j, C i j * a.weights j) 0

/-- Maximum remaining threshold across the finite constraints. -/
noncomputable def score (C : I → J → ℝ) (d : I → ℝ) (x : ℝ)
    (a : StdSimplex ℝ J) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (residual C d x a)

theorem residual_le_score (C : I → J → ℝ) (d : I → ℝ) (x : ℝ)
    (a : StdSimplex ℝ J) (i : I) : residual C d x a i ≤ score C d x a :=
  Finset.le_sup' _ (Finset.mem_univ i)

theorem score_nonneg (C : I → J → ℝ) (d : I → ℝ) (x : ℝ)
    (a : StdSimplex ℝ J) : 0 ≤ score C d x a := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact (le_max_right _ _).trans (residual_le_score C d x a i)

theorem score_continuous (C : I → J → ℝ) (d : I → ℝ) (x : ℝ) :
    Continuous (score C d x) := by
  unfold score
  apply Continuous.finset_sup'_apply
  intro i _
  unfold residual
  have hc : Continuous (fun a : StdSimplex ℝ J => ∑ j, C i j * a.weights j) := by
    exact continuous_finsetSum _ (fun j _ =>
      continuous_const.mul (StdSimplex.continuous_weights_apply ℝ j))
  exact (continuous_const.sub (continuous_const.mul hc)).max continuous_const

/-- A common feasible mixture inherits the same error bound. No assumption
of an ultrametric is used. -/
theorem score_le_add_error (C C' : I → J → ℝ) (d d' : I → ℝ)
    (x : ℝ) (a : StdSimplex ℝ J) {δ ε : ℝ}
    (hx : 0 ≤ x) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hC : ∀ i j, |C i j - C' i j| ≤ ε) (hd : ∀ i, |d i - d' i| ≤ δ) :
    score C d x a ≤ score C' d' x a + δ + x * ε := by
  unfold score
  apply Finset.sup'_le
  intro i _
  have hs := residual_le_score C' d' x a i
  have hw := (abs_le.mp (weighted_error (C i) (C' i) a (hC i))).1
  have hm := mul_le_mul_of_nonneg_left hw hx
  have ht := (abs_le.mp (hd i)).2
  have hp : 0 ≤ x * ε := mul_nonneg hx hε
  have hnon := score_nonneg C' d' x a
  change max (d' i - x * ∑ j, C' i j * a.weights j) 0 ≤ _ at hs
  change max (d i - x * ∑ j, C i j * a.weights j) 0 ≤
    score C' d' x a + δ + x * ε
  apply max_le
  · linarith [le_max_left (d' i - x * ∑ j, C' i j * a.weights j) 0]
  · linarith

/-- The minimum over the compact native probability simplex. -/
noncomputable def value (C : I → J → ℝ) (d : I → ℝ) (x : ℝ) : ℝ :=
  sInf (Set.range (score C d x))

theorem value_eq_score_of_min (C : I → J → ℝ) (d : I → ℝ) (x : ℝ)
    (a : StdSimplex ℝ J) (h : ∀ b, score C d x a ≤ score C d x b) :
    value C d x = score C d x a := by
  unfold value
  apply IsLeast.csInf_eq
  refine ⟨⟨a, rfl⟩, ?_⟩
  rintro _ ⟨b, rfl⟩
  exact h b

/-- Scaling the matrix is equivalent to scaling the marker coordinate. -/
theorem value_scale (C : I → J → ℝ) (d : I → ℝ) (x : ℝ) :
    value C d x = value (fun i j => x * C i j) d 1 := by
  have h : score C d x = score (fun i j => x * C i j) d 1 := by
    funext a
    unfold score
    congr 1
    funext i
    simp only [residual, Finset.mul_sum, mul_assoc, one_mul]
  unfold value
  rw [h]

variable [Nonempty J]

/-- Both the value and actual minimizing simplex weight are attained. -/
theorem value_attained (C : I → J → ℝ) (d : I → ℝ) (x : ℝ) :
    ∃ a : StdSimplex ℝ J, value C d x = score C d x a ∧
      ∀ b, score C d x a ≤ score C d x b := by
  obtain ⟨j⟩ := ‹Nonempty J›
  let a₀ : StdSimplex ℝ J := .single j
  have hn : (Set.univ : Set (StdSimplex ℝ J)).Nonempty := ⟨a₀, Set.mem_univ _⟩
  obtain ⟨a, _, ha⟩ := isCompact_univ.exists_isMinOn hn
    (score_continuous C d x).continuousOn
  have hm : ∀ b, score C d x a ≤ score C d x b := fun b => ha (Set.mem_univ b)
  exact ⟨a, value_eq_score_of_min C d x a hm, hm⟩

theorem value_le_score (C : I → J → ℝ) (d : I → ℝ) (x : ℝ) (a : StdSimplex ℝ J) :
    value C d x ≤ score C d x a := by
  obtain ⟨b, hb, hm⟩ := value_attained C d x
  rw [hb]
  exact hm a

theorem value_le_add_error (C C' : I → J → ℝ) (d d' : I → ℝ)
    (x : ℝ) {δ ε : ℝ} (hx : 0 ≤ x) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hC : ∀ i j, |C i j - C' i j| ≤ ε) (hd : ∀ i, |d i - d' i| ≤ δ) :
    value C d x ≤ value C' d' x + δ + x * ε := by
  obtain ⟨a, ha, _⟩ := value_attained C' d' x
  rw [ha]
  exact (value_le_score C d x a).trans (score_le_add_error C C' d d' x a hx hδ hε hC hd)

/-- Uniform pointwise minimax stability, even when the optimizing mixture changes. -/
theorem value_error (C C' : I → J → ℝ) (d d' : I → ℝ)
    (x : ℝ) {δ ε : ℝ} (hx : 0 ≤ x) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hC : ∀ i j, |C i j - C' i j| ≤ ε) (hd : ∀ i, |d i - d' i| ≤ δ) :
    |value C d x - value C' d' x| ≤ δ + x * ε := by
  have h₁ := value_le_add_error C C' d d' x hx hδ hε hC hd
  have h₂ := value_le_add_error C' C d' d x hx hδ hε
    (fun i j => by rw [abs_sub_comm]; exact hC i j)
    (fun i => by rw [abs_sub_comm]; exact hd i)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Global continuity control for the marker coordinate. -/
theorem value_x_error (C : I → J → ℝ) (d : I → ℝ) (x y : ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hc : ∀ i j, |C i j| ≤ B) :
    |value C d x - value C d y| ≤ B * |x - y| := by
  rw [value_scale C d x, value_scale C d y]
  have h : ∀ i j, |x * C i j - y * C i j| ≤ B * |x - y| := by
    intro i j
    rw [← sub_mul, abs_mul, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hc i j) (abs_nonneg _)
  have hh := value_error (fun i j => x * C i j) (fun i j => y * C i j)
    d d 1 (δ := 0) (ε := B * |x - y|) zero_le_one le_rfl
      (mul_nonneg hB (abs_nonneg _)) h (fun i => by simp)
  simpa only [zero_add, one_mul] using hh

theorem value_continuous (C : I → J → ℝ) (d : I → ℝ) : Continuous (value C d) := by
  let B : ℝ := ∑ i, ∑ j, |C i j|
  have hB : 0 ≤ B := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => abs_nonneg _))
  have hc (i : I) (j : J) : |C i j| ≤ B :=
    (Finset.single_le_sum (fun j _ => abs_nonneg (C i j)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun i _ => Finset.sum_nonneg
        (fun j _ => abs_nonneg (C i j))) (Finset.mem_univ i))
  let K : ℝ≥0 := ⟨B, hB⟩
  have hL : LipschitzWith K (value C d) := LipschitzWith.of_dist_le_mul (fun x y => by
    simp only [Real.dist_eq]
    change |value C d x - value C d y| ≤ B * |x - y|
    exact value_x_error C d x y hB hc)
  exact hL.continuous

/-- Normalized marker integral from the source proposition. -/
noncomputable def normalized (C : I → J → ℝ) (d : I → ℝ) (L : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..L, value C d x) / L

theorem integral_affine (a b L : ℝ) :
    (∫ x in (0 : ℝ)..L, a + x * b) = L * a + L ^ 2 * b / 2 := by
  have ha : IntervalIntegrable (fun _ : ℝ => a) volume 0 L :=
    continuous_const.intervalIntegrable _ _
  have hb : IntervalIntegrable (fun x : ℝ => x * b) volume 0 L := by
    have hh : Continuous (fun x : ℝ => x * b) := by fun_prop
    exact hh.intervalIntegrable _ _
  rw [intervalIntegral.integral_add ha hb,
    intervalIntegral.integral_const, intervalIntegral.integral_mul_const, integral_id]
  simp only [sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), smul_eq_mul]
  ring

theorem normalized_le_add_error (C C' : I → J → ℝ) (d d' : I → ℝ)
    {L δ ε : ℝ} (hL : 0 < L) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hC : ∀ i j, |C i j - C' i j| ≤ ε) (hd : ∀ i, |d i - d' i| ≤ δ) :
    normalized C d L ≤ normalized C' d' L + δ + L * ε / 2 := by
  have hf : IntervalIntegrable (value C d) volume 0 L :=
    (value_continuous C d).intervalIntegrable _ _
  have hg : IntervalIntegrable (value C' d') volume 0 L :=
    (value_continuous C' d').intervalIntegrable _ _
  have hec : Continuous (fun x : ℝ => δ + x * ε) := by fun_prop
  have he : IntervalIntegrable (fun x : ℝ => δ + x * ε) volume 0 L := hec.intervalIntegrable _ _
  have hmono : (∫ x in (0 : ℝ)..L, value C d x) ≤
      ∫ x in (0 : ℝ)..L, value C' d' x + (δ + x * ε) :=
    intervalIntegral.integral_mono_on hL.le hf (hg.add he) (fun x hx => by
      have h := value_le_add_error C C' d d' x hx.1 hδ hε hC hd
      linarith)
  rw [intervalIntegral.integral_add hg he, integral_affine] at hmono
  unfold normalized
  apply (div_le_iff₀ hL).2
  calc
    _ ≤ (∫ x in (0 : ℝ)..L, value C' d' x) + (L * δ + L ^ 2 * ε / 2) := hmono
    _ = _ := by field_simp [hL.ne']; ring

/-- Integrated normalized error; exact factor L/2 rather than L. -/
theorem normalized_error (C C' : I → J → ℝ) (d d' : I → ℝ)
    {L δ ε : ℝ} (hL : 0 < L) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hC : ∀ i j, |C i j - C' i j| ≤ ε) (hd : ∀ i, |d i - d' i| ≤ δ) :
    |normalized C d L - normalized C' d' L| ≤ δ + L * ε / 2 := by
  have h₁ := normalized_le_add_error C C' d d' hL hδ hε hC hd
  have h₂ := normalized_le_add_error C' C d' d hL hδ hε
    (fun i j => by rw [abs_sub_comm]; exact hC i j)
    (fun i => by rw [abs_sub_comm]; exact hd i)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

omit [Nonempty J] in
/-- If the value is an affine function on the window, its average is the
value at the midpoint. -/
theorem normalized_affine (C : I → J → ℝ) (d : I → ℝ) (a b : ℝ)
    {L : ℝ} (hL : 0 < L) (h : ∀ x ∈ Set.Icc (0 : ℝ) L, value C d x = a + x * b) :
    normalized C d L = a + L * b / 2 := by
  unfold normalized
  have he : (∫ x in (0 : ℝ)..L, value C d x) = ∫ x in (0 : ℝ)..L, a + x * b := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hL.le] at hx
    exact h x hx
  rw [he, integral_affine]
  field_simp [hL.ne']

end Finite

/-- One disc has its exact positive-part affine residual. -/
theorem one_disc_value (c d x : ℝ) :
    value (fun (_ : Fin 1) (_ : Fin 1) => c) (fun _ => d) x = max (d - x * c) 0 := by
  obtain ⟨a, ha, _⟩ := value_attained (fun (_ : Fin 1) (_ : Fin 1) => c) (fun _ => d) x
  rw [ha]
  unfold score
  apply Finset.sup'_eq_of_forall
  intro i _
  simp [residual, StdSimplex.weights_apply_eq_one]

/-- Sharpness of both coefficients simultaneously on the affine portion of a
single-disc marker. Here both matrices and thresholds are nonnegative. -/
theorem one_disc_sharp {δ ε L : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hL : 0 < L) :
    normalized (fun (_ : Fin 1) (_ : Fin 1) => 0) (fun _ => L * ε + δ) L -
      normalized (fun (_ : Fin 1) (_ : Fin 1) => ε) (fun _ => L * ε) L =
      δ + L * ε / 2 := by
  have h₀ := normalized_affine (fun (_ : Fin 1) (_ : Fin 1) => 0)
    (fun _ => L * ε + δ) (L * ε + δ) 0 hL (by
      intro x _
      rw [one_disc_value]
      simp [max_eq_left (add_nonneg (mul_nonneg hL.le hε) hδ)])
  have h₁ := normalized_affine (fun (_ : Fin 1) (_ : Fin 1) => ε)
    (fun _ => L * ε) (L * ε) (-ε) hL (by
      intro x hx
      rw [one_disc_value, max_eq_left (sub_nonneg.mpr (mul_le_mul_of_nonneg_right hx.2 hε))]
      ring)
  rw [h₀, h₁]
  ring

section Diagonal
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Same depths, distinct reductions: zero off the diagonal. -/
def diagonal (r : ℝ) (i j : I) : ℝ := if i = j then r else 0

theorem diagonal_residual (r d x : ℝ) (a : StdSimplex ℝ I) (i : I) :
    residual (diagonal r) (fun _ => d) x a i = max (d - x * r * a.weights i) 0 := by
  simp [residual, diagonal, ite_mul, mul_assoc]

variable [Nonempty I]

/-- The equal mixture minimizes the largest deficit on a diagonal matrix. -/
theorem diagonal_value (r d x : ℝ) :
    value (diagonal (I := I) r) (fun _ => d) x =
      max (d - x * r / Fintype.card I) 0 := by
  let a₀ : StdSimplex ℝ I := StdSimplex.barycenter
  have ha₀ : score (diagonal r) (fun _ => d) x a₀ =
      max (d - x * r / Fintype.card I) 0 := by
    unfold score
    apply Finset.sup'_eq_of_forall
    intro i _
    rw [diagonal_residual]
    simp [a₀, StdSimplex.weights_barycenter_apply, div_eq_mul_inv]
  have hn : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hmin (a : StdSimplex ℝ I) :
      max (d - x * r / Fintype.card I) 0 ≤ score (diagonal r) (fun _ => d) x a := by
    have hs : (∑ i : I, (d - x * r * a.weights i)) ≤
        ∑ _i : I, score (diagonal r) (fun _ => d) x a := by
      apply Finset.sum_le_sum
      intro i _
      have hi := residual_le_score (diagonal r) (fun _ => d) x a i
      rw [diagonal_residual] at hi
      exact (le_max_left _ _).trans hi
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, a.total_of_fintype] at hs
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hs
    apply max_le
    · rw [show d - x * r / Fintype.card I =
          ((Fintype.card I : ℝ) * d - x * r) / Fintype.card I by
          field_simp [hn.ne'] <;> ring]
      apply (div_le_iff₀ hn).2
      linarith
    · exact score_nonneg (diagonal (I := I) r) (fun _ => d) x a
  have h : ∀ a : StdSimplex ℝ I, score (diagonal (I := I) r) (fun _ => d) x a₀ ≤
      score (diagonal (I := I) r) (fun _ => d) x a := by
    intro a
    rw [ha₀]
    exact hmin a
  exact (value_eq_score_of_min (diagonal (I := I) r) (fun _ => d) x a₀ h).trans ha₀

end Diagonal

/-- On unit windows with unit diagonal depths and unit thresholds, the exact
normalized values are 1−1/(2n). -/
theorem diagonal_unit_normalized (n : ℕ) :
    normalized (diagonal (I := Fin (n + 1)) 1) (fun _ => 1) 1 =
      1 - 1 / (2 * ((n + 1 : ℕ) : ℝ)) := by
  have hn' : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have h := normalized_affine (diagonal (I := Fin (n + 1)) 1) (fun _ => 1) 1
    (-((n + 1 : ℕ) : ℝ)⁻¹) (L := 1) zero_lt_one (by
      intro x hx
      rw [diagonal_value]
      simp only [mul_one, Fintype.card_fin]
      rw [max_eq_left]
      · rw [div_eq_mul_inv]
        ring
      · apply sub_nonneg.mpr
        apply (div_le_iff₀ hn').2
        have hnat : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        linarith [hx.2])
  rw [h]
  field_simp [hn'.ne']; ring

/-- Pairwise readings determine the matrix, not a rule that the triple value
is the maximum pair value or the sum of two pair increments. -/
theorem pairwise_not_additive :
    normalized (diagonal (I := Fin 1) 1) (fun _ => 1) 1 = 1 / 2 ∧
    normalized (diagonal (I := Fin 2) 1) (fun _ => 1) 1 = 3 / 4 ∧
    normalized (diagonal (I := Fin 3) 1) (fun _ => 1) 1 = 5 / 6 ∧
    normalized (diagonal (I := Fin 2) 1) (fun _ => 1) 1 <
      normalized (diagonal (I := Fin 3) 1) (fun _ => 1) 1 ∧
    normalized (diagonal (I := Fin 3) 1) (fun _ => 1) 1 ≠
      2 * normalized (diagonal (I := Fin 2) 1) (fun _ => 1) 1 -
      normalized (diagonal (I := Fin 1) 1) (fun _ => 1) 1 := by
  rw [diagonal_unit_normalized 0, diagonal_unit_normalized 1, diagonal_unit_normalized 2]
  norm_num

end DiscMinimaxStability

#print axioms DiscMinimaxStability.weighted_error
#print axioms DiscMinimaxStability.score_continuous
#print axioms DiscMinimaxStability.score_le_add_error
#print axioms DiscMinimaxStability.value_attained
#print axioms DiscMinimaxStability.value_error
#print axioms DiscMinimaxStability.value_x_error
#print axioms DiscMinimaxStability.value_continuous
#print axioms DiscMinimaxStability.integral_affine
#print axioms DiscMinimaxStability.normalized_error
#print axioms DiscMinimaxStability.normalized_affine
#print axioms DiscMinimaxStability.one_disc_value
#print axioms DiscMinimaxStability.one_disc_sharp
#print axioms DiscMinimaxStability.diagonal_value
#print axioms DiscMinimaxStability.diagonal_unit_normalized
#print axioms DiscMinimaxStability.pairwise_not_additive
