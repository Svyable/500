/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import Mathlib

/-!
# Finite weighted variance and deterministic endpoint rounding

Classical averaging argument used in the sharp Euclidean
Shapley–Folkman estimate of Budish–Reny (2020).
-/

open scoped BigOperators InnerProductSpace

namespace FiniteVariance

variable {κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def mean (s : Finset κ) (p : κ → ℝ) (u : κ → E) : E :=
  ∑ i ∈ s, p i • u i

lemma weighted_inner (s : Finset κ) (p : κ → ℝ) (u : κ → E) (a : E) :
    (∑ i ∈ s, p i * ⟪a, u i⟫_ℝ) = ⟪a, mean s p u⟫_ℝ := by
  rw [mean, inner_sum]
  simp_rw [real_inner_smul_right]

lemma weighted_sq_error (s : Finset κ) (p : κ → ℝ) (u : κ → E)
    (hp : ∑ i ∈ s, p i = 1) (a : E) :
    (∑ i ∈ s, p i * ‖u i - a‖ ^ 2) =
      (∑ i ∈ s, p i * ‖u i‖ ^ 2) - 2 * ⟪a, mean s p u⟫_ℝ + ‖a‖ ^ 2 := by
  have hc : (∑ i ∈ s, p i * (2 * ⟪a, u i⟫_ℝ)) =
      2 * ⟪a, mean s p u⟫_ℝ := by
    rw [← weighted_inner, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hn : (∑ i ∈ s, p i * ‖a‖ ^ 2) = ‖a‖ ^ 2 := by
    rw [← Finset.sum_mul, hp, one_mul]
  calc
    _ = ∑ i ∈ s, p i * (‖u i‖ ^ 2 - 2 * ⟪a, u i⟫_ℝ + ‖a‖ ^ 2) := by
      exact Finset.sum_congr rfl fun i _ ↦ by rw [norm_sub_sq_real, real_inner_comm a (u i)]
    _ = _ := by
      simp_rw [mul_add, mul_sub]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hc, hn]

lemma weighted_variance_eq (s : Finset κ) (p : κ → ℝ) (u : κ → E)
    (hp : ∑ i ∈ s, p i = 1) :
    (∑ i ∈ s, p i * ‖u i - mean s p u‖ ^ 2) =
      (∑ i ∈ s, p i * ‖u i‖ ^ 2) - ‖mean s p u‖ ^ 2 := by
  rw [weighted_sq_error s p u hp, real_inner_self_eq_norm_sq]
  ring

/-- Pairwise squared-distance identity for a finite barycenter. -/
lemma pairwise_variance (s : Finset κ) (p : κ → ℝ) (u : κ → E)
    (hp : ∑ i ∈ s, p i = 1) :
    (∑ j ∈ s, p j * ∑ k ∈ s, p k * ‖u k - u j‖ ^ 2) =
      2 * ∑ i ∈ s, p i * ‖u i - mean s p u‖ ^ 2 := by
  have hc : (∑ j ∈ s, p j * (2 * ⟪u j, mean s p u⟫_ℝ)) =
      2 * ‖mean s p u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← weighted_inner, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm (u j) (mean s p u)]; ring
  have hn : (∑ j ∈ s, p j * (∑ i ∈ s, p i * ‖u i‖ ^ 2)) =
      ∑ i ∈ s, p i * ‖u i‖ ^ 2 := by
    rw [← Finset.sum_mul, hp, one_mul]
  calc
    _ = ∑ j ∈ s, p j * ((∑ i ∈ s, p i * ‖u i‖ ^ 2) -
        2 * ⟪u j, mean s p u⟫_ℝ + ‖u j‖ ^ 2) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [weighted_sq_error s p u hp]
    _ = _ := by
      simp_rw [mul_add, mul_sub]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hc, hn,
        weighted_variance_eq s p u hp]
      ring

private lemma one_sub_sum_sq_le_card (s : Finset κ) (p : κ → ℝ)
    (hp : ∑ i ∈ s, p i = 1) :
    1 - (∑ i ∈ s, (p i)^2) ≤ ((s.card : ℝ) - 1) / 2 := by
  have hn : s.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h
    rw [h, Finset.sum_empty] at hp
    norm_num at hp
  have hm := Finset.card_pos.mpr hn
  have hc := Finset.sum_mul_sq_le_sq_mul_sq s p (fun _ ↦ (1 : ℝ))
  simp only [mul_one, hp, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hc
  have hnneg : 0 ≤ ∑ i ∈ s, (p i)^2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  by_cases h3 : 3 ≤ s.card
  · have h3' : (3 : ℝ) ≤ s.card := by exact_mod_cast h3
    linarith
  by_cases h2 : 2 ≤ s.card
  · have he : s.card = 2 := by omega
    norm_num [he] at hc ⊢
    linarith
  · have he : s.card = 1 := by omega
    norm_num [he] at hc ⊢
    linarith

/-- A stage with m weighted support points spends at most (m−1)D²/4
in the squared-error ledger. -/
lemma variance_le_support_budget (s : Finset κ) (p : κ → ℝ) (u : κ → E)
    (hp : ∑ i ∈ s, p i = 1) (hn : ∀ i ∈ s, 0 ≤ p i)
    (D : ℝ) (hD : 0 ≤ D)
    (hd : ∀ i ∈ s, ∀ j ∈ s, ‖u i - u j‖ ≤ D) :
    (∑ i ∈ s, p i * ‖u i - mean s p u‖ ^ 2) ≤
      ((s.card : ℝ) - 1) * D^2 / 4 := by
  classical
  have hi (j : κ) (hj : j ∈ s) :
      (∑ k ∈ s, p k * ‖u k - u j‖ ^ 2) ≤ (1 - p j) * D^2 := by
    calc
      _ ≤ ∑ k ∈ s, (p k * D^2 - if k = j then p k * D^2 else 0) := by
        apply Finset.sum_le_sum
        intro k hk
        by_cases hkj : k = j
        · subst k
          simp
        · rw [ite_eq_right hkj, sub_zero]
          exact mul_le_mul_of_nonneg_left
            ((sq_le_sq₀ (norm_nonneg _) hD).2 (hd k hk j hj)) (hn k hk)
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp]
        simp [hj]
        ring
  have hpair :
      (∑ j ∈ s, p j * ∑ k ∈ s, p k * ‖u k - u j‖ ^ 2) ≤
        (1 - ∑ j ∈ s, (p j)^2) * D^2 := by
    calc
      _ ≤ ∑ j ∈ s, p j * ((1 - p j) * D^2) :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hi j hj) (hn j hj)
      _ = _ := by
        simp_rw [← mul_assoc, mul_sub, mul_one, ← sq]
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, hp]
  rw [pairwise_variance s p u hp] at hpair
  have hC := mul_le_mul_of_nonneg_right (one_sub_sum_sq_le_card s p hp) (sq_nonneg D)
  linarith

/-- Deterministic one-step selection by weighted averaging. -/
lemma choose_one_step (s : Finset κ) (p : κ → ℝ) (u : κ → E)
    (hp : ∑ i ∈ s, p i = 1) (hn : ∀ i ∈ s, 0 < p i)
    (D : ℝ) (hD : 0 ≤ D)
    (hd : ∀ i ∈ s, ∀ j ∈ s, ‖u i - u j‖ ≤ D) (a : E) :
    ∃ j ∈ s, ‖a + (u j - mean s p u)‖ ^ 2 ≤
      ‖a‖ ^ 2 + ((s.card : ℝ) - 1) * D^2 / 4 := by
  let v := mean s p u
  have hc : (∑ i ∈ s, p i • (u i - v)) = 0 := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hp, one_smul]
    exact sub_self v
  have hi : (∑ i ∈ s, p i * (2 * ⟪a, u i - v⟫_ℝ)) = 0 := by
    calc
      _ = 2 * ∑ i ∈ s, p i * ⟪a, u i - v⟫_ℝ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = _ := by
        rw [weighted_inner, mean, hc, inner_zero_right, mul_zero]
  have ha : (∑ i ∈ s, p i * ‖a‖^2) = ‖a‖^2 := by
    rw [← Finset.sum_mul, hp, one_mul]
  have he : (∑ i ∈ s, p i * ‖a + (u i - v)‖ ^ 2) ≤
      ‖a‖ ^ 2 + ((s.card : ℝ) - 1) * D^2 / 4 := by
    simp_rw [norm_add_sq_real, mul_add]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ha, hi, add_zero]
    exact add_le_add_right (variance_le_support_budget s p u hp
      (fun i hi ↦ (hn i hi).le) D hD hd) _
  by_contra! h
  have hne : s.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hz
    rw [hz, Finset.sum_empty] at hp
    norm_num at hp
  have hh : (∑ i ∈ s, p i *
      (‖a‖ ^ 2 + ((s.card : ℝ) - 1) * D^2 / 4)) <
      ∑ i ∈ s, p i * ‖a + (u i - v)‖ ^ 2 :=
    Finset.sum_lt_sum_of_nonempty hne fun i hi ↦ mul_lt_mul_of_pos_left (h i hi) (hn i hi)
  rw [← Finset.sum_mul, hp, one_mul] at hh
  exact (not_lt_of_ge he) hh

end FiniteVariance

#print axioms FiniteVariance.weighted_sq_error
#print axioms FiniteVariance.pairwise_variance
#print axioms FiniteVariance.variance_le_support_budget
#print axioms FiniteVariance.choose_one_step
