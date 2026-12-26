/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import TaggedSupport
import FiniteVariance
import Mathlib

/-!
# Sharp Euclidean endpoint rounding

Classical bound of Budish–Reny (2020), obtained here by combining the
tagged support surplus certificate with deterministic weighted
one-step rounding.
-/

open scoped BigOperators Pointwise InnerProductSpace

namespace EuclideanRounding

variable {ι κ E : Type*} [DecidableEq ι] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

private lemma round_stages (s : Finset ι) (F : ι → Finset κ)
    (p : κ → ℝ) (u : κ → E) (D : ℝ) (hD : 0 ≤ D)
    (hp : ∀ i, ∑ j ∈ F i, p j = 1)
    (hn : ∀ i j, j ∈ F i → 0 < p j)
    (hd : ∀ i j, j ∈ F i → ∀ k, k ∈ F i → ‖u j - u k‖ ≤ D)
    (a : E) :
    ∃ z : ι → E, (∀ i ∈ s, ∃ j ∈ F i, z i = u j) ∧
      ‖a + ∑ i ∈ s, (z i - FiniteVariance.mean (F i) p u)‖ ^ 2 ≤
      ‖a‖ ^ 2 + ∑ i ∈ s, (((F i).card : ℝ) - 1) * D^2 / 4 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 0, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨z, hz, hb⟩ := ih
    obtain ⟨j, hj, hnext⟩ := FiniteVariance.choose_one_step (F i) p u (hp i)
      (hn i) D hD (hd i) (a + ∑ k ∈ s, (z k - FiniteVariance.mean (F k) p u))
    let z' := Function.update z i (u j)
    have hz' (k : ι) (hk : k ∈ insert i s) : ∃ l ∈ F k, z' k = u l := by
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact ⟨j, hj, by simp [z']⟩
      · obtain ⟨l, hl, he⟩ := hz k hk
        have hki : k ≠ i := fun h ↦ hi (h ▸ hk)
        exact ⟨l, hl, by simpa [z', hki] using he⟩
    have hsum : (∑ k ∈ s, (z' k - FiniteVariance.mean (F k) p u)) =
        ∑ k ∈ s, (z k - FiniteVariance.mean (F k) p u) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hki : k ≠ i := fun h ↦ hi (h ▸ hk)
      simp [z', hki]
    refine ⟨z', hz', ?_⟩
    rw [Finset.sum_insert hi, Finset.sum_insert hi, hsum]
    have he : a + ((z' i - FiniteVariance.mean (F i) p u) +
        ∑ k ∈ s, (z k - FiniteVariance.mean (F k) p u)) =
        (a + ∑ k ∈ s, (z k - FiniteVariance.mean (F k) p u)) +
          (u j - FiniteVariance.mean (F i) p u) := by
      simp only [z', Function.update_self]
      abel
    rw [he]
    linarith

variable [Fintype ι] [FiniteDimensional ℝ E]

/-- Actual original-stage choices, with total squared error bounded by
the ambient dimension times D²/4. -/
lemma squared_endpoint_rounding {S : ι → Set E} {x : E} (D : ℝ) (hD : 0 ≤ D)
    (hx : x ∈ ∑ i, convexHull ℝ (S i))
    (hd : ∀ i u, u ∈ S i → ∀ v, v ∈ S i → ‖u - v‖ ≤ D) :
    ∃ z : ι → E, (∀ i, z i ∈ S i) ∧
      ‖x - ∑ i, z i‖ ^ 2 ≤ (Module.finrank ℝ E : ℝ) * D^2 / 4 := by
  classical
  obtain ⟨K, hK, idx, u, p, hu, hpos, hp, hx', hcard⟩ :=
    TaggedRounding.tagged_support_budget hx
  let := hK
  let F : ι → Finset K := fun i ↦ Finset.univ.filter fun j ↦ idx j = i
  have hp' (i : ι) : ∑ j ∈ F i, p j = 1 := hp i
  have hne (i : ι) : (F i).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h
    have hh := hp' i
    rw [h, Finset.sum_empty] at hh
    norm_num at hh
  have hf (i : ι) (j : K) (hj : j ∈ F i) : idx j = i := by
    exact (Finset.mem_filter.mp hj).2
  have hsum : (∑ i, FiniteVariance.mean (F i) p u) = x := by
    calc
      _ = ∑ j, p j • u j := by
        simp only [FiniteVariance.mean, F]
        exact Finset.sum_fiberwise Finset.univ idx _
      _ = x := hx'
  obtain ⟨z, hz, hb⟩ := round_stages Finset.univ F p u D hD hp'
    (fun i j _ ↦ hpos j) (fun i j hj k hk ↦ hd i (u j)
      (by simpa only [hf i j hj] using hu j) (u k)
      (by simpa only [hf i k hk] using hu k)) 0
  refine ⟨z, fun i ↦ ?_, ?_⟩
  · obtain ⟨j, hj, he⟩ := hz i (Finset.mem_univ i)
    rw [he, ← hf i j hj]
    exact hu j
  have hs := TaggedRounding.total_support_excess idx p (Module.finrank ℝ E) hcard hp
  change (∑ i, ((F i).card - 1)) ≤ Module.finrank ℝ E at hs
  have hc (i : ι) : ((F i).card : ℝ) - 1 = (((F i).card - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (Finset.card_pos.mpr (hne i)), Nat.cast_one]
  have hR : (∑ i, (((F i).card : ℝ) - 1)) ≤ (Module.finrank ℝ E : ℝ) := by
    simp_rw [hc]
    exact_mod_cast hs
  have hB : (∑ i, (((F i).card : ℝ) - 1) * D^2 / 4) ≤
      (Module.finrank ℝ E : ℝ) * D^2 / 4 := by
    simp_rw [mul_div_assoc]
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hR (by positivity)
  rw [norm_sub_rev, ← hsum, ← Finset.sum_sub_distrib]
  have hb' : ‖∑ i, (z i - FiniteVariance.mean (F i) p u)‖ ^ 2 ≤
      ∑ i, (((F i).card : ℝ) - 1) * D^2 / 4 := by
    simpa only [zero_add, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hb
  exact hb'.trans hB

/-- Budish–Reny Euclidean rounding bound. -/
lemma endpoint_rounding {S : ι → Set E} {x : E} (D : ℝ) (hD : 0 ≤ D)
    (hx : x ∈ ∑ i, convexHull ℝ (S i))
    (hd : ∀ i u, u ∈ S i → ∀ v, v ∈ S i → ‖u - v‖ ≤ D) :
    ∃ z : ι → E, (∀ i, z i ∈ S i) ∧
      ‖x - ∑ i, z i‖ ≤ D * Real.sqrt (Module.finrank ℝ E : ℝ) / 2 := by
  obtain ⟨z, hz, he⟩ := squared_endpoint_rounding D hD hx hd
  refine ⟨z, hz, (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_⟩
  calc
    _ ≤ (Module.finrank ℝ E : ℝ) * D^2 / 4 := he
    _ = _ := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring

end EuclideanRounding

#print axioms EuclideanRounding.squared_endpoint_rounding
#print axioms EuclideanRounding.endpoint_rounding
