/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported from Svyable/500 #470 at 95508fe9e9b162394536cbb167a2fe36cf6b8a01.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
/-!
# A per-index overlap budget for a finite union

This is the classical second-moment (Cauchy–Schwarz) inequality for a
finite union, written so that each retained index carries its own row
budget. Nothing here is a new inequality; the point is the restricted-row
form, which turns a quadratic loss into a linear one.
-/

open Finset

namespace OverlapBudget

variable {ι α : Type*} [DecidableEq α]

/-- Classical second moment for a union: the multiplicity function of the
union has first moment `∑ |E k|` and second moment `∑∑ |E k ∩ E l|`. -/
theorem certificate (K : Finset ι) (E : ι → Finset α) :
    (∑ k ∈ K, ((E k).card : ℝ)) ^ 2 ≤
      ((K.biUnion E).card : ℝ) * ∑ k ∈ K, ∑ l ∈ K, ((E k ∩ E l).card : ℝ) := by
  classical
  set U := K.biUnion E
  let f : α → ℝ := fun a => ((K.filter fun k => a ∈ E k).card : ℝ)
  have h1 : ∑ a ∈ U, f a = ∑ k ∈ K, ((E k).card : ℝ) := by
    simp only [f]
    norm_cast
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    rw [← Finset.card_filter]
    congr 1
    ext a
    simp only [Finset.mem_filter, U, Finset.mem_biUnion]
    exact ⟨fun h => h.2, fun h => ⟨⟨k, hk, h⟩, h⟩⟩
  have h2 : ∑ a ∈ U, f a ^ 2 = ∑ k ∈ K, ∑ l ∈ K, ((E k ∩ E l).card : ℝ) := by
    have hpt : ∀ a, f a ^ 2 = ∑ k ∈ K, ∑ l ∈ K,
        (if a ∈ E k ∩ E l then (1:ℝ) else 0) := by
      intro a
      simp only [f, Finset.card_filter]
      push_cast
      rw [sq, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      by_cases hk : a ∈ E k <;> by_cases hl : a ∈ E l <;> simp [hk, hl]
    rw [Finset.sum_congr rfl (fun a _ => hpt a), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    norm_cast
    congr 1
    ext a
    simp only [Finset.mem_filter, U, Finset.mem_biUnion]
    exact ⟨fun h => h.2, fun h => ⟨⟨k, hk, (Finset.mem_inter.mp h).1⟩, h⟩⟩
  have cs := sum_mul_sq_le_sq_mul_sq U (fun _ => (1:ℝ)) f
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cs
  rw [← h1, ← h2]
  exact cs

/-- Scaled row budget: if every retained index has weighted mass at least
`a` and weighted overlap row at most `B`, the union is linear in `|K|`. -/
theorem scaledCoverage (K : Finset ι) (E : ι → Finset α) {s a B : ℝ}
    (hs : 0 ≤ s) (ha : 0 ≤ a)
    (hE : ∀ k ∈ K, a ≤ s * (E k).card)
    (hrow : ∀ k ∈ K, s * ∑ l ∈ K, ((E k ∩ E l).card : ℝ) ≤ B) :
    (K.card : ℝ) * a ^ 2 ≤ ((K.biUnion E).card : ℝ) * (s * B) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  have hK : (0:ℝ) < K.card := by exact_mod_cast hne.card_pos
  have hsum : (K.card : ℝ) * a ≤ s * ∑ k ∈ K, ((E k).card : ℝ) := by
    calc (K.card : ℝ) * a = ∑ _k ∈ K, a := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ K, s * ((E k).card : ℝ) := Finset.sum_le_sum hE
      _ = s * ∑ k ∈ K, ((E k).card : ℝ) := by rw [Finset.mul_sum]
  have hrows : s * ∑ k ∈ K, ∑ l ∈ K, ((E k ∩ E l).card : ℝ) ≤ K.card * B := by
    calc s * ∑ k ∈ K, ∑ l ∈ K, ((E k ∩ E l).card : ℝ)
        = ∑ k ∈ K, s * ∑ l ∈ K, ((E k ∩ E l).card : ℝ) := by rw [Finset.mul_sum]
      _ ≤ ∑ _k ∈ K, B := Finset.sum_le_sum hrow
      _ = K.card * B := by rw [Finset.sum_const, nsmul_eq_mul]
  have cert := certificate K E
  have h1 : ((K.card : ℝ) * a) ^ 2 ≤ (s * ∑ k ∈ K, ((E k).card : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) ha) hsum 2
  have h3 := mul_le_mul_of_nonneg_left cert (sq_nonneg s)
  have h5 := mul_le_mul_of_nonneg_left hrows
    (mul_nonneg (Nat.cast_nonneg ((K.biUnion E).card)) hs)
  have h6 : (K.card : ℝ) * ((K.card : ℝ) * a ^ 2) ≤
      (K.card : ℝ) * (((K.biUnion E).card : ℝ) * (s * B)) := by
    linarith [h1, h3, h5]
  exact le_of_mul_le_mul_left h6 hK

/-- Row budget: with mass at least `μ` and overlap rows at most `C`, the
union has size at least `|K| μ² / C`, linear in the retained indices. -/
theorem linearCoverage (K : Finset ι) (E : ι → Finset α) {μ C : ℝ}
    (hμ : 0 ≤ μ) (hE : ∀ k ∈ K, μ ≤ (E k).card)
    (hrow : ∀ k ∈ K, ∑ l ∈ K, ((E k ∩ E l).card : ℝ) ≤ C) :
    (K.card : ℝ) * μ ^ 2 ≤ ((K.biUnion E).card : ℝ) * C := by
  have h := scaledCoverage K E (s := 1) (a := μ) (B := C) zero_le_one hμ
    (by simpa using hE) (by simpa using hrow)
  simpa using h

private theorem biUnion_const_of_nonempty (K : Finset ι) (A : Finset α)
    (hK : K.Nonempty) : (K.biUnion fun _ => A) = A := by
  ext a
  simp only [Finset.mem_biUnion]
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨hK.choose, hK.choose_spec, h⟩⟩

/-- Sharpness control: identical events attain equality in the certificate.
In particular no bound that adds the masses of correlated events, as an
independence heuristic would, can hold in general. -/
theorem identical_attains (K : Finset ι) (A : Finset α) (hK : K.Nonempty) :
    (∑ _k ∈ K, (A.card : ℝ)) ^ 2 =
      ((K.biUnion fun _ => A).card : ℝ) * ∑ _k ∈ K, ∑ _l ∈ K, ((A ∩ A).card : ℝ) := by
  rw [biUnion_const_of_nonempty K A hK, Finset.inter_self]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

/-- Falsifier for additive coverage: two copies of one nonempty event have
union strictly smaller than the sum of their sizes. -/
theorem additive_fails (A : Finset α) (hA : A.Nonempty) :
    ((Finset.univ : Finset (Fin 2)).biUnion fun _ => A).card <
      ∑ _k : Fin 2, A.card := by
  rw [biUnion_const_of_nonempty _ A Finset.univ_nonempty]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have := hA.card_pos
  omega

end OverlapBudget
