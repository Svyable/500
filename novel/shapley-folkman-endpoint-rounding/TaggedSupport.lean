/-
Copyright (c) 2026 Kristofer Gaudel and Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kristofer Gaudel (tagged Carathéodory proof), Sven Hardy Benson (support certificate)
-/
import ShapleyFolkmanDonor
import Mathlib

/-!
# Tagged support budget in the Shapley–Folkman argument

This extracts the internal support bound of Gaudel's tagged lifting proof
(Mathlib PR #42669), without replacing its existing statement. Every stage
gets a positive finite weighted support, while the total surplus support
size beyond one choice per stage is at most the ambient dimension.
-/

open Finset Module Set
open scoped Pointwise BigOperators

namespace TaggedRounding

universe u v w

variable {𝕜 : Type w} {E : Type u} {ι : Type v} [Field 𝕜] [LinearOrder 𝕜]
  [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- A tagged support certificate retaining the entire dimension budget,
not merely the number of non-singleton stages. Weights in each tag fiber
sum to one and the total weighted sum is the given endpoint. -/
theorem tagged_support_budget [Fintype ι] [DecidableEq ι] [FiniteDimensional 𝕜 E]
    {t : ι → Set E} {x : E} (hx : x ∈ ∑ i, convexHull 𝕜 (t i)) :
    ∃ (κ : Type (max u v w)) (_ : Fintype κ) (idx : κ → ι)
      (pt : κ → E) (w : κ → 𝕜),
      (∀ j, pt j ∈ t (idx j)) ∧ (∀ j, 0 < w j) ∧
      (∀ i, ∑ j ∈ Finset.univ.filter (fun j ↦ idx j = i), w j = 1) ∧
      (∑ j, w j • pt j) = x ∧
      Fintype.card κ ≤ Fintype.card ι + finrank 𝕜 E := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨PEmpty, inferInstance, PEmpty.elim, PEmpty.elim, PEmpty.elim,
      fun j ↦ PEmpty.elim j, fun j ↦ PEmpty.elim j, fun i ↦ (hι.false i).elim, ?_, ?_⟩
    · simp only [Finset.univ_eq_empty, Finset.sum_empty] at hx ⊢
      exact (Set.mem_zero.mp hx).symm
    · simp
  obtain ⟨y, hy, hyx⟩ := (mem_fintype_sum _ _).mp hx
  have hnpos : (0 : 𝕜) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hp := ShapleyFolkman.lifted_mem_convexHull hy
  rw [hyx] at hp
  obtain ⟨κ, hfin, q, w, hrange, hai, hwpos, hwsum, hcomb⟩ :=
    eq_pos_convex_span_of_mem_convexHull hp
  -- `let`, not `have`: `have` discards the value, and the instance would then no longer match
  -- the one inside `hcomb`.
  let := hfin
  -- Componentwise `smul` on the product, as `rfl`-lemmas usable by `simp only`.
  have hsm1 : ∀ (c : 𝕜) (p : E × (ι → 𝕜)), (c • p).1 = c • p.1 := fun _ _ ↦ rfl
  have hsm2 : ∀ (c : 𝕜) (p : E × (ι → 𝕜)), (c • p).2 = c • p.2 := fun _ _ ↦ rfl
  have hmem : ∀ j, ∃ i, ∃ z ∈ t i, ((z, Pi.single i 1) : E × (ι → 𝕜)) = q j := fun j ↦ by
    obtain ⟨i, h1, h2⟩ : ∃ i, (q j).1 ∈ t i ∧ (q j).2 = Pi.single i 1 := by
      simpa using hrange (Set.mem_range_self j)
    exact ⟨i, (q j).1, h1, Prod.ext rfl h2.symm⟩
  choose idx pt hpt hqeq using hmem
  have hq1 : ∀ j, (q j).1 = pt j := fun j ↦ by rw [← hqeq j]
  have hq2 : ∀ j, (q j).2 = Pi.single (idx j) 1 := fun j ↦ by rw [← hqeq j]
  set F : ι → Finset κ := fun i ↦ {j ∈ Finset.univ | idx j = i} with hF
  -- Reading the second coordinate at `i` shows the fiber over `i` has total weight `n⁻¹`.
  have hsnd : ∀ i, ∑ j ∈ F i, w j = (Fintype.card ι : 𝕜)⁻¹ := by
    intro i
    have h := congrArg (fun p : E × (ι → 𝕜) ↦ p.2 i) hcomb
    simp only [Prod.snd_sum, hsm2, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hq2] at h
    simp only [hF, Finset.sum_filter]
    rw [← h]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Pi.single_apply]
    by_cases hji : idx j = i
    · simp [hji]
    · simp [hji, Ne.symm hji]
  have hpt' (j : κ) : pt j ∈ t (idx j) := hpt j
  have hfst : ∑ j, w j • pt j = (Fintype.card ι : 𝕜)⁻¹ • x := by
    have h := congrArg (fun p : E × (ι → 𝕜) ↦ p.1) hcomb
    simpa only [Prod.fst_sum, hsm1, hq1] using h
  refine ⟨κ, hfin, idx, pt, (fun j ↦ (Fintype.card ι : 𝕜) * w j),
    hpt', (fun j ↦ mul_pos hnpos (hwpos j)), ?_, ?_, ?_⟩
  · intro i
    change ∑ j ∈ F i, (Fintype.card ι : 𝕜) * w j = 1
    rw [← Finset.mul_sum, hsnd i, mul_inv_cancel₀ hnpos.ne']
  · calc
      _ = (Fintype.card ι : 𝕜) • ∑ j, w j • pt j := by
        rw [Finset.smul_sum]
        simp_rw [smul_smul]
      _ = x := by rw [hfst, smul_smul, mul_inv_cancel₀ hnpos.ne', one_smul]
  · have hcard : Fintype.card κ ≤ finrank 𝕜 E + Fintype.card ι := by
      refine ShapleyFolkman.card_le_of_affineIndependent_of_sum_eq_one hai (fun j ↦ ?_)
      rw [hq2]
      simp
    simpa only [Nat.add_comm] using hcard

/-- Nonempty normalized fibers spend one support slot each. All remaining
support slots are collectively bounded by the ambient dimension. -/
lemma total_support_excess {κ : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (idx : κ → ι) (w : κ → 𝕜) (d : ℕ)
    (hcard : Fintype.card κ ≤ Fintype.card ι + d)
    (hweight : ∀ i, ∑ j ∈ Finset.univ.filter (fun j ↦ idx j = i), w j = 1) :
    (∑ i, ((Finset.univ.filter (fun j ↦ idx j = i)).card - 1)) ≤ d := by
  classical
  let F : ι → Finset κ := fun i ↦ Finset.univ.filter (fun j ↦ idx j = i)
  have hne (i : ι) : (F i).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h
    have hh := hweight i
    change ∑ j ∈ F i, w j = 1 at hh
    rw [h, Finset.sum_empty] at hh
    exact zero_ne_one hh
  have hpart : ∑ i, (F i).card = Fintype.card κ := by
    simp only [F]
    rw [← Finset.card_univ]
    exact (Finset.card_eq_sum_card_fiberwise (fun j _ ↦ by simp)).symm
  have he : (∑ i, ((F i).card - 1)) + Fintype.card ι = ∑ i, (F i).card := by
    calc
      _ = (∑ i, ((F i).card - 1)) + ∑ _i : ι, (1 : ℕ) := by simp
      _ = ∑ i, ((F i).card - 1 + 1) := by rw [Finset.sum_add_distrib]
      _ = _ := by
        exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (Finset.card_pos.mpr (hne i))
  change (∑ i, ((F i).card - 1)) ≤ d
  omega

end TaggedRounding

#print axioms TaggedRounding.tagged_support_budget
#print axioms TaggedRounding.total_support_excess
