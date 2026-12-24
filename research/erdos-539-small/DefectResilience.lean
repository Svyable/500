/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import DeletionResilience
open Finset Erdos539Small Erdos539Eight Erdos539Nine Erdos539Resilience
namespace Erdos539Defect
noncomputable section
open Classical

/-- Deletion can consume at most the gap between the available shadow
budget and the lower bound for the retained number of points. -/
theorem shadow_loss_le {ι : Type*} (n q L : ℕ)
    (base : ∀ A : Finset (V ι),A.card=n→L≤(shadow A).card)
    (F U : Finset (V ι)) (hUF : U⊆F) (hU : n≤U.card)
    (hF : (shadow F).card≤q) :
    ((shadow F)\(shadow U)).card≤q-L := by
  obtain ⟨A,hAU,hA⟩ := exists_subset_card_eq hU
  have hl := (base A hA).trans (card_le_card (shadow_mono hAU))
  rw [card_sdiff_of_subset (shadow_mono hUF)]
  omega

/-- Distinct lost projected features require distinct lost full shadows.
No injectivity or dimensionality hypothesis. -/
theorem projected_loss_le {ι α : Type*} [DecidableEq α] (n q L : ℕ)
    (base : ∀ A : Finset (V ι),A.card=n→L≤(shadow A).card)
    (F U : Finset (V ι)) (hUF : U⊆F) (hU : n≤U.card)
    (hF : (shadow F).card≤q) (f : V ι→α) :
    (((shadow F).image f)\((shadow U).image f)).card≤q-L := by
  have hsub : ((shadow F).image f)\((shadow U).image f)⊆
      (((shadow F)\(shadow U)).image f) := by
    intro x hx
    obtain ⟨hx,hout⟩ := mem_sdiff.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    refine mem_image.mpr ⟨y,mem_sdiff.mpr ⟨hy,?_⟩,rfl⟩
    intro hyU
    exact hout (mem_image_of_mem _ hyU)
  exact (card_le_card hsub).trans (card_image_le.trans (shadow_loss_le n q L base F U hUF hU hF))

/-- For a hypothetical nine-shadow twelve-point set, deleting any three
points can lose at most one distinct projected feature, by h(9)=8. -/
theorem twelve_three_deletions_at_most_one {ι α : Type*} [DecidableEq α]
    (F U : Finset (V ι)) (hUF : U⊆F) (hU : 9≤U.card)
    (hF : (shadow F).card≤9) (f : V ι→α) :
    (((shadow F).image f)\((shadow U).image f)).card≤1 := by
  exact projected_loss_le 9 9 8 nine_shadow_bound F U hUF hU hF f

#print axioms shadow_loss_le
#print axioms projected_loss_le
#print axioms twelve_three_deletions_at_most_one
end
end Erdos539Defect
