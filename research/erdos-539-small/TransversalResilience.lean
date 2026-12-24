/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import DeletionResilience
open Finset Erdos539Small Erdos539Eight Erdos539Nine Erdos539Resilience
namespace Erdos539Transversal
noncomputable section
open Classical

/-- The complete deletion invariant: every vertex cover of the directed
witness graph for a projected shadow must contain more vertices than
can be deleted while preserving the sharp underlying threshold.
This is stronger than choosing only all sources or all sinks. -/
theorem witness_cover_lower {ι α : Type*} [DecidableEq α] (n q : ℕ)
    (base : ∀ A : Finset (V ι),A.card=n→q≤(shadow A).card)
    (F C : Finset (V ι)) (hCF : C⊆F) (hFn : n≤F.card)
    (hF : (shadow F).card≤q) (f : V ι→α) (z : α)
    (hz : z∈(shadow F).image f)
    (hcover : ∀ x∈F,∀ y∈F,f (pos (x-y))=z→x∈C∨y∈C) :
    F.card-n+1≤C.card := by
  by_contra! h
  let U := F\C
  have hC := card_le_card hCF
  have hU : n≤U.card := by
    change n≤(F\C).card
    rw [card_sdiff_of_subset hCF]
    omega
  have he := projected_deletion_stable n q base F U sdiff_subset hU hF f
  rw [← he] at hz
  obtain ⟨w,hw,hwe⟩ := mem_image.mp hz
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hw
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  rcases hcover x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 hwe with hxC|hyC
  · exact (mem_sdiff.mp hx).2 hxC
  · exact (mem_sdiff.mp hy).2 hyC

theorem eleven_no_two_vertex_cover {ι α : Type*} [DecidableEq α]
    (F C : Finset (V ι)) (hCF : C⊆F) (hFn : F.card=11)
    (hF : (shadow F).card≤8) (f : V ι→α) (z : α)
    (hz : z∈(shadow F).image f) (hC : C.card≤2) :
    ∃ x∈F,∃ y∈F,f (pos (x-y))=z∧x∉C∧y∉C := by
  by_contra! h
  have hc : ∀ x∈F,∀ y∈F,f (pos (x-y))=z→x∈C∨y∈C := by
    intro x hx y hy he
    exact or_iff_not_imp_left.mpr (h x hx y hy he)
  have hh := witness_cover_lower 9 8 nine_shadow_bound F C hCF (by omega) hF f z hz hc
  omega

#print axioms witness_cover_lower
#print axioms eleven_no_two_vertex_cover
end
end Erdos539Transversal
