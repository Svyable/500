/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import StackedFibers
open Finset Erdos539Small Erdos539Eight Erdos539Stack
namespace Erdos539Stack
noncomputable section
open Classical

/-- Singleton positive shadows cannot accommodate many large fibres:
one varying fibre forces every large fibre to vary in a common
coordinate, and the reverse stack is paid wholly by the zero budget.
Small fibres outside the chosen set need not be controlled. -/
theorem singleton_gap_large_fibers {ι : Type*} (F : Finset (V ι))
    (i : ι) (S : Finset ℤ) (hS : S ⊆ F.image (fun x=>x i))
    (huniq : ∀ a∈S, ∀ t∈S, t<a→(fiber (shadow F) i (a-t)).card=1)
    (hsize : ∀ a∈S,(fiber (shadow F) i 0).card<2*(fiber F i a).card)
    (hex : ∃ a∈S,2≤(fiber F i a).card) :
    S.card+1≤(fiber (shadow F) i 0).card := by
  let G := F.filter (fun x=>x i∈S)
  have hGF : G⊆F := filter_subset _ _
  have hGS : G.image (fun x=>x i)=S := by
    ext t
    constructor
    · intro ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      exact (mem_filter.mp hx).2
    · intro ht
      obtain ⟨x,hx,hxi⟩ := mem_image.mp (hS ht)
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hxi ▸ ht⟩,hxi⟩
  have hfe (a : ℤ) (ha : a∈S) : fiber G i a=fiber F i a := by
    ext x
    simp only [fiber,mem_filter,G]
    constructor
    · intro h; exact ⟨h.1.1,h.2⟩
    · rintro ⟨hx,hxi⟩
      exact ⟨⟨hx,by simpa [hxi] using ha⟩,hxi⟩
  have hmono : shadow G⊆shadow F := by
    intro z hz
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    exact mem_shadow (hGF hx) (hGF hy)
  have hsub (a : ℤ) : (fiber (shadow G) i a) ⊆ fiber (shadow F) i a :=
    filter_subset_filter _ hmono
  have hz := card_le_card (hsub 0)
  have hguniq : ∀ a∈G.image (fun x=>x i),∀ t∈G.image (fun x=>x i),
      t<a→(fiber (shadow G) i (a-t)).card=1 := by
    intro a ha t ht hlt
    have hle := card_le_card (hsub (a-t))
    rw [hGS] at ha ht
    rw [huniq a ha t ht hlt] at hle
    have hapos : a∈G.image (fun x=>x i) := hGS.symm ▸ ha
    have htpos : t∈G.image (fun x=>x i) := hGS.symm ▸ ht
    obtain ⟨x,hx,hxi⟩ := mem_image.mp hapos
    obtain ⟨y,hy,hyi⟩ := mem_image.mp htpos
    have hpos : 0<(fiber (shadow G) i (a-t)).card := by
      apply card_pos.mpr
      refine ⟨pos (x-y), mem_filter.mpr ⟨mem_shadow hx hy,?_⟩⟩
      change max (x i-y i) 0=a-t
      rw [hxi,hyi,max_eq_left (by omega)]
    omega
  obtain ⟨a,ha,ha2⟩ := hex
  have hag : a∈G.image (fun x=>x i) := hGS.symm ▸ ha
  have hGn : G.Nonempty := by
    obtain ⟨x,hx,_⟩ := mem_image.mp hag
    exact ⟨x,hx⟩
  have hgsize (t : ℤ) (ht : t∈G.image (fun x=>x i)) :
      (fiber (shadow G) i 0).card<2*(fiber G i t).card := by
    rw [hGS] at ht
    rw [hfe t ht]
    exact lt_of_le_of_lt hz (hsize t ht)
  have h := uniform_cross_budget G i hGn hguniq hgsize hag (by rwa [hfe a ha])
  rw [hGS] at h
  exact h.trans hz

#print axioms singleton_gap_large_fibers
end
end Erdos539Stack
