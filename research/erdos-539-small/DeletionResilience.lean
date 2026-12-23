/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TenExact
open Finset Erdos539Small Erdos539Nine Erdos539Eight
namespace Erdos539Resilience
noncomputable section
open Classical

theorem shadow_mono {ι : Type*} {A B : Finset (V ι)} (h : A⊆B) : shadow A⊆shadow B := by
  intro z hz
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hz
  exact mem_shadow (h (mem_product.mp hxy).1) (h (mem_product.mp hxy).2)

/-- A sharp shadow threshold at n forces every larger configuration
saturating the same budget to retain all shadows after deletion down to n. -/
theorem deletion_stable {ι : Type*} (n q : ℕ)
    (base : ∀ A : Finset (V ι),A.card=n→q≤(shadow A).card)
    (F U : Finset (V ι)) (hUF : U⊆F)
    (hU : n≤U.card) (hF : (shadow F).card≤q) :
    shadow U=shadow F := by
  obtain ⟨A,hAU,hA⟩ := exists_subset_card_eq hU
  apply eq_of_subset_of_card_le (shadow_mono hUF)
  exact hF.trans ((base A hA).trans (card_le_card (shadow_mono hAU)))

/-- This saturation constraint survives arbitrary projections of the shadow
set, including finite rank codes; no injectivity premise is needed. -/
theorem projected_deletion_stable {ι α : Type*} [DecidableEq α] (n q : ℕ)
    (base : ∀ A : Finset (V ι),A.card=n→q≤(shadow A).card)
    (F U : Finset (V ι)) (hUF : U⊆F) (hU : n≤U.card)
    (hF : (shadow F).card≤q) (f : V ι→α) :
    (shadow U).image f=(shadow F).image f := by
  rw [deletion_stable n q base F U hUF hU hF]

def sourceSupport {ι α : Type*} [DecidableEq α] (F : Finset (V ι)) (f : V ι→α) (z : α) :=
  F.filter fun x=>∃ y∈F, f (pos (x-y))=z

def sinkSupport {ι α : Type*} [DecidableEq α] (F : Finset (V ι)) (f : V ι→α) (z : α) :=
  F.filter fun y=>∃ x∈F, f (pos (x-y))=z

/-- Every projected shadow has too many distinct sources to destroy it
by deleting fewer than the available redundancy. -/
theorem source_support_lower {ι α : Type*} [DecidableEq α] (n q : ℕ)
    (base : ∀ A : Finset (V ι),A.card=n→q≤(shadow A).card)
    (F : Finset (V ι)) (hFn : n≤F.card) (hF : (shadow F).card≤q)
    (f : V ι→α) (z : α) (hz : z∈(shadow F).image f) :
    F.card-n+1≤(sourceSupport F f z).card := by
  let S := sourceSupport F f z
  have hSF : S⊆F := filter_subset _ _
  let U := F\S
  by_contra! h
  change S.card<F.card-n+1 at h
  have hS_le := card_le_card hSF
  have hU : n≤U.card := by change n≤(F\S).card; rw [card_sdiff_of_subset hSF]; omega
  have he := projected_deletion_stable n q base F U sdiff_subset hU hF f
  rw [← he] at hz
  obtain ⟨w,hw,hwe⟩ := mem_image.mp hz
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hw
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,y,(mem_sdiff.mp hy).1,hwe⟩)

theorem sink_support_lower {ι α : Type*} [DecidableEq α] (n q : ℕ)
    (base : ∀ A : Finset (V ι),A.card=n→q≤(shadow A).card)
    (F : Finset (V ι)) (hFn : n≤F.card) (hF : (shadow F).card≤q)
    (f : V ι→α) (z : α) (hz : z∈(shadow F).image f) :
    F.card-n+1≤(sinkSupport F f z).card := by
  let S := sinkSupport F f z
  have hSF : S⊆F := filter_subset _ _
  let U := F\S
  by_contra! h
  change S.card<F.card-n+1 at h
  have hS_le := card_le_card hSF
  have hU : n≤U.card := by change n≤(F\S).card; rw [card_sdiff_of_subset hSF]; omega
  have he := projected_deletion_stable n q base F U sdiff_subset hU hF f
  rw [← he] at hz
  obtain ⟨w,hw,hwe⟩ := mem_image.mp hz
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hw
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,x,(mem_sdiff.mp hx).1,hwe⟩)

/-- For the next open threshold h(11), every pair deletion preserves
the complete shadow set if a hypothetical eight-shadow example exists. -/
theorem eleven_pair_deletion {ι : Type*} (F U : Finset (V ι)) (hUF : U⊆F)
    (hU : 9≤U.card) (hF : (shadow F).card≤8) : shadow U=shadow F :=
  deletion_stable 9 8 nine_shadow_bound F U hUF hU hF

theorem eleven_projected_support {ι α : Type*} [DecidableEq α] (F : Finset (V ι))
    (hFn : F.card=11) (hF : (shadow F).card≤8) (f : V ι→α)
    (z : α) (hz : z∈(shadow F).image f) :
    3≤(sourceSupport F f z).card ∧ 3≤(sinkSupport F f z).card := by
  have h := source_support_lower 9 8 nine_shadow_bound F (by omega) hF f z hz
  have h' := sink_support_lower 9 8 nine_shadow_bound F (by omega) hF f z hz
  omega

/-- A maximal projected gap can only be realized from the top level to
the bottom level. Saturation forces each extreme fibre to retain enough
points that deleting down to n cannot erase it. -/
theorem extreme_fibres_lower {ι : Type*} (n q : ℕ)
    (base : ∀ A : Finset (V ι),A.card=n→q≤(shadow A).card)
    (F : Finset (V ι)) (hFn : n≤F.card) (hF : (shadow F).card≤q)
    (i : ι) (lo hi : ℤ)
    (hlo : lo∈levels F i) (hhi : hi∈levels F i)
    (hlt : lo<hi) (hb : ∀ a∈levels F i,lo≤a∧a≤hi) :
    F.card-n+1≤(fiber F i lo).card ∧ F.card-n+1≤(fiber F i hi).card := by
  let f : V ι→ℤ := fun z=>z i
  have hz : hi-lo∈(shadow F).image f := by
    change hi-lo∈gaps F i
    simpa [max_eq_left (by omega : 0≤hi-lo)] using mem_gap F i hhi hlo
  have hS := source_support_lower n q base F hFn hF f (hi-lo) hz
  have hT := sink_support_lower n q base F hFn hF f (hi-lo) hz
  have hSsub : sourceSupport F f (hi-lo)⊆fiber F i hi := by
    intro x hx
    obtain ⟨hx, y,hy,hxy⟩ := mem_filter.mp hx
    have hx' := hb (x i) (mem_image_of_mem _ hx)
    have hy' := hb (y i) (mem_image_of_mem _ hy)
    change max (x i-y i) 0=hi-lo at hxy
    exact mem_filter.mpr ⟨hx,by omega⟩
  have hTsub : sinkSupport F f (hi-lo)⊆fiber F i lo := by
    intro y hy
    obtain ⟨hy,x,hx,hxy⟩ := mem_filter.mp hy
    have hx' := hb (x i) (mem_image_of_mem _ hx)
    have hy' := hb (y i) (mem_image_of_mem _ hy)
    change max (x i-y i) 0=hi-lo at hxy
    exact mem_filter.mpr ⟨hy,by omega⟩
  exact ⟨hT.trans (card_le_card hTsub),hS.trans (card_le_card hSsub)⟩

#print axioms extreme_fibres_lower

#print axioms deletion_stable
#print axioms projected_deletion_stable
#print axioms source_support_lower
#print axioms sink_support_lower
#print axioms eleven_pair_deletion
#print axioms eleven_projected_support
end
end Erdos539Resilience
