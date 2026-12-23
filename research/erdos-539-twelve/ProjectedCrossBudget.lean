/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveGap
open scoped Pointwise
open Finset Erdos539Small Erdos539Eight
namespace Erdos539Projection
noncomputable section
open Classical

/-- The two directed projection buckets jointly pay for every ordinary
difference between two full point fibers. No projection dimension
or injectivity assumption is needed. -/
theorem projected_cross_budget {ι α β : Type*} [DecidableEq α] [DecidableEq β]
    (F : Finset (V ι)) (f : V ι→α) (φ : V ι→β) (tag : α→α→β)
    (hcompat : ∀ x∈F,∀ y∈F,φ (pos (x-y))=tag (f x) (f y))
    {a b : α} (ha : a∈F.image f) (hb : b∈F.image f) :
    (F.filter fun x=>f x=a).card+(F.filter fun x=>f x=b).card-1 ≤
      ((shadow F).filter fun z=>φ z=tag a b).card *
      ((shadow F).filter fun z=>φ z=tag b a).card := by
  let A := F.filter fun x=>f x=a
  let B := F.filter fun x=>f x=b
  obtain ⟨x,hx,hxa⟩ := mem_image.mp ha
  obtain ⟨y,hy,hyb⟩ := mem_image.mp hb
  have hA : A.Nonempty := ⟨x,mem_filter.mpr ⟨hx,hxa⟩⟩
  have hB : B.Nonempty := ⟨y,mem_filter.mpr ⟨hy,hyb⟩⟩
  have hlo := cauchy_davenport_of_isAddTorsionFree hA hB.neg
  have h : A.card+B.card-1≤(A-B).card := by simpa [sub_eq_add_neg] using hlo
  refine h.trans ?_
  rw [←card_product]
  apply card_le_card_of_injOn (fun z=>(pos z,pos (-z)))
  · intro z hz
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hz
    obtain ⟨huF,hua⟩ := mem_filter.mp hu
    obtain ⟨hvF,hvb⟩ := mem_filter.mp hv
    apply mem_product.mpr
    refine ⟨mem_filter.mpr ⟨mem_shadow huF hvF,?_⟩,mem_filter.mpr ⟨?_,?_⟩⟩
    · rw [hcompat u huF v hvF,hua,hvb]
    · simpa only [neg_sub] using mem_shadow hvF huF
    · change φ (pos (-(u-v)))=tag b a
      rw [neg_sub,hcompat v hvF u huF,hua,hvb]
  · intro z _ w _ he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    funext j
    have e1 := congrFun h1 j
    have e2 := congrFun h2 j
    simp only [pos,Pi.neg_apply] at e1 e2
    omega

#print axioms projected_cross_budget
end
end Erdos539Projection
