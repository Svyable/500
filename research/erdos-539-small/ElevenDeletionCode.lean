/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import ElevenActual
import TransversalResilience
open Finset Erdos539Small Erdos539Eight Erdos539Resilience
namespace Erdos539Eleven
noncomputable section
open Classical

/-- An arbitrary row-code multiset representing a subset has the same
coded positive differences as the actual subset's projected shadows.
The rank code is always taken in the original configuration. -/
theorem keySet_subset_rows {ι : Type*} (F U : Finset (V ι))
    (hF : F.card=11) (hD : (shadow F).card≤8) (hUF : U⊆F)
    (cs : List ι) (hc : ∀ i∈cs,2≤(Erdos539Nine.levels F i).card)
    (R : List ℕ) (hR : (R : Multiset ℕ)=U.val.map (rowCode F cs)) :
    keySet cs.length R=(shadow U).image (shadowCode F cs) := by
  have hr (t : ℕ) : t∈R ↔ ∃ x∈U,rowCode F cs x=t := by
    change t∈(R : Multiset ℕ) ↔ _
    rw [hR,Multiset.mem_map]
    rfl
  ext z
  constructor
  · intro hz
    obtain ⟨⟨u,v⟩,huv,rfl⟩ := mem_image.mp hz
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    obtain ⟨x,hx,rfl⟩ := (hr u).mp (List.mem_toFinset.mp hu)
    obtain ⟨y,hy,rfl⟩ := (hr v).mp (List.mem_toFinset.mp hv)
    exact mem_image.mpr ⟨pos (x-y),mem_shadow hx hy,(rowCode_pair F hF hD cs hc (hUF hx) (hUF hy)).symm⟩
  · intro hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hw
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    refine mem_image.mpr ⟨(rowCode F cs x,rowCode F cs y),mem_product.mpr ⟨?_,?_⟩,
      rowCode_pair F hF hD cs hc (hUF hx) (hUF hy)⟩
    · exact List.mem_toFinset.mpr ((hr _).mpr ⟨x,hx,rfl⟩)
    · exact List.mem_toFinset.mpr ((hr _).mpr ⟨y,hy,rfl⟩)

lemma rows_erase_map {ι : Type*} (F U : Finset (V ι)) (cs : List ι)
    (R : List ℕ) (hR : (R : Multiset ℕ)=U.val.map (rowCode F cs))
    {x : V ι} (hx : x∈U) :
    ((R.erase (rowCode F cs x) : List ℕ) : Multiset ℕ)=(U.erase x).val.map (rowCode F cs) := by
  rw [← Multiset.coe_erase,hR,← Multiset.map_erase_of_mem _ _ (show x∈U.val from hx)]
  rfl

/-- The full pair-deletion test can be run directly on a projected rank
list, even when the two deleted codes are equal. It is an exact necessary
condition, not a heuristic on multiplicities. -/
theorem coded_pair_deletion {ι : Type*} (F : Finset (V ι))
    (hF : F.card=11) (hD : (shadow F).card≤8) (cs : List ι)
    (hc : ∀ i∈cs,2≤(Erdos539Nine.levels F i).card)
    (t u : ℕ) (ht : t∈rows F cs) (hu : u∈(rows F cs).erase t) :
    keySet cs.length (((rows F cs).erase t).erase u)=keySet cs.length (rows F cs) := by
  let R := rows F cs
  have hR : (R : Multiset ℕ)=F.val.map (rowCode F cs) := by simp [R,rows,Multiset.sort_eq]
  obtain ⟨x,hx,he⟩ := (rows_mem F cs).mp ht
  have hm : ((R.erase t : List ℕ) : Multiset ℕ)=(F.erase x).val.map (rowCode F cs) := by
    rw [← he]
    exact rows_erase_map F F cs R hR hx
  have hu' : u∈((R.erase t : List ℕ) : Multiset ℕ) := hu
  rw [hm,Multiset.mem_map] at hu'
  obtain ⟨y,hy,hyu⟩ := hu'
  change y∈F.erase x at hy
  let U := (F.erase x).erase y
  have hUF : U⊆F := fun z hz=>mem_of_mem_erase (mem_of_mem_erase hz)
  have hU : U.card=9 := by rw [show U=(F.erase x).erase y by rfl,card_erase_of_mem hy,card_erase_of_mem hx,hF]
  have hmu : (((R.erase t).erase u : List ℕ) : Multiset ℕ)=U.val.map (rowCode F cs) := by
    rw [← hyu]
    exact rows_erase_map F (F.erase x) cs (R.erase t) hm hy
  rw [keySet_subset_rows F U hF hD hUF cs hc _ hmu,rows_keyset F hF hD cs hc]
  exact projected_deletion_stable 9 8 Erdos539Nine.nine_shadow_bound F U hUF hU.ge hD (shadowCode F cs)

#print axioms coded_pair_deletion
end
end Erdos539Eleven
