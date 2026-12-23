/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRestricted
open Finset Erdos539Small Erdos539Eight Erdos539Nine
namespace Erdos539Twelve
noncomputable section
open Classical
theorem rows_multiplicityOK_partial {ι : Type*} (F : Finset (V ι)) (hF : F.card=12)
    (hD : (shadow F).card≤9) (cs : List ι)
    (hc : ∀ i∈cs,2≤(levels F i).card)
    (R : List ℕ) (hR : R.Subperm (rows F cs)) :
    multiplicityOK cs.length R=true := by
  let keys := keyList cs.length R
  let φ := shadowCode F cs
  let D := shadow F
  let w (k : ℕ) := (D.filter fun z=>φ z=k).card
  have hkeys : keys.toFinset⊆D.image φ := by
    rw [keyList_toFinset,←rows_keyset F hF hD cs hc]
    apply keySet_subset
    intro x hx
    exact hR.subset hx
  have hwpos : ∀ k∈keys,0<w k := by
    intro k hk
    have hm : k∈keys.toFinset := List.mem_toFinset.mpr hk
    obtain ⟨z,hz,hzk⟩ := mem_image.mp (hkeys hm)
    exact card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,hzk⟩⟩
  have hsum : (keys.map w).sum≤9 := by
    have hn : keys.Nodup := eraseDups_nodup _
    rw [←List.sum_toFinset w hn]
    have hle : ∑ k∈keys.toFinset,w k ≤ ∑ k∈D.image φ,w k :=
      sum_le_sum_of_subset hkeys
    have he : D.card=∑ k∈D.image φ,w k := card_eq_sum_card_image _ _
    rw [←he] at hle
    exact hle.trans hD
  let A := keys.map (fun k=>(k,w k))
  have hA : A∈allocations keys 9 := allocations_complete keys w 9 hwpos hsum
  have hcost (k : ℕ) (hk : k∈keys) : cost A k=w k := by
    unfold cost A
    rw [List.lookup_graph w hk]
    rfl
  have hkeyPair (a b : ℕ) (ha : a∈R) (hb : b∈R) : dkey cs.length a b∈keys := by
    apply List.mem_toFinset.mp
    rw [keyList_toFinset]
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨List.mem_toFinset.mpr ha,List.mem_toFinset.mpr hb⟩,rfl⟩
  unfold multiplicityOK
  apply List.any_eq_true.mpr
  refine ⟨A,hA,?_⟩
  simp only [Bool.and_eq_true]
  constructor
  · apply List.all_eq_true.mpr
    intro a ha
    have haR : a∈R := List.mem_eraseDups.mp ha
    have hz : 0∈keys := by simpa only [dkey_self] using hkeyPair a a haR haR
    apply decide_eq_true
    rw [hcost 0 hz]
    have hcnt := (List.subperm_iff_count.mp hR) a
    have hmono := lowerCount_mono hcnt
    rw [rows_count F cs] at hmono
    let B := F.filter fun x=>rowCode F cs x=a
    have hsub : shadow B⊆D.filter (fun z=>φ z=0) := by
      intro z hz
      obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hz
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      obtain ⟨hxF,hxe⟩ := mem_filter.mp hx
      obtain ⟨hyF,hye⟩ := mem_filter.mp hy
      have h := rowCode_pair F hF hD cs hc hxF hyF
      change rowCode F cs x=a at hxe
      change rowCode F cs y=a at hye
      rw [hxe,hye,dkey_self] at h
      exact mem_filter.mpr ⟨mem_shadow hxF hyF,h.symm⟩
    exact hmono.trans ((lowerCount_shadow B).trans (card_le_card hsub))
  · apply List.all_eq_true.mpr
    intro a ha
    apply List.all_eq_true.mpr
    intro b hb
    have haR : a∈R := List.mem_eraseDups.mp ha
    have hbR : b∈R := List.mem_eraseDups.mp hb
    split_ifs with he
    · rfl
    · apply decide_eq_true
      rw [hcost _ (hkeyPair a b haR hbR),hcost _ (hkeyPair b a hbR haR)]
      have haC := (List.subperm_iff_count.mp hR) a
      have hbC := (List.subperm_iff_count.mp hR) b
      rw [rows_count F cs] at haC hbC
      apply (Nat.sub_le_sub_right (Nat.add_le_add haC hbC) 1).trans
      apply Erdos539Projection.projected_cross_budget F (rowCode F cs) φ (dkey cs.length)
      · intro x hx y hy
        exact (rowCode_pair F hF hD cs hc hx hy).symm
      · obtain ⟨x,hx,he⟩ := (rows_mem F cs).mp (hR.subset haR)
        exact mem_image.mpr ⟨x,hx,he⟩
      · obtain ⟨y,hy,he⟩ := (rows_mem F cs).mp (hR.subset hbR)
        exact mem_image.mpr ⟨y,hy,he⟩

#print axioms rows_multiplicityOK_partial
end
end Erdos539Twelve
