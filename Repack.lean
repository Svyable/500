/-
Copyright 2026 Sven Hardy Benson.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Ramsey

@[expose] public section

/-!
# Repairing a packing from a common clique

Greedily pack disjoint red tiles in a set where each sufficiently large
subset contains a red tile. If a disjoint red clique sees every packed
vertex in red, it can replace any set of lost vertices up to its size.
There is no restriction on the distribution of the losses among tiles.
-/

open Finset SimpleGraph

namespace Erdos1015

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {t : ℕ}

/-- Greedy packing in one colour with a local threshold. -/
theorem red_greedy {Y : Finset V} {k : ℕ} (ht : 0 < t)
    (h : ∀ U ⊆ Y, k ≤ U.card → ∃ K ⊆ U, G.IsNClique t K) :
    ∃ P : Finset (Finset V), (P : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ K ∈ P, G.IsNClique t K) ∧ P.biUnion id ⊆ Y ∧ (Y \ P.biUnion id).card < k := by
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    by_cases done : Y.card < k
    · exact ⟨∅, by simp, by simp, by simp, by simpa⟩
    obtain ⟨K, hK, hc⟩ := h Y (Subset.refl _) (le_of_not_gt done)
    have hn : K.Nonempty := card_pos.mp (hc.card_eq.symm ▸ ht)
    obtain ⟨P, hd, hp, hs, hh⟩ := ih (Y \ K) (sdiff_ssubset hK hn)
      (fun U hU => h U (hU.trans sdiff_subset))
    have hdis := (subset_sdiff.mp hs).2.symm
    refine ⟨insert K P, ?_, ?_, ?_, ?_⟩
    · rw [coe_insert]
      refine hd.insert fun L hL _ => ?_
      exact hdis.mono_right (fun x hx => mem_biUnion.mpr ⟨L, hL, hx⟩)
    · intro L hL
      rcases mem_insert.mp hL with rfl | hLP
      · exact hc
      · exact hp L hLP
    · rw [biUnion_insert]
      exact union_subset hK (hs.trans sdiff_subset)
    · have hu : K ∪ P.biUnion id ⊆ Y := union_subset hK (hs.trans sdiff_subset)
      rw [biUnion_insert, id_eq, card_sdiff_of_subset hu, card_union_of_disjoint hdis]
      rw [card_sdiff_of_subset hs, card_sdiff_of_subset hK] at hh
      omega

/-- Replace the vertices of L in their respective tiles using fresh
vertices of A. Only the union of the tiles must be joined to A. -/
theorem repack {A L : Finset V} {P : Finset (Finset V)}
    (hA : G.IsClique A) (hd : Disjoint A (P.biUnion id))
    (he : ∀ x ∈ A, ∀ y ∈ P.biUnion id, G.Adj x y)
    (hp : (P : Set (Finset V)).PairwiseDisjoint id)
    (hc : ∀ K ∈ P, G.IsNClique t K) (hL : L ⊆ P.biUnion id) (hl : L.card ≤ A.card) :
    ∃ Q : Finset (Finset V), (Q : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ K ∈ Q, G.IsNClique t K) ∧ Q.biUnion id ⊆ (A ∪ P.biUnion id) \ L ∧
      (Q.biUnion id).card = (P.biUnion id).card := by
  induction P using Finset.induction_on generalizing A L with
  | empty => exact ⟨∅, by simp, by simp, by simp, rfl⟩
  | @insert K P hn ih =>
    rw [biUnion_insert, id_eq] at hd he hL ⊢
    have hk : G.IsNClique t K := hc K (mem_insert_self ..)
    have hKP : Disjoint K (P.biUnion id) := by
      refine disjoint_left.mpr ?_
      intro x hx hy
      obtain ⟨J, hJ, hxJ⟩ := mem_biUnion.mp hy
      have hne : K ≠ J := fun eq => hn (eq.symm ▸ hJ)
      have d : Disjoint K J := hp (mem_insert_self ..) (mem_insert_of_mem hJ) hne
      exact disjoint_left.mp d hx hxJ
    have hAK : Disjoint A K := hd.mono_right subset_union_left
    have hAP : Disjoint A (P.biUnion id) := hd.mono_right subset_union_right
    obtain ⟨W, hw, ew⟩ := exists_subset_card_eq
      ((card_le_card (show K ∩ L ⊆ L from inter_subset_right)).trans hl)
    have hrest : L \ K ⊆ P.biUnion id := by
      intro x hx
      obtain ⟨hxl, hxk⟩ := mem_sdiff.mp hx
      exact (mem_union.mp (hL hxl)).resolve_left hxk
    have hbudget : (L \ K).card ≤ (A \ W).card := by
      rw [card_sdiff_of_subset hw, ew, card_sdiff]
      exact Nat.sub_le_sub_right hl _
    have hpair : (P : Set (Finset V)).PairwiseDisjoint id := by
      intro I hI J hJ hne
      exact hp (mem_insert_of_mem hI) (mem_insert_of_mem hJ) hne
    obtain ⟨Q, hQ, hq, hsub, hcard⟩ :=
      ih (A := A \ W) (L := L \ K) (hA.subset (coe_subset.mpr sdiff_subset))
        (hAP.mono_left sdiff_subset)
        (fun x hx y hy => he x (mem_sdiff.mp hx).1 y (mem_union_right _ hy))
        hpair (fun J hJ => hc J (mem_insert_of_mem hJ)) hrest hbudget
    let T := W ∪ (K \ L)
    have hsize : T.card = K.card := by
      have hdis : Disjoint W (K \ L) := hAK.mono hw sdiff_subset
      unfold T
      rw [card_union_of_disjoint hdis, ew, add_comm]
      exact card_sdiff_add_card_inter K L
    have ht : G.IsNClique t T := by
      refine ⟨?_, hsize.trans hk.card_eq⟩
      intro x hx y hy hxy
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
      · exact hA (hw hx) (hw hy) hxy
      · exact he x (hw hx) y (mem_union_left _ (mem_sdiff.mp hy).1)
      · exact (he y (hw hy) x (mem_union_left _ (mem_sdiff.mp hx).1)).symm
      · exact hk.isClique (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 hxy
    have hdis : Disjoint T (Q.biUnion id) := by
      refine disjoint_left.mpr ?_
      intro x hx hy
      rcases mem_union.mp (mem_sdiff.mp (hsub hy)).1 with ha | hb
      · obtain ⟨ha', hw'⟩ := mem_sdiff.mp ha
        rcases mem_union.mp hx with hx | hx
        · exact hw' hx
        · exact disjoint_left.mp hAK ha' (mem_sdiff.mp hx).1
      · rcases mem_union.mp hx with hx | hx
        · exact disjoint_left.mp hAP (hw hx) hb
        · exact disjoint_left.mp hKP (mem_sdiff.mp hx).1 hb
    refine ⟨insert T Q, ?_, ?_, ?_, ?_⟩
    · rw [coe_insert]
      refine hQ.insert fun J hJ _ => ?_
      exact hdis.mono_right (fun x hx => mem_biUnion.mpr ⟨J, hJ, hx⟩)
    · intro J hJ
      rcases mem_insert.mp hJ with rfl | hJ
      · exact ht
      · exact hq J hJ
    · rw [biUnion_insert, id_eq]
      intro x hx
      rcases mem_union.mp hx with hx | hx
      · rcases mem_union.mp hx with hx | hx
        · exact mem_sdiff.mpr ⟨mem_union_left _ (hw hx), fun hxL =>
            disjoint_left.mp hd (hw hx) (hL hxL)⟩
        · exact mem_sdiff.mpr ⟨mem_union_right _ (mem_union_left _ (mem_sdiff.mp hx).1),
            (mem_sdiff.mp hx).2⟩
      · obtain ⟨ha, hn'⟩ := mem_sdiff.mp (hsub hx)
        rcases mem_union.mp ha with ha | hb
        · have hxA := (mem_sdiff.mp ha).1
          exact mem_sdiff.mpr ⟨mem_union_left _ hxA, fun hxL =>
            disjoint_left.mp hd hxA (hL hxL)⟩
        · exact mem_sdiff.mpr ⟨mem_union_right _ (mem_union_right _ hb), fun hxL =>
            hn' (mem_sdiff.mpr ⟨hxL, fun hxK => disjoint_left.mp hKP hxK hb⟩)⟩
    · rw [biUnion_insert, id_eq, card_union_of_disjoint hdis, hsize, hcard,
        card_union_of_disjoint hKP]

end Erdos1015

#print axioms Erdos1015.red_greedy
#print axioms Erdos1015.repack
