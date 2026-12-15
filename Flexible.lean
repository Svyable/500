/-
Copyright 2026 Sven Hardy Benson.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Upper

@[expose] public section

/-!
# Flexible reserves for monochromatic clique packing

A monochromatic clique of order t − 1 repairs any t − 1 holes in a
packing of tiles of its own colour in its common neighbourhood. The
crossing tile may therefore use vertices of different packed cliques.
-/

open Finset SimpleGraph

namespace Erdos1015

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {t k : ℕ}
  {S B X C : Finset V}

/-- The packed part B forces a tile spending at most t − 1 of its vertices. -/
theorem rich_cross (ht : 3 ≤ t) (hb : (t - 1) * k < B.card)
    (hr : ∀ U ⊆ B, k ≤ U.card → ∃ L ⊆ U, G.IsNClique t L)
    (hx : classicalRamsey t (t - 1) ≤ X.card) (hd : Disjoint X B) :
    ∃ K ⊆ B ∪ X, (G.IsNClique t K ∨ Gᶜ.IsNClique t K) ∧
      (K ∩ B).card ≤ t - 1 := by
  classical
  suffices ∃ K ⊆ B ∪ X, (G.IsNClique t K ∨ Gᶜ.IsNClique t K) ∧
      ∃ x ∈ X, x ∈ K by
    obtain ⟨K, hK, hc, x, hX, hmem⟩ := this
    have he := card_erase_of_mem hmem
    have htK := hc.elim (fun h => h.card_eq) (fun h => h.card_eq)
    refine ⟨K, hK, hc, ?_⟩
    rw [← htK, ← he]
    apply card_le_card
    intro y hy
    obtain ⟨hyK, hyB⟩ := mem_inter.mp hy
    exact mem_erase.mpr ⟨fun e => disjoint_left.mp hd hX (e ▸ hyB), hyK⟩
  let N (x : V) := B.filter (G.Adj x)
  by_cases many : ∃ x ∈ X, k ≤ (N x).card
  · obtain ⟨x, hxX, hn⟩ := many
    obtain ⟨L, hL, hl⟩ := hr (N x) (filter_subset _ _) hn
    obtain ⟨W, hw, he⟩ := exists_subset_card_eq
      (show t - 1 ≤ L.card by rw [hl.card_eq]; omega)
    have hwB : W ⊆ B := hw.trans (hL.trans (filter_subset _ _))
    have hnW : x ∉ W := fun h => disjoint_left.mp hd hxX (hwB h)
    refine ⟨insert x W, insert_subset (mem_union_right _ hxX) (hwB.trans subset_union_left),
      Or.inl ⟨?_, ?_⟩, x, hxX, mem_insert_self ..⟩
    · rw [coe_insert]
      exact (hl.isClique.subset (coe_subset.mpr hw)).insert
        fun y hy _ => (mem_filter.mp (hL (hw hy))).2
    rw [card_insert_of_notMem hnW, he]
    omega
  rcases ramsey G X t (t - 1) hx with ⟨K, hK, hk⟩ | ⟨L, hL, hl⟩
  · obtain ⟨x, hxK⟩ := card_pos.mp (show 0 < K.card by rw [hk.card_eq]; omega)
    exact ⟨K, hK.trans subset_union_right, Or.inl hk, x, hK hxK, hxK⟩
  have hsmall : (L.biUnion N).card < B.card := by
    calc
      _ ≤ ∑ x ∈ L, (N x).card := card_biUnion_le
      _ ≤ ∑ _x ∈ L, k := sum_le_sum fun x h =>
        (lt_of_not_ge fun h' => many ⟨x, hL h, h'⟩).le
      _ = (t - 1) * k := by rw [sum_const, smul_eq_mul, hl.card_eq]
      _ < _ := hb
  obtain ⟨y, hy, hyN⟩ := exists_mem_notMem_of_card_lt_card hsmall
  have hyL : y ∉ L := fun h => disjoint_left.mp hd (hL h) hy
  obtain ⟨x, hxL⟩ := card_pos.mp (show 0 < L.card by rw [hl.card_eq]; omega)
  refine ⟨insert y L, insert_subset (mem_union_left _ hy) (hL.trans subset_union_right),
    Or.inr ⟨?_, ?_⟩, x, hL hxL, mem_insert_of_mem hxL⟩
  · rw [coe_insert]
    refine hl.isClique.insert fun z hz hyz => ?_
    exact (G.compl_adj y z).mpr ⟨hyz, fun hadj =>
      hyN (mem_biUnion.mpr ⟨z, hz, mem_filter.mpr ⟨hy, hadj.symm⟩⟩)⟩
  rw [card_insert_of_notMem hyL, hl.card_eq]
  omega

/-- A fixed reserve works for every outside remainder. -/
def Flexible (G : SimpleGraph V) (t : ℕ) (C : Finset V) : Prop :=
  ∀ S : Finset V, C ⊆ S →
    ∃ P : Finset (Finset V), (P : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ K ∈ P, G.IsNClique t K ∨ Gᶜ.IsNClique t K) ∧ P.biUnion id ⊆ S ∧
      S.card - (P.biUnion id).card <
        max (classicalRamsey t (t - 1) - 1 + t) (S \ C).card

end Erdos1015

#print axioms Erdos1015.rich_cross
