/-
Copyright 2026 Sven Hardy Benson.
SPDX-License-Identifier: Apache-2.0
-/
module

public import AnyCross
public import Book
public import Repack

@[expose] public section

/-!
# Monochromatic clique packing above an exponential threshold

Use disjoint books whose pages can be repaired simultaneously by their spine.
The colour of the crossing tile is independent of the colour of the book.
-/

open Finset SimpleGraph

namespace Erdos1015

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {t : ℕ} {S : Finset V}

def bookCost (t : ℕ) := t - 1 + t * wingCount t

/-- Only the outside crossing condition is needed for repairing a packing.
This allows a smaller reserve in colourings that avoid small cliques. -/
theorem flexible_of_pages (ht : 3 ≤ t) {A : Finset V} {P : Finset (Finset V)}
    (hc : G.IsNClique (t-1) A) (hd : Disjoint A (P.biUnion id))
    (he : ∀ x ∈ A, ∀ y ∈ P.biUnion id, G.Adj x y)
    (hp : (P : Set (Finset V)).PairwiseDisjoint id)
    (htP : ∀ K ∈ P, G.IsNClique t K)
    (cross : ∀ {X : Finset V}, classicalRamsey t (t-1) ≤ X.card →
      Disjoint X (P.biUnion id) →
      ∃ K ⊆ P.biUnion id ∪ X, (G.IsNClique t K ∨ Gᶜ.IsNClique t K) ∧
        (K ∩ P.biUnion id).card ≤ t-1) :
    Flexible G t (A ∪ P.biUnion id) := by
  let B := P.biUnion id
  have hdB : Disjoint A B := hd
  have hcard : (A ∪ B).card = t - 1 + B.card := by
    rw [card_union_of_disjoint hdB, hc.card_eq]

  intro T hT
  let X := T \ (A ∪ B)
  have hpart : X.card + (A ∪ B).card = T.card := card_sdiff_add_card_eq_card hT
  change ∃ Q : Finset (Finset V), _ ∧ _ ∧ _ ∧
    T.card - (Q.biUnion id).card < max _ X.card
  by_cases few : X.card < classicalRamsey t (t - 1)
  · refine ⟨P, hp, fun K hK => Or.inl (htP K hK), subset_union_right.trans hT, ?_⟩
    change T.card - B.card < _
    omega
  have hdX : Disjoint X (A ∪ B) := sdiff_disjoint
  obtain ⟨K, hK, hk, hcost⟩ := cross
    (le_of_not_gt few) (hdX.mono_right subset_union_right)
  obtain ⟨Q, hQ, hq, hqs, heq⟩ := repack hc.isClique hdB
    he hp htP
    (show K ∩ B ⊆ B from inter_subset_right) (by rwa [hc.card_eq])
  have hdis : Disjoint K (Q.biUnion id) := by
    refine disjoint_left.mpr ?_
    intro x hx hxQ
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp (hqs hxQ)
    rcases mem_union.mp (hK hx) with h₃ | h₃
    · exact h₂ (mem_inter.mpr ⟨hx, h₃⟩)
    exact disjoint_left.mp hdX h₃ h₁
  refine ⟨insert K Q, ?_, ?_, ?_, ?_⟩
  · rw [coe_insert]
    refine hQ.insert fun L hL _ => ?_
    exact hdis.mono_right (fun x hx => mem_biUnion.mpr ⟨L, hL, hx⟩)
  · intro L hL
    rcases mem_insert.mp hL with rfl | hL
    · exact hk
    exact Or.inl (hq L hL)
  · rw [biUnion_insert, id_eq]
    exact union_subset (hK.trans (union_subset (subset_union_right.trans hT) sdiff_subset))
      (hqs.trans (sdiff_subset.trans hT))
  rw [biUnion_insert, id_eq, card_union_of_disjoint hdis, heq,
    hk.elim (fun h => h.card_eq) (fun h => h.card_eq)]
  change T.card - (t + B.card) < _
  omega

theorem flexible_of_book (ht : 3 ≤ t) (h : PackedBook G t S) :
    ∃ C ⊆ S, C.card = bookCost t ∧ Flexible G t C := by
  obtain ⟨A, hA, B, hY, hc, hd, he, hy, P, hp, htP, rfl⟩ := h
  refine ⟨A ∪ P.biUnion id, union_subset hA hY, ?_,
    flexible_of_pages ht hc hd he hp htP (fun {_} => any_cross ht ?_)⟩
  · rw [card_union_of_disjoint hd, hc.card_eq, hy, bookCost]
  rw [hy, wingCount, pow_two, mul_assoc]

theorem flexible_exists (G : SimpleGraph V) (ht : 3 ≤ t)
    (hs : bookBound t ≤ S.card) :
    ∃ C ⊆ S, C.card = bookCost t ∧ Flexible G t C := by
  rcases book_packed G ht S hs with h | h
  · obtain ⟨C, hC, hsize, hf⟩ := flexible_of_book ht h
    exact ⟨C, hC, hsize, hf⟩
  obtain ⟨C, hC, hsize, hf⟩ := flexible_of_book ht h
  refine ⟨C, hC, hsize, ?_⟩
  intro T hT
  obtain ⟨P, hp, hq, hsub, hbound⟩ := hf T hT
  rw [compl_compl] at hq
  exact ⟨P, hp, fun K hK => (hq K hK).symm, hsub, hbound⟩

/-- Each returned block removes at least one unit from the excess over
the target. The parameter m counts blocks, not vertices. -/
theorem pack_flexible (G : SimpleGraph V) (ht : 3 ≤ t) (bound cost : ℕ)
    (produce : ∀ T : Finset V, bound ≤ T.card →
      ∃ C ⊆ T, C.card ≤ cost ∧ Flexible G t C)
    (m : ℕ) (S : Finset V) (hs : bound + m * cost ≤ S.card) :
    ∃ P : Finset (Finset V), (P : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ K ∈ P, G.IsNClique t K ∨ Gᶜ.IsNClique t K) ∧ P.biUnion id ⊆ S ∧
      S.card - (P.biUnion id).card <
        max (classicalRamsey t (t - 1)) (classicalRamsey t t - m) - 1 + t := by
  induction m generalizing S with
  | zero => exact pack_greedy G ht S
  | succ m ih =>
    rw [Nat.succ_mul] at hs
    obtain ⟨A, hA, ha, hf⟩ := produce S (by omega)
    have hpart := card_sdiff_add_card_eq_card hA
    obtain ⟨P, hP, hp, hps, small⟩ := ih (S \ A) (by omega)
    obtain ⟨hPsub, hPdis⟩ := subset_sdiff.mp hps
    have hleft : A ⊆ S \ P.biUnion id := subset_sdiff.mpr ⟨hA, hPdis.symm⟩
    obtain ⟨Q, hQ, hq, hqs, shrinks⟩ :=
      hf _ hleft
    obtain ⟨hQsub, hQdis⟩ := subset_sdiff.mp hqs
    refine ⟨P ∪ Q, ?_, ?_, ?_, ?_⟩
    · rw [coe_union]
      refine hP.union hQ fun K hK L hL _ => ?_
      exact hQdis.symm.mono (fun x hx => mem_biUnion.mpr ⟨K, hK, hx⟩)
        (fun x hx => mem_biUnion.mpr ⟨L, hL, hx⟩)
    · intro K hK
      exact (mem_union.mp hK).elim (hp K) (hq K)
    · rw [union_biUnion]
      exact union_subset hPsub hQsub
    · rw [union_biUnion, card_union_of_disjoint hQdis.symm]
      rw [card_sdiff_of_subset hleft, card_sdiff_of_subset hPsub] at shrinks
      have := ramsey_pos t (t - 1) (by omega) (by omega)
      omega

theorem pack_books (G : SimpleGraph V) (ht : 3 ≤ t)
    (m : ℕ) (S : Finset V) (hs : bookBound t + m * bookCost t ≤ S.card) :
    ∃ P : Finset (Finset V), (P : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ K ∈ P, G.IsNClique t K ∨ Gᶜ.IsNClique t K) ∧ P.biUnion id ⊆ S ∧
      S.card - (P.biUnion id).card <
        max (classicalRamsey t (t - 1)) (classicalRamsey t t - m) - 1 + t := by
  apply pack_flexible G ht (bookBound t) (bookCost t) _ m S hs
  intro T hT
  obtain ⟨C,hC,hsize,hf⟩ := flexible_exists G ht hT
  exact ⟨C,hC,hsize.le,hf⟩

theorem erdos_1015_books {n : ℕ} (ht : 3 ≤ t)
    (h₁ : classicalRamsey t (t - 1) - 1 ≤ n)
    (h₂ : bookBound t + (classicalRamsey t t - classicalRamsey t (t - 1)) * bookCost t ≤ n) :
    f t n = erdos_1015.answer t n := by
  have h : CanLeave t n (erdos_1015.answer t n) := by
    intro G
    obtain ⟨P, hp, hp', hs, hh⟩ := pack_books G ht
      (classicalRamsey t t - classicalRamsey t (t - 1)) univ (by simpa using h₂)
    have hx := card_le_card hs
    rw [card_univ, Fintype.card_fin] at hh hx
    refine ⟨P, hp, hp', round_bound hx ?_ ?_⟩
    · rw [packed_card hp hp']
      exact dvd_mul_left ..
    · omega
  exact le_antisymm (Nat.sInf_le (s := {b | CanLeave t n b}) h)
    (lower ht h₁ (Nat.sInf_mem (s := {b | CanLeave t n b}) ⟨_, h⟩))

end Erdos1015

#print axioms Erdos1015.flexible_of_book
#print axioms Erdos1015.flexible_exists
#print axioms Erdos1015.pack_books
#print axioms Erdos1015.erdos_1015_books
