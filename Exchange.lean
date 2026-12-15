/-
Copyright 2026 Sven Hardy Benson.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Swap

@[expose] public section

/-!
# A dichotomy for swapping endpoints

An edge of the auxiliary graph certifies a private set of t−1 vertices
that makes a tile with either endpoint, even after deletions. An independent
triple gives a large set avoiding a tile in one of the original colours.
-/

namespace Erdos1015

open SimpleGraph Finset

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {t L M : ℕ}
  {S U : Finset V}

def swaps (G : SimpleGraph V) (t M : ℕ) (S : Finset V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∀ Z : Finset V, Z.card ≤ M →
    ∃ F ⊆ S, Disjoint F Z ∧ F.card = t-1 ∧
      Tiles G t (insert u F) ∧ Tiles G t (insert v F)
  symm := by
    constructor
    rintro u v ⟨hne, h⟩
    refine ⟨hne.symm, fun Z hz => ?_⟩
    obtain ⟨F,hF,hd,hc,h₁,h₂⟩ := h Z hz
    exact ⟨F,hF,hd,hc,h₂,h₁⟩
  loopless := by
    constructor
    exact fun _ h => h.1 rfl

/-- Two consecutive swaps produce one exchange with at most 2t−1 helpers. -/
theorem linked_of_swaps [DecidableRel (swaps G t M S).Adj]
    (ht : 3 ≤ t) (hl : L + t + 3 ≤ M)
    (h : ∀ u ∈ U, ∀ v ∈ U, u ≠ v →
      M ≤ (S.filter fun z => (swaps G t M S).Adj u z ∧ (swaps G t M S).Adj v z).card) :
    Linked G t L U S := by
  intro u hU v hV hne Z hz
  let W := insert u (insert v Z)
  have hw : W.card ≤ L + 2 :=
    (card_insert_le ..).trans (by have := card_insert_le v Z; omega)
  obtain ⟨z, hz', hzw⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_lt_of_le (show W.card < M by omega) (h u hU v hV hne))
  obtain ⟨hzS, hu', hv'⟩ := mem_filter.mp hz'
  have hw' := card_insert_le z W
  obtain ⟨A,ha,hda,ea,hua,hza⟩ := hu'.2 (insert z W) (by omega)
  have hw'' := card_union_le (insert z W) A
  obtain ⟨B,hb,hdb,eb,hvb,hzb⟩ := hv'.2 (insert z W ∪ A) (by omega)
  have hs : Z ⊆ W := fun _ h' => mem_insert_of_mem (mem_insert_of_mem h')
  have hA : Disjoint A W := hda.mono_right (subset_insert ..)
  have hB : Disjoint B W := hdb.mono_right ((subset_insert ..).trans subset_union_left)
  have hzZ : z ∉ Z := fun hx => hzw (hs hx)
  refine ⟨insert z (A ∪ B), insert_subset hzS (union_subset ha hb),
    disjoint_left.mpr ?_, ?_, ?_, ?_⟩
  · intro x hx hxZ
    rcases mem_insert.mp hx with rfl | hx
    · exact hzZ hxZ
    rcases mem_union.mp hx with hy | hy
    · exact disjoint_left.mp hA hy (hs hxZ)
    exact disjoint_left.mp hB hy (hs hxZ)
  · have := card_insert_le z (A ∪ B)
    have := card_union_le A B
    omega
  · have hd : Disjoint (insert u A) (insert z B) := by
      refine disjoint_left.mpr ?_
      intro x hx hy
      rcases mem_insert.mp hx with rfl | hx
      · rcases mem_insert.mp hy with e | hy
        · exact hu'.1 e
        exact disjoint_left.mp hB hy (mem_insert_self ..)
      rcases mem_insert.mp hy with rfl | hy
      · exact disjoint_left.mp hda hx (mem_insert_self ..)
      exact disjoint_left.mp hdb hy (mem_union_right _ hx)
    rw [show insert u (insert z (A ∪ B)) = insert u A ∪ insert z B by
      ext x; simp only [mem_insert, mem_union]; tauto]
    exact hua.union hzb hd
  · have hd : Disjoint (insert z A) (insert v B) := by
      refine disjoint_left.mpr ?_
      intro x hx hy
      rcases mem_insert.mp hy with rfl | hy
      · rcases mem_insert.mp hx with e | hx
        · exact hv'.1 e
        exact disjoint_left.mp hA hx (mem_insert_of_mem (mem_insert_self ..))
      rcases mem_insert.mp hx with rfl | hx
      · exact disjoint_left.mp hdb hy (mem_union_left _ (mem_insert_self ..))
      exact disjoint_left.mp hdb hy (mem_union_right _ hx)
    rw [show insert v (insert z (A ∪ B)) = insert z A ∪ insert v B by
      ext x; simp only [mem_insert, mem_union]; tauto]
    exact hza.union hvb hd

/-- A common neighbourhood supporting no swap has a large tile-free part. -/
private theorem free_pair {u v : V} (ht : 3 ≤ t)
    (hne : u ≠ v) (hn : ¬ (swaps G t M S).Adj u v) (H : SimpleGraph V)
    (hcol : H = G ∨ H = Gᶜ) (B : Finset V) (hs : B ⊆ S)
    (h : ∀ x ∈ B, H.Adj u x ∧ H.Adj v x) :
    ∃ T ⊆ B, B.card ≤ T.card + M ∧ ¬ ∃ K ⊆ T, H.IsNClique t K := by
  classical
  by_contra! hbad
  apply hn
  refine ⟨hne, fun Z hz => ?_⟩
  have he := card_sdiff_add_card_inter B Z
  have hi := card_le_card (show B ∩ Z ⊆ Z from inter_subset_right)
  obtain ⟨K, hk, hc⟩ := hbad (B \ Z) sdiff_subset (by omega)
  obtain ⟨F, hf, hsize⟩ := exists_subset_card_eq
    (show t-1 ≤ K.card by rw [hc.card_eq]; omega)
  have hfb := hf.trans hk
  obtain ⟨hb, hd⟩ := subset_sdiff.mp hfb
  have tile (y : V) (hy : ∀ x ∈ B, H.Adj y x) : Tiles G t (insert y F) := by
    have hnF : y ∉ F := fun e => (hy y (hb e)).ne rfl
    have hx : H.IsNClique t (insert y F) := by
      refine ⟨?_, by rw [card_insert_of_notMem hnF, hsize]; omega⟩
      rw [coe_insert]
      exact (hc.isClique.subset (coe_subset.mpr hf)).insert fun x hx _ => hy x (hb hx)
    apply Tiles.single
    rcases hcol with rfl | rfl
    · exact Or.inl hx
    exact Or.inr hx
  exact ⟨F,hb.trans hs,hd,hsize,tile u (fun x hx => (h x hx).1),
    tile v (fun x hx => (h x hx).2)⟩

theorem free_triple (ht : 3 ≤ t) {N : ℕ} (hs : 6 * (N + M) + 3 ≤ S.card)
    (h : ∃ K ⊆ S, (swaps G t M S)ᶜ.IsNClique 3 K) :
    ∃ T ⊆ S, N ≤ T.card ∧
      ((¬ ∃ K ⊆ T, G.IsNClique t K) ∨ (¬ ∃ K ⊆ T, Gᶜ.IsNClique t K)) := by
  classical
  obtain ⟨K, hk, hc⟩ := h
  obtain ⟨a, b, c, hab, hac, hbc, he⟩ := card_eq_three.mp hc.card_eq
  subst K
  let Y := S \ {a,b,c}
  have hyS : Y ⊆ S := sdiff_subset
  have hcard : 6 * (N + M) ≤ Y.card := by
    have h1 := card_sdiff_add_card_eq_card hk
    have h2 := hc.card_eq
    unfold Y
    omega
  let B (H : SimpleGraph V) (x y : V) := Y.filter fun z => H.Adj x z ∧ H.Adj y z
  by_contra! hbad
  have small (H : SimpleGraph V) (hcol : H = G ∨ H = Gᶜ)
      (x : V) (hx : x ∈ ({a,b,c} : Finset V)) (y : V) (hy : y ∈ ({a,b,c} : Finset V))
      (hne : x ≠ y) : (B H x y).card < N + M := by
    have hn := ((swaps G t M S).compl_adj x y).mp (hc.isClique hx hy hne)
    have hsub : B H x y ⊆ S := (filter_subset _ _).trans hyS
    obtain ⟨T,hT,hsize,hfree⟩ := free_pair ht hne hn.2 H hcol (B H x y) hsub
      (fun _ h' => (mem_filter.mp h').2)
    by_contra! hb
    obtain ⟨hr,hl⟩ := hbad T (hT.trans hsub) (by omega)
    rcases hcol with rfl | rfl
    · exact hfree hr
    exact hfree hl
  have three (H : SimpleGraph V) (hcol : H = G ∨ H = Gᶜ) :
      (B H a b ∪ B H a c ∪ B H b c).card < 3 * (N + M) := by
    have h1 := small H hcol a (by simp) b (by simp) hab
    have h2 := small H hcol a (by simp) c (by simp) hac
    have h3 := small H hcol b (by simp) c (by simp) hbc
    have := card_union_le (B H a b) (B H a c)
    have := card_union_le (B H a b ∪ B H a c) (B H b c)
    omega
  let P (H : SimpleGraph V) := B H a b ∪ B H a c ∪ B H b c
  have cover : Y ⊆ P G ∪ P Gᶜ := by
    intro z hz
    have ⟨ha,hb,hc'⟩ : a ≠ z ∧ b ≠ z ∧ c ≠ z := by
      have hn := (mem_sdiff.mp hz).2
      simp only [mem_insert,mem_singleton] at hn
      grind
    simp only [P, B, mem_union, mem_filter, hz, true_and, compl_adj]
    tauto
  have h1 : (P G).card < 3*(N+M) := three G (Or.inl rfl)
  have h2 : (P Gᶜ).card < 3*(N+M) := three Gᶜ (Or.inr rfl)
  have := (card_le_card cover).trans (card_union_le ..)
  omega

end Erdos1015

#print axioms Erdos1015.linked_of_swaps
#print axioms Erdos1015.free_triple
