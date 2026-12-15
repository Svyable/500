import Common
import Exchange

/-!
# Finding many interchangeable vertices

Look for a set of pairs with many common neighbours in the graph of
swaps. An independent triple lets us work on a large set avoiding one
colour and pass to common neighbours in the other colour there.
-/

open Finset SimpleGraph

namespace Erdos1015

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {t L M : ℕ} {S U : Finset V}

private theorem linked_mono (G : SimpleGraph V) [DecidableRel G.Adj]
    {T : Finset V} (ht : 3 ≤ t) (hs : T ⊆ S)
    (hf : ¬ ∃ K ⊆ T, Gᶜ.IsNClique t K) (hl : L + 2^(t+t) ≤ M)
    (h : ∀ u ∈ U, ∀ v ∈ U, u ≠ v →
      M ≤ (T.filter fun z => G.Adj u z ∧ G.Adj v z).card) :
    Linked G t L U S := by
  intro u hu v hv hne Z hz
  let B := T.filter fun z => G.Adj u z ∧ G.Adj v z
  have hb : M ≤ B.card := h u hu v hv hne
  have he := card_sdiff_add_card_inter B Z
  have hi := card_le_card (show B ∩ Z ⊆ Z from inter_subset_right)
  have hB : B ⊆ T := filter_subset _ _
  rcases ramsey G (B \ Z) t t ((ramsey_le t t).trans (by omega)) with
    ⟨K, hK, hc⟩ | ⟨K, hK, hc⟩
  · obtain ⟨F, hF, heq⟩ := exists_subset_card_eq
      (show t-1 ≤ K.card by rw [hc.card_eq]; omega)
    obtain ⟨hfb, hd⟩ := subset_sdiff.mp (hF.trans hK)
    have tile (x : V) (hx : ∀ y ∈ F, G.Adj x y) : Tiles G t (insert x F) := by
      have hne' : x ∉ F := fun h' => (hx x h').ne rfl
      refine Tiles.single (Or.inl ⟨?_, by rw [card_insert_of_notMem hne',heq]; omega⟩)
      rw [coe_insert]
      exact (hc.isClique.subset (coe_subset.mpr hF)).insert fun y hy _ => hx y hy
    exact ⟨F,hfb.trans (hB.trans hs),hd,by omega,
      tile u (fun _ hy => (mem_filter.mp (hfb hy)).2.1),
      tile v (fun _ hy => (mem_filter.mp (hfb hy)).2.2)⟩
  exact (hf ⟨K, hK.trans (sdiff_subset.trans hB),hc⟩).elim

private theorem linked_flip (h : Linked Gᶜ t L U S) : Linked G t L U S := by
  have flip {K : Finset V} (hk : Tiles Gᶜ t K) : Tiles G t K := by
    obtain ⟨P,hp,hc,hk⟩ := hk
    rw [compl_compl] at hc
    exact ⟨P,hp,fun I hI => (hc I hI).symm,hk⟩
  intro u hu v hv hne Z hz
  obtain ⟨F,hF,hd,he,h₁,h₂⟩ := h u hu v hv hne Z hz
  exact ⟨F,hF,hd,he,flip h₁,flip h₂⟩

/-- The cost of finding a linked set is linear in M. -/
theorem linked_exists (G : SimpleGraph V) (ht : 3 ≤ t)
    (hl : L + 2^(t+t) + t + 3 ≤ M)
    (hs : 6 * (2^t * M) + 3 ≤ S.card) :
    ∃ U ⊆ S, M ≤ U.card ∧ Linked G t L U S := by
  classical
  have hd : 0 < (2 : ℕ)^(t+t) := Nat.pow_pos (by decide)
  have hm : 1 ≤ M := by omega
  have hpow : 8 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0 < 2) ht
  have he : (2^t - 1) * M + M = 2^t * M := by
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega))]
  by_cases h : ∃ K ⊆ S, (swaps G t M S)ᶜ.IsNClique 3 K
  · obtain ⟨T,hT,hts,hn⟩ := free_triple (N := (2^t-1) * M) ht (by rw [he]; exact hs) h
    rcases hn with hred | hblue
    · have hf : ¬ ∃ K ⊆ T, Gᶜᶜ.IsNClique t K := by rwa [compl_compl]
      obtain ⟨U,hu,hsize,hc⟩ := common Gᶜ T (by omega : 1 ≤ t) hm hts hf
      exact ⟨U,hu.trans hT,hsize,linked_flip (linked_mono Gᶜ ht hT hf (by omega) hc)⟩
    obtain ⟨U,hu,hsize,hc⟩ := common G T (by omega : 1 ≤ t) hm hts hblue
    exact ⟨U,hu.trans hT,hsize,linked_mono G ht hT hblue (by omega) hc⟩
  have hsize : (2^3-1)*M ≤ S.card := by
    have := Nat.mul_le_mul_right M hpow
    omega
  obtain ⟨U,hu,hu',hc⟩ := common (swaps G t M S) S (by decide : 1 ≤ 3) hm hsize h
  exact ⟨U,hu,hu',linked_of_swaps ht (by omega) hc⟩

end Erdos1015

#print axioms Erdos1015.linked_exists
