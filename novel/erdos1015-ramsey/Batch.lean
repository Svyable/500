import Routed
import AnyCross

/-!
# Simultaneous exchanges

Reserve one disjoint set per marked vertex. If a marked vertex is taken
by a crossing tile, give its set one of the requested replacements. Each
replacement can be assigned to any lost mark.
-/

open Finset SimpleGraph

namespace Erdos1015

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {t L : ℕ} {A S U : Finset V}

/-- The same reserve works for every equal-sized choice of losses and
replacements, including the empty choice. -/
theorem batch
    (ht : 3 ≤ t) (link : Linked G t L U S) (hu : U ⊆ S) (hA : A ⊆ U)
    (ha : A.card = t - 1) (m : ℕ) (hl : A.card + m * (2*t+1)^2 ≤ L)
    (hs : A.card + m * (2*t+1)^2 + 2^(t+t) * (t+1) ≤ U.card) :
    ∃ B ⊆ S, ∃ C ⊆ S, B ⊆ C ∧ B.card = m ∧ Disjoint C A ∧ C.card ≤ m * (2*t+1)^2 ∧
      ∀ F ⊆ B, ∀ J ⊆ A, J.card = F.card → Tiles G t ((C \ F) ∪ J) := by
  induction m with
  | zero =>
    refine ⟨∅, empty_subset _, ∅, empty_subset _, empty_subset _, rfl, by simp, by simp, ?_⟩
    intro F hF J _ hJ
    have hf : F = ∅ := subset_empty.mp hF
    have hj : J = ∅ := card_eq_zero.mp (by rw [hJ, hf, card_empty])
    rw [hj, empty_sdiff, union_empty]
    exact Tiles.empty
  | succ m ih =>
    rw [Nat.succ_mul] at hl hs
    obtain ⟨B,hB,C,hC,hBC,hb,hd,hc,pack⟩ := ih (by omega) (by omega)
    have hz := card_union_of_disjoint hd.symm
    obtain ⟨b, hbu, W, hW, hdw, hbw, hw, tile⟩ :=
      routed_gadget ht link hu hA ha (show A ⊆ A ∪ C from subset_union_left)
        (by omega) (by omega)
    have hdC : Disjoint (insert b W) C := hdw.mono_right subset_union_right
    have hdA : Disjoint (insert b W) A := hdw.mono_right subset_union_left
    have hbc : b ∉ C := disjoint_left.mp hdC (mem_insert_self ..)
    have hbb : b ∉ B := fun h => hbc (hBC h)
    refine ⟨insert b B, insert_subset (hu hbu) hB, insert b W ∪ C,
      union_subset (insert_subset (hu hbu) hW) hC, ?_, ?_, disjoint_union_left.mpr ⟨hdA,hd⟩, ?_, ?_⟩
    · exact insert_subset (mem_union_left _ (mem_insert_self ..)) (hBC.trans subset_union_right)
    · rw [card_insert_of_notMem hbb, hb]
    · rw [card_union_of_disjoint hdC, card_insert_of_notMem hbw, Nat.succ_mul]
      omega
    intro F hF J hJ heq
    have hF' : F.erase b ⊆ B := by
      intro y hy
      exact (mem_insert.mp (hF (mem_erase.mp hy).2)).resolve_left (mem_erase.mp hy).1
    have hWF : Disjoint W F := by
      refine disjoint_left.mpr fun y hy hyF => ?_
      rcases mem_insert.mp (hF hyF) with rfl | hyB
      · exact hbw hy
      exact disjoint_left.mp hdC (mem_insert_of_mem hy) (hBC hyB)
    by_cases h : b ∈ F
    · obtain ⟨x, hx⟩ := card_pos.mp (show 0 < J.card by rw [heq]; exact card_pos.mpr ⟨b,h⟩)
      have old := pack _ hF' _ ((erase_subset x J).trans hJ)
        (by rw [card_erase_of_mem hx,card_erase_of_mem h,heq])
      have new := tile x (mem_insert_of_mem (hJ hx))
      have dis : Disjoint (insert x W) ((C \ F.erase b) ∪ J.erase x) := by
        rw [disjoint_insert_left, disjoint_union_right]
        refine ⟨?_, (hdC.mono_left (subset_insert ..)).mono_right sdiff_subset,
          (hdA.mono_left (subset_insert ..)).mono_right ((erase_subset _ _).trans hJ)⟩
        intro hmem
        rcases mem_union.mp hmem with hy | hy
        · exact disjoint_left.mp hd (mem_sdiff.mp hy).1 (hJ hx)
        exact (mem_erase.mp hy).1 rfl
      have diff : C \ F = C \ F.erase b := by
        ext z
        by_cases hz : z = b
        · subst z
          simp [hbc]
        simp [hz]
      rw [union_sdiff_distrib, insert_sdiff_of_mem _ h, sdiff_eq_self_of_disjoint hWF,
        diff, union_assoc, ← insert_erase hx, union_insert, union_insert, ← insert_union]
      exact new.union old dis
    · have hfB : F ⊆ B := by rwa [erase_eq_of_notMem h] at hF'
      have old := pack F hfB J hJ heq
      have new := tile b (mem_insert_self ..)
      have dis : Disjoint (insert b W) ((C \ F) ∪ J) :=
        disjoint_union_right.mpr ⟨hdC.mono_right sdiff_subset, hdA.mono_right hJ⟩
      rw [union_sdiff_distrib, insert_sdiff_of_notMem _ h, sdiff_eq_self_of_disjoint hWF,
        union_assoc]
      exact new.union old dis

end Erdos1015

#print axioms Erdos1015.batch
