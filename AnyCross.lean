/-
Copyright 2026 Sven Hardy Benson.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Flexible

@[expose] public section

/-!
# Crossing an arbitrary reserve

Either every moderately large subset of the reserve contains a red tile,
or a subset without a red tile supplies blue tiles at the diagonal Ramsey
scale. In both cases a tile can be chosen to meet the outside set.
-/

open Finset SimpleGraph

namespace Erdos1015

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {t : ℕ}
  {B X : Finset V}

/-- A sufficiently large reserve needs no restriction on its colouring
to force a tile meeting the outside set. -/
theorem any_cross_ramsey (ht : 3 ≤ t) (hb : t^2 * classicalRamsey t t ≤ B.card)
    (hx : classicalRamsey t (t - 1) ≤ X.card) (hd : Disjoint X B) :
    ∃ K ⊆ B ∪ X, (G.IsNClique t K ∨ Gᶜ.IsNClique t K) ∧
      (K ∩ B).card ≤ t - 1 := by
  classical
  let d := classicalRamsey t t
  have hdpos : 0 < d := ramsey_pos t t (by omega) (by omega)
  have gap (m : ℕ) (hm : 0 < m) : (t - 1) * m < t * m :=
    Nat.mul_lt_mul_of_pos_right (by omega) hm
  by_cases h : ∀ U ⊆ B, t * d ≤ U.card → ∃ L ⊆ U, G.IsNClique t L
  · rw [pow_two, mul_assoc] at hb
    exact rich_cross ht ((gap _ (Nat.mul_pos (by omega) hdpos)).trans_le hb) h hx hd
  push Not at h
  obtain ⟨Y, hY, hy, hfree⟩ := h
  have hr : ∀ U ⊆ Y, d ≤ U.card → ∃ L ⊆ U, Gᶜ.IsNClique t L := by
    intro U hU hu
    rcases ramsey G U t t hu with ⟨L, hL, hc⟩ | hblue
    · exact (hfree L (hL.trans hU) hc).elim
    exact hblue
  obtain ⟨K, hK, hc, hcost⟩ :=
    rich_cross ht ((gap d hdpos).trans_le hy) hr hx (hd.mono_right hY)
  rw [compl_compl] at hc
  refine ⟨K, hK.trans (union_subset (hY.trans subset_union_left) subset_union_right),
    hc.symm, le_trans (card_le_card ?_) hcost⟩
  intro x hxK
  obtain ⟨hk, hb'⟩ := mem_inter.mp hxK
  exact mem_inter.mpr ⟨hk, (mem_union.mp (hK hk)).resolve_right
    (fun hxX => disjoint_left.mp hd hxX hb')⟩

theorem any_cross (ht : 3 ≤ t) (hb : t^2 * 2^(t + t) ≤ B.card)
    (hx : classicalRamsey t (t - 1) ≤ X.card) (hd : Disjoint X B) :
    ∃ K ⊆ B ∪ X, (G.IsNClique t K ∨ Gᶜ.IsNClique t K) ∧
      (K ∩ B).card ≤ t - 1 := by
  exact any_cross_ramsey ht ((Nat.mul_le_mul_left _ (ramsey_le t t)).trans hb) hx hd

end Erdos1015

#print axioms Erdos1015.any_cross_ramsey

#print axioms Erdos1015.any_cross
