/-
Copyright 2026 Sven Hardy Benson.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Onset

@[expose] public section

/-!
# Delaying the exact packing formula

Replace one vertex of a critical colouring by a set of twins. A tile
using at most one twin would descend to the critical graph. The extra
vertices therefore buy at most one tile per two twins.
-/

namespace Erdos1015

open Finset SimpleGraph

private theorem twin_cost {r n t : ℕ} {H : SimpleGraph (Fin (r+1))}
    (hr : H.CliqueFree t) (hb : Hᶜ.CliqueFree t) (K : Finset (Fin n))
    (p : Fin n → Fin (r+1)) (hp : ∀ x, (p x).val = min x.val r)
    (h : (H.comap p).IsNClique t K ∨ (H.comap p)ᶜ.IsNClique t K) :
    2 ≤ (K.filter fun x => r ≤ x.val).card := by
  by_contra! hsmall
  have hinj : Set.InjOn p (K : Set (Fin n)) := by
    intro x hx y hy e
    have hv := congrArg Fin.val e
    rw [hp, hp] at hv
    by_cases he : x.val = y.val
    · exact Fin.ext he
    exact card_le_one_iff.mp (show (K.filter fun x => r ≤ x.val).card ≤ 1 by omega)
      (mem_filter.mpr ⟨hx, by omega⟩) (mem_filter.mpr ⟨hy, by omega⟩)
  have hcard : (K.image p).card = t :=
    (card_image_iff.mpr hinj).trans (h.elim (·.card_eq) (·.card_eq))
  rcases h with h | h
  · refine hr (K.image p) ⟨?_, hcard⟩
    intro x hx y hy he
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb', rfl⟩ := mem_image.mp hy
    exact h.isClique ha hb' (fun e => he (congrArg p e))
  refine hb (K.image p) ⟨?_, hcard⟩
  intro x hx y hy he
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  obtain ⟨b, hb', rfl⟩ := mem_image.mp hy
  exact (H.compl_adj _ _).mpr ⟨he, ((H.comap p).compl_adj a b).mp
    (h.isClique ha hb' (fun e => he (congrArg p e))) |>.2⟩

/-- A critical colouring of order r+1 yields a lower bound at every
order n, with no auxiliary hypothesis on a maximum packing. -/
theorem clone_bound {r n t : ℕ} {H : SimpleGraph (Fin (r+1))}
    (hr : H.CliqueFree t) (hb : Hᶜ.CliqueFree t) :
    n ≤ f t n + (n - r) / 2 * t := by
  let p : Fin n → Fin (r+1) := fun x => ⟨min x.val r, by omega⟩
  have hf : CanLeave t n (f t n) :=
    Nat.sInf_mem (s := {b | CanLeave t n b}) ⟨n,fun _ => ⟨∅, by simp, by simp, by simp⟩⟩
  obtain ⟨P, hd, hc, hl⟩ := hf (H.comap p)
  let T (K : Finset (Fin n)) := K.filter (fun x => r ≤ x.val)
  have hp : (P : Set (Finset (Fin n))).PairwiseDisjoint T := by
    intro K hK L hL hne
    exact (show Disjoint K L from hd hK hL hne).mono (filter_subset _ _) (filter_subset _ _)
  have count : P.card * 2 ≤ n - r := by
    calc
      _ = ∑ _K ∈ P, 2 := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ K ∈ P, (T K).card :=
        sum_le_sum fun K hK => twin_cost hr hb K p (fun _ => rfl) (hc K hK)
      _ = (P.biUnion T).card := (card_biUnion hp).symm
      _ ≤ (range (n-r)).card := by
        apply card_le_card_of_injOn (fun x : Fin n => x.val - r)
        · intro x hx
          obtain ⟨K, _, hxK⟩ := mem_biUnion.mp hx
          have := (mem_filter.mp hxK).2
          exact mem_range.mpr (by dsimp; omega)
        intro x hx y hy e
        obtain ⟨K, _, hxK⟩ := mem_biUnion.mp hx
        obtain ⟨L, _, hyL⟩ := mem_biUnion.mp hy
        have hx' := (mem_filter.mp hxK).2
        have hy' := (mem_filter.mp hyL).2
        exact Fin.ext (by dsimp at e; omega)
      _ = n-r := card_range _
  rw [packed_card hd hc] at hl
  have := Nat.mul_le_mul_right t (show P.card ≤ (n - r) / 2 by omega)
  omega

/-- An explicit sequence of failures beyond the diagonal critical graph. -/
theorem onset_twins {t j : ℕ} (ht : 3 ≤ t)
    (hj : classicalRamsey t (t-1) + t + (t-2)*j ≤ classicalRamsey t t) :
    classicalRamsey t t + 2*j ≤ onset t := by
  have hpos := ramsey_pos t (t-1) (by omega) (by omega)
  let r := classicalRamsey t t - 2
  have criticalGraph := critical t t (by omega) (by omega)
  rw [show classicalRamsey t t - 1 = r + 1 by unfold r; omega] at criticalGraph
  obtain ⟨H, hr, hb⟩ := criticalGraph
  let n := r + 1 + 2*j
  have hc := clone_bound (n := n) hr hb
  rw [show (n-r)/2 = j by unfold n; omega] at hc
  by_contra! h
  have hn : onset t ≤ n := by unfold n r; omega
  rw [onset_spec ht _ hn] at hc
  unfold erdos_1015.answer at hc
  have := Nat.mod_lt (n - (classicalRamsey t (t-1) - 1)) (by omega : 0 < t)
  rw [Nat.sub_mul, Nat.mul_comm t j] at hj
  have hnr : n = classicalRamsey t t - 1 + 2*j := by unfold n r; omega
  omega

end Erdos1015

#print axioms Erdos1015.clone_bound
#print axioms Erdos1015.onset_twins
