/-
Copyright 2026 Sven Hardy Benson.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Ramsey
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.Sum

@[expose] public section

/-!
# The diagonal Ramsey gap

Append a red clique with a single blue pair to a critical colouring.
One endpoint of the pair sees the old red neighbourhood of v in red,
the other sees only v in red. All remaining cross edges are blue.
-/

open SimpleGraph Finset

namespace Erdos1015

variable {r t : ℕ} {H : SimpleGraph (Fin r)} {v : Fin r} {a b : Fin t}

private def extendPair (H : SimpleGraph (Fin r)) (v : Fin r) (a b : Fin t) :
    SimpleGraph (Fin r ⊕ Fin t) where
  Adj
    | .inl x, .inl y => H.Adj x y
    | .inl x, .inr i | .inr i, .inl x => (i = a ∧ H.Adj v x) ∨ (i = b ∧ x = v)
    | .inr i, .inr j => i ≠ j ∧ (i ∉ ({a,b} : Finset _) ∨ j ∉ ({a,b} : Finset _))
  symm := by
    constructor
    rintro (x|i) (y|j) h
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩
  loopless := by
    constructor
    rintro (x|i) h
    · exact h.ne rfl
    · exact h.1 rfl

private theorem no_red (ht : 3 ≤ t) (hab : a ≠ b) (hr : H.CliqueFree t) :
    (extendPair H v a b).CliqueFree t := by
  intro K hk
  have hs := card_toLeft_add_card_toRight.trans hk.card_eq
  have hc : H.IsClique K.toLeft := fun _ hx _ hy h =>
    hk.isClique (mem_toLeft.mp hx) (mem_toLeft.mp hy) (fun e => h (Sum.inl.inj e))
  have he (x) (hx : x ∈ K.toLeft) (i) (hi : i ∈ K.toRight) :
      (i = a ∧ H.Adj v x) ∨ (i = b ∧ x = v) :=
    hk.isClique (mem_toLeft.mp hx) (mem_toRight.mp hi) (by simp)
  by_cases h : K.toLeft.card = 0
  · have hu := K.toRight.eq_univ_of_card (by rw [Fintype.card_fin]; omega)
    have hpair : a ≠ b ∧ (a ∉ ({a,b} : Finset _) ∨ b ∉ ({a,b} : Finset _)) :=
      hk.isClique (mem_toRight.mp (show a ∈ K.toRight by rw [hu]; simp))
        (mem_toRight.mp (show b ∈ K.toRight by rw [hu]; simp)) (fun e => hab (Sum.inr.inj e))
    simpa using hpair.2
  obtain ⟨x, hx⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  have hle : K.toRight.card ≤ 1 := by
    refine card_le_one.mpr fun i hi j hj => ?_
    rcases he x hx i hi with ⟨rfl,hi⟩ | ⟨rfl,hi⟩ <;>
      rcases he x hx j hj with ⟨rfl,hj⟩ | ⟨rfl,hj⟩
    · rfl
    · exact (hi.ne hj.symm).elim
    · exact (hj.ne hi.symm).elim
    · rfl
  by_cases hz : K.toRight.card = 0
  · exact hr K.toLeft ⟨hc, by omega⟩
  obtain ⟨i, hi⟩ := card_pos.mp (Nat.pos_of_ne_zero hz)
  by_cases hia : i = a
  · have hred (y) (hy : y ∈ K.toLeft) : H.Adj v y :=
      ((he y hy i hi).resolve_right (fun h' => hab (hia.symm.trans h'.1))).2
    have hv : v ∉ K.toLeft := fun hv => (hred v hv).ne rfl
    exact hr (insert v K.toLeft) ⟨by rw [coe_insert]; exact hc.insert fun y hy _ => hred y hy,
      by rw [card_insert_of_notMem hv]; omega⟩
  have hv (y) (hy : y ∈ K.toLeft) : y = v :=
    ((he y hy i hi).resolve_left (fun h' => hia h'.1)).2
  have : K.toLeft.card ≤ 1 := card_le_one.mpr fun y hy z hz' => (hv y hy).trans (hv z hz').symm
  omega

private theorem no_blue (ht : 3 ≤ t) (hab : a ≠ b) (hb : Hᶜ.CliqueFree (t-1)) :
    (extendPair H v a b)ᶜ.CliqueFree t := by
  intro K hk
  have hs := card_toLeft_add_card_toRight.trans hk.card_eq
  have hc : Hᶜ.IsClique K.toLeft := by
    intro x hx y hy hxy
    have h := hk.isClique (mem_toLeft.mp hx) (mem_toLeft.mp hy) (fun e => hxy (Sum.inl.inj e))
    exact (H.compl_adj x y).mpr ⟨hxy, ((extendPair H v a b).compl_adj _ _ |>.mp h).2⟩
  have hlt : K.toLeft.card < t - 1 := by
    by_contra! h
    obtain ⟨L,hL,hl⟩ := exists_subset_card_eq h
    exact hb L ⟨hc.subset (coe_subset.mpr hL), hl⟩
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp (show 1 < K.toRight.card by omega)
  have hm (x) (hx : x ∈ K.toRight) (y) (hy : y ∈ K.toRight) (hne : x ≠ y) :
      x ∈ ({a,b} : Finset _) := by
    have h := hk.isClique (mem_toRight.mp hx) (mem_toRight.mp hy) (fun e => hne (Sum.inr.inj e))
    by_contra hn
    exact ((extendPair H v a b).compl_adj _ _ |>.mp h).2 ⟨hne, Or.inl hn⟩
  have he : K.toRight = {a,b} := by
    refine eq_of_subset_of_card_le (fun x hx => ?_) (by rw [card_pair hab]; omega)
    by_cases hxj : x = j
    · exact hxj.symm ▸ hm j hj i hi hij.symm
    · exact hm x hx j hj hxj
  have hadj (x) (hx : x ∈ K.toLeft) : Hᶜ.Adj v x := by
    have hn (p) (hp : p ∈ K.toRight) :
        ¬ ((p = a ∧ H.Adj v x) ∨ (p = b ∧ x = v)) :=
      ((extendPair H v a b).compl_adj _ _ |>.mp
        (hk.isClique (mem_toLeft.mp hx) (mem_toRight.mp hp) (by simp))).2
    exact (H.compl_adj v x).mpr
      ⟨fun e => hn b (by rw [he]; simp) (Or.inr ⟨rfl, e.symm⟩),
       fun h => hn a (by rw [he]; simp) (Or.inl ⟨rfl, h⟩)⟩
  have hv : v ∉ K.toLeft := fun hv => (hadj v hv).ne rfl
  rw [he, card_pair hab] at hs
  exact hb (insert v K.toLeft) ⟨by rw [coe_insert]; exact hc.insert fun y hy _ => hadj y hy,
    by rw [card_insert_of_notMem hv]; omega⟩

theorem ramsey_gap {t : ℕ} (ht : 3 ≤ t) :
    classicalRamsey t (t-1) + t ≤ classicalRamsey t t := by
  have hr : 1 < classicalRamsey t (t-1) := by
    by_contra! h
    rcases ramsey (⊥ : SimpleGraph (Fin 1)) univ t (t-1) (by simpa using h) with
      ⟨K,_,hk⟩ | ⟨K,_,hk⟩ <;>
      have hh := K.card_le_univ <;> rw [Fintype.card_fin, hk.card_eq] at hh <;> omega
  obtain ⟨H,hred,hblue⟩ := critical t (t-1) (by omega) (by omega)
  let v : Fin (classicalRamsey t (t-1) - 1) := ⟨0, by omega⟩
  let a : Fin t := ⟨0, by omega⟩
  let b : Fin t := ⟨1, by omega⟩
  have hab : a ≠ b := fun h => (Nat.zero_ne_one (congrArg Fin.val h))
  by_contra! h
  rcases ramsey (extendPair H v a b) univ t t
    (by rw [card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega) with
    ⟨K,_,hk⟩ | ⟨K,_,hk⟩
  · exact no_red ht hab hred K hk
  · exact no_blue ht hab hblue K hk

end Erdos1015

#print axioms Erdos1015.ramsey_gap
