/-
Copyright 2026 Sven Hardy Benson.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Repack

@[expose] public section

/-!
# A clique joined to a packing

Run the Ramsey recursion with two different boundary estimates. Once
a spine of one colour is complete, either its common neighbourhood admits
enough disjoint tiles of its colour or a large set there avoids that colour.
In the latter set the other spine can be finished by a second recursion.
The second recursion pays only for the still missing vertices.
-/

open Finset SimpleGraph

namespace Erdos1015

variable {V : Type} [DecidableEq V]

def wingCount (t : ℕ) := t * 2 ^ (t + t)

def bookBound (t : ℕ) := 2 * (t * wingCount t + 2 ^ (t + t)) * (3 * t - 2).choose (t - 1)

/-- The spine A sees the entire packing B in its own colour. -/
def PackedBook (G : SimpleGraph V) (t : ℕ) (S : Finset V) : Prop :=
  ∃ A ⊆ S, ∃ B ⊆ S, G.IsNClique (t - 1) A ∧ Disjoint A B ∧
    (∀ x ∈ A, ∀ y ∈ B, G.Adj x y) ∧ B.card = t * wingCount t ∧
    (∃ P : Finset (Finset V), (P : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ K ∈ P, G.IsNClique t K) ∧ P.biUnion id = B)

namespace Book

def Lift (G : SimpleGraph V) (P : Finset V → Prop) (a : ℕ) (S : Finset V) : Prop :=
  ∃ A ⊆ S, ∃ Y ⊆ S, G.IsNClique a A ∧ (∀ x ∈ A, ∀ y ∈ Y, G.Adj x y) ∧ P Y

theorem pascal (G : SimpleGraph V) (P Q : Finset V → Prop) (S : Finset V)
    (N : ℕ → ℕ → ℕ) (recN : ∀ a b, N (a+1) (b+1) = N a (b+1) + N (a+1) b)
    (posN : ∀ a b, 0 < N a b)
    (left : ∀ b, ∀ s ⊆ S, N 0 b ≤ s.card → Lift G P 0 s ∨ Lift Gᶜ Q b s)
    (right : ∀ a, ∀ s ⊆ S, N a 0 ≤ s.card → Lift G P a s ∨ Lift Gᶜ Q 0 s)
    (a b : ℕ) (s : Finset V) (hs : s ⊆ S) (h : N a b ≤ s.card) :
    Lift G P a s ∨ Lift Gᶜ Q b s := by
  classical
  induction a generalizing s b with
  | zero => exact left b s hs h
  | succ a iha =>
    induction b generalizing s with
    | zero => exact right _ s hs h
    | succ b ihb =>
      obtain ⟨x, hx⟩ := card_pos.mp ((posN _ _).trans_le h)
      let A := (s.erase x).filter (G.Adj x)
      let B := (s.erase x).filter (fun y => ¬ G.Adj x y)
      have hA : A ⊆ s := (filter_subset _ _).trans (erase_subset _ _)
      have hB : B ⊆ s := (filter_subset _ _).trans (erase_subset _ _)
      have hsum : A.card + B.card = s.card - 1 :=
        (card_filter_add_card_filter_not _).trans (card_erase_of_mem hx)
      by_cases ha : N a (b+1) ≤ A.card
      · rcases iha (b+1) A (hA.trans hs) ha with ⟨K,hK,Y,hY,hc,he,hy⟩ | ⟨K,hK,Y,hY,hc,he,hy⟩
        · refine Or.inl ⟨insert x K, insert_subset hx (hK.trans hA), Y, hY.trans hA,
            hc.insert (fun y h' => (mem_filter.mp (hK h')).2), ?_, hy⟩
          intro z hz y hy'
          rcases mem_insert.mp hz with rfl | hz
          · exact (mem_filter.mp (hY hy')).2
          · exact he z hz y hy'
        · exact Or.inr ⟨K, hK.trans hA, Y, hY.trans hA, hc, he, hy⟩
      have hb : N (a+1) b ≤ B.card := by rw [recN] at h; omega
      have hadj (y : V) (hy : y ∈ B) : Gᶜ.Adj x y := by
        obtain ⟨hy', hny⟩ := mem_filter.mp hy
        exact (G.compl_adj x y).mpr ⟨(mem_erase.mp hy').1.symm, hny⟩
      rcases ihb B (hB.trans hs) hb with ⟨K,hK,Y,hY,hc,he,hy⟩ | ⟨K,hK,Y,hY,hc,he,hy⟩
      · exact Or.inl ⟨K, hK.trans hB, Y, hY.trans hB, hc, he, hy⟩
      · refine Or.inr ⟨insert x K, insert_subset hx (hK.trans hB), Y, hY.trans hB,
          hc.insert (fun y h' => hadj y (hK h')), ?_, hy⟩
        intro z hz y hy'
        rcases mem_insert.mp hz with rfl | hz
        · exact hadj _ (hY hy')
        · exact he z hz y hy'

def Wings (G : SimpleGraph V) (t : ℕ) (B : Finset V) : Prop :=
  B.card = t * wingCount t ∧
    (∃ P : Finset (Finset V), (P : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ K ∈ P, G.IsNClique t K) ∧ P.biUnion id = B)

theorem wings_zero (G : SimpleGraph V) {t k : ℕ} (ht : 3 ≤ t)
    (S : Finset V) (hs : t * wingCount t + k ≤ S.card)
    (hr : ∀ U ⊆ S, k ≤ U.card → ∃ L ⊆ U, G.IsNClique t L) :
    Lift G (Wings G t) 0 S := by
  obtain ⟨P, hp, hc, hsub, hsmall⟩ := red_greedy (show 0 < t by omega) hr
  simp only [card_sdiff_of_subset hsub, card_biUnion hp, id_eq] at hsmall
  rw [sum_const_nat (s := P) (m := t) (fun K h => (hc K h).card_eq), mul_comm P.card] at hsmall
  have hmany := Nat.le_of_mul_le_mul_left (show t * wingCount t ≤ t * P.card by omega)
    (show 0 < t by omega)
  obtain ⟨Q, hQ, hq⟩ := exists_subset_card_eq hmany
  have hd : (Q : Set (Finset V)).PairwiseDisjoint id :=
    fun _ hi _ hj hne => hp (hQ hi) (hQ hj) hne
  have hb : Q.biUnion id ⊆ S := by
    intro x hx
    obtain ⟨I, hI, hxI⟩ := mem_biUnion.mp hx
    exact hsub (mem_biUnion.mpr ⟨I, hQ hI, hxI⟩)
  refine ⟨∅, empty_subset _, Q.biUnion id, hb, isNClique_empty.mpr rfl, by simp,
    ?_, Q, hd, fun K h => hc K (hQ h), rfl⟩
  simp only [card_biUnion hd, id_eq]
  rw [sum_const_nat (s := Q) (m := t)
    (fun K h => (hc K (hQ h)).card_eq), hq, mul_comm]

private def second (t a b : ℕ) :=
  (t * wingCount t + 2 ^ (t + t)) * (a + b).choose a

private theorem second_rec (t a b : ℕ) :
    second t (a+1) (b+1) = second t a (b+1) + second t (a+1) b := by
  unfold second
  rw [show a + 1 + (b + 1) = (a + 1 + b) + 1 by omega, Nat.choose_succ_succ,
    show a + (b + 1) = a + 1 + b by omega, Nat.mul_add]

private theorem forced (G : SimpleGraph V) {t : ℕ} (ht : 3 ≤ t) (b : ℕ)
    (T : Finset V) (hs : second t t b ≤ T.card) (hn : ¬ ∃ L ⊆ T, G.IsNClique t L) :
    Lift Gᶜ (Wings Gᶜ t) b T := by
  refine (pascal G (fun _ => True) (Wings Gᶜ t) T (second t) (second_rec t)
    ?_ ?_ ?_ t b T (Subset.refl _) hs).resolve_left ?_
  · intro a d
    exact Nat.mul_pos (Nat.add_pos_right _ (Nat.pow_pos (by decide))) (Nat.choose_pos (by omega))
  · intro d S _ _
    exact Or.inl ⟨∅, empty_subset _, ∅, empty_subset _, isNClique_empty.mpr rfl, by simp, trivial⟩
  · intro a S hS hh
    simp only [second, Nat.add_zero, Nat.choose_self, Nat.mul_one] at hh
    refine Or.inr (wings_zero Gᶜ (k := 2 ^ (t + t)) ht S (by omega) ?_)
    intro U hU hu
    rcases ramsey G U t t ((ramsey_le t t).trans hu) with ⟨K,hK,h⟩ | h
    · exact (hn ⟨K, hK.trans (hU.trans hS), h⟩).elim
    · exact h
  · rintro ⟨A,hA,_,_,hc,_⟩
    exact hn ⟨A, hA, hc⟩

private def first (t a b : ℕ) :=
  (t * wingCount t + 2 ^ (t + t)) * ((a + b + t).choose a + (a + b + t).choose b)

private theorem first_rec (t a b : ℕ) :
    first t (a+1) (b+1) = first t a (b+1) + first t (a+1) b := by
  unfold first
  rw [← Nat.mul_add, show a + 1 + (b + 1) + t = (a + 1 + b + t) + 1 by omega,
    show a + (b + 1) + t = a + 1 + b + t by omega, Nat.choose_succ_succ, Nat.choose_succ_succ]
  congr 1
  simp only [Nat.succ_eq_add_one]
  omega

private theorem boundary (G : SimpleGraph V) {t : ℕ} (ht : 3 ≤ t) (b : ℕ)
    (S : Finset V) (hs : first t 0 b ≤ S.card) :
    Lift G (Wings G t) 0 S ∨ Lift Gᶜ (Wings Gᶜ t) b S := by
  by_cases h : ∃ T ⊆ S, second t t b ≤ T.card ∧ ¬ ∃ K ⊆ T, G.IsNClique t K
  · obtain ⟨T, hT, hsize, hn⟩ := h
    obtain ⟨A,hA,Y,hY,hc,he,hy⟩ := forced G ht b T hsize hn
    exact Or.inr ⟨A, hA.trans hT, Y, hY.trans hT, hc, he, hy⟩
  refine Or.inl (wings_zero G (k := second t t b) ht S ?_ ?_)
  · unfold first at hs
    rw [Nat.zero_add, Nat.choose_zero_right, Nat.choose_symm_add, Nat.add_comm b t,
      Nat.mul_add, Nat.mul_one] at hs
    unfold second
    exact le_trans (Nat.add_le_add (Nat.le_add_right _ _) le_rfl) hs
  · exact fun U hU hu => Classical.byContradiction fun hn => h ⟨U, hU, hu, hn⟩

private theorem finish {G : SimpleGraph V} {t : ℕ} {S : Finset V}
    (h : Lift G (Wings G t) (t - 1) S) : PackedBook G t S := by
  obtain ⟨A, hA, B, hB, hc, he, hb⟩ := h
  refine ⟨A, hA, B, hB, hc, disjoint_left.mpr ?_, he, hb⟩
  exact fun z hz hz' => (he z hz z hz').ne rfl

/-- A packed book in either colour at the explicit binomial threshold. -/
theorem _root_.Erdos1015.book_packed (G : SimpleGraph V) {t : ℕ} (ht : 3 ≤ t)
    (S : Finset V) (hs : bookBound t ≤ S.card) : PackedBook G t S ∨ PackedBook Gᶜ t S := by
  have hsize : first t (t-1) (t-1) ≤ S.card := by
    unfold first
    rw [show t - 1 + (t - 1) + t = 3 * t - 2 by omega, ← two_mul ((3*t-2).choose (t-1)), ← Nat.mul_assoc _ 2 ((3*t-2).choose (t-1)),
      Nat.mul_comm _ 2]
    exact hs
  refine (pascal G (Wings G t) (Wings Gᶜ t) S (first t) (first_rec t)
    ?_ ?_ ?_ (t-1) (t-1) S (Subset.refl _) hsize).imp finish finish
  · intro a b
    exact Nat.mul_pos (Nat.add_pos_right _ (Nat.pow_pos (by decide))) (Nat.add_pos_left (Nat.choose_pos (by omega)) _)
  · intro b T _ h
    exact boundary G ht b T h
  · intro a T _ h
    have hh : first t 0 a ≤ T.card := by
      unfold first at h ⊢
      rw [Nat.zero_add, Nat.add_comm ((a+t).choose 0)]
      exact h
    have hh' := boundary Gᶜ ht a T hh
    rw [compl_compl] at hh'
    exact hh'.symm

end Book

end Erdos1015

#print axioms Erdos1015.book_packed
