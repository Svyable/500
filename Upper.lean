/-
Copyright 2026 Sven Hardy Benson.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Ramsey
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Erdős 1015 — packing monochromatic cliques

A proof of the formula of Burr, Erdős and Spencer (1975), with an explicit
finite threshold. A monochromatic clique is held in reserve. Once greedy
packing stalls outside the reserve, a red star or a blue clique extended
by one vertex consumes at least one further outside point per step.
-/

open Finset SimpleGraph

namespace Erdos1015

variable {V : Type} {t : ℕ} {G : SimpleGraph V} {S A : Finset V}

private def Tile (G : SimpleGraph V) (t : ℕ) (K : Finset V) : Prop :=
  G.IsNClique t K ∨ Gᶜ.IsNClique t K

private lemma Tile.size {K : Finset V} (h : Tile G t K) : K.card = t :=
  h.elim (fun r => r.card_eq) (fun b => b.card_eq)

private lemma Tile.flip {K : Finset V} (h : Tile Gᶜ t K) : Tile G t K := by
  unfold Tile at *
  rw [compl_compl] at h
  exact h.symm

variable [DecidableEq V]

/-- Outside a red clique, either a red star, a red clique, or a blue clique
with a common blue neighbour can be removed. -/
private lemma touch (ht : 3 ≤ t) (hA : A ⊆ S) (hc : G.IsClique A)
    (ha : (t - 1) * (t - 2) < A.card)
    (hs : (∃ K ⊆ S \ A, G.IsNClique t K) ∨ (∃ K ⊆ S \ A, Gᶜ.IsNClique (t - 1) K)) :
    ∃ K ⊆ S, Tile G t K ∧ ∃ x ∈ S \ A, x ∈ K := by
  classical
  let N (x : V) := A.filter (G.Adj x)
  by_cases h : ∃ x ∈ S \ A, t - 1 ≤ (N x).card
  · obtain ⟨x, hx, hnx⟩ := h
    obtain ⟨L, hL, hl⟩ := exists_subset_card_eq hnx
    have hLA : L ⊆ A := hL.trans (filter_subset _ _)
    have hxL : x ∉ L := fun hxL => (mem_sdiff.mp hx).2 (hLA hxL)
    refine ⟨insert x L, insert_subset (mem_sdiff.mp hx).1 (hLA.trans hA),
      Or.inl ⟨?_, ?_⟩, x, hx, mem_insert_self ..⟩
    · rw [coe_insert]
      exact (hc.subset (coe_subset.mpr hLA)).insert fun y hy _ => (mem_filter.mp (hL hy)).2
    · rw [card_insert_of_notMem hxL, hl]
      omega
  rcases hs with ⟨K, hK, hk⟩ | ⟨L, hL, hl⟩
  · obtain ⟨x, hx⟩ := card_pos.mp (show 0 < K.card by rw [hk.card_eq]; omega)
    exact ⟨K, hK.trans sdiff_subset, Or.inl hk, x, hK hx, hx⟩
  have hsmall : (L.biUnion N).card < A.card := by
    calc
      _ ≤ ∑ x ∈ L, (N x).card := card_biUnion_le
      _ ≤ ∑ _x ∈ L, (t - 2) := by
        refine sum_le_sum fun x hx => ?_
        have : ¬ t - 1 ≤ (N x).card := fun hnx => h ⟨x, hL hx, hnx⟩
        omega
      _ = (t - 1) * (t - 2) := by rw [sum_const, smul_eq_mul, hl.card_eq]
      _ < _ := ha
  obtain ⟨y, hy, hyN⟩ := exists_mem_notMem_of_card_lt_card hsmall
  have hyL : y ∉ L := fun hyL => (mem_sdiff.mp (hL hyL)).2 hy
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < L.card by rw [hl.card_eq]; omega)
  refine ⟨insert y L, insert_subset (hA hy) (hL.trans sdiff_subset),
    Or.inr ⟨?_, ?_⟩, x, hL hx, mem_insert_of_mem hx⟩
  · rw [coe_insert]
    refine hl.isClique.insert fun z hz hyz => ?_
    exact (G.compl_adj y z).mpr ⟨hyz, fun hadj =>
      hyN (mem_biUnion.mpr ⟨z, hz, mem_filter.mpr ⟨hy, hadj.symm⟩⟩)⟩
  · rw [card_insert_of_notMem hyL, hl.card_eq]
    omega

/-- Sharp forcing bound for a monochromatic tile meeting a prescribed
blue (t−1)-clique outside a red clique. -/
theorem crosses {B : Finset V} (ht : 3 ≤ t) (ha : (t - 1) * (t - 2) < A.card)
    (hc : G.IsClique A) (hb : Gᶜ.IsNClique (t - 1) B) (hd : Disjoint A B) :
    ∃ K ⊆ A ∪ B, (G.IsNClique t K ∨ Gᶜ.IsNClique t K) ∧ ¬ Disjoint K B := by
  have hB : B ⊆ (A ∪ B) \ A := subset_sdiff.mpr ⟨subset_union_right, hd.symm⟩
  obtain ⟨K, hK, hk, x, hx, hxK⟩ := touch ht subset_union_left hc ha (Or.inr ⟨B, hB, hb⟩)
  obtain ⟨hxAB, hxA⟩ := mem_sdiff.mp hx
  exact ⟨K, hK, hk, fun h => disjoint_left.mp h hxK ((mem_union.mp hxAB).resolve_left hxA)⟩

/-- At most one step consuming reserve vertices for each excess outside
point. Greedy packing makes all steps at or above the diagonal number free. -/
private noncomputable def slack (t r m : ℕ) : ℕ :=
  min m (classicalRamsey t t - 1) - r

private def Ready (t r : ℕ) (S A : Finset V) : Prop :=
  r ≤ (S \ A).card → r < classicalRamsey t t →
    (t - 1) * (t - 2) + (t - 1) * slack t r (S \ A).card < A.card

private lemma outside_mono (S A K : Finset V) :
    (S \ K) \ (A \ K) ⊆ S \ A := by
  intro x hx
  obtain ⟨hxS, hxA⟩ := mem_sdiff.mp hx
  obtain ⟨hs, hk⟩ := mem_sdiff.mp hxS
  exact mem_sdiff.mpr ⟨hs, fun ha => hxA (mem_sdiff.mpr ⟨ha, hk⟩)⟩

variable {r : ℕ}

private lemma remove_one (ht : 3 ≤ t) (hr : classicalRamsey t (t - 1) ≤ r) (hA : A ⊆ S) (hc : G.IsClique A)
    (h : Ready t r S A) (hs : r - 1 + t ≤ S.card) :
    ∃ K ⊆ S, Tile G t K ∧ Ready t r (S \ K) (A \ K) := by
  by_cases few : (S \ A).card < r
  · have parts := card_sdiff_add_card_eq_card hA
    obtain ⟨K, hK, hk⟩ := exists_subset_card_eq (show t ≤ A.card by omega)
    refine ⟨K, hK.trans hA, Or.inl ⟨hc.subset (coe_subset.mpr hK), hk⟩, fun h' _ => ?_⟩
    exact (few.not_ge (h'.trans (card_le_card (outside_mono S A K)))).elim
  by_cases many : classicalRamsey t t ≤ (S \ A).card
  · obtain ⟨K, hK, hk⟩ : ∃ K ⊆ S \ A, Tile G t K := by
      rcases ramsey G (S \ A) _ _ many with ⟨K, hK, hk⟩ | ⟨K, hK, hk⟩
      · exact ⟨K, hK, Or.inl hk⟩
      · exact ⟨K, hK, Or.inr hk⟩
    refine ⟨K, hK.trans sdiff_subset, hk, fun _ hr₂ => ?_⟩
    have enough := h (le_of_not_gt few) hr₂
    have hd := (subset_sdiff.mp hK).2.symm
    have hle : slack t r ((S \ K) \ (A \ K)).card ≤ slack t r (S \ A).card := by
      unfold slack
      have := card_le_card (outside_mono S A K)
      omega
    exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _ hle) _)
      (by rwa [sdiff_eq_self_of_disjoint hd])
  have enough := h (le_of_not_gt few) (by omega)
  obtain ⟨K, hK, hk, x, hx, hxK⟩ := touch ht hA hc (by omega)
    (ramsey G (S \ A) _ _ (hr.trans (le_of_not_gt few)))
  refine ⟨K, hK, hk, fun h' _ => ?_⟩
  have drops : ((S \ K) \ (A \ K)).card < (S \ A).card := by
    refine card_lt_card ⟨outside_mono S A K, fun hsub => ?_⟩
    exact (mem_sdiff.mp (mem_sdiff.mp (hsub hx)).1).2 hxK
  have cost : (K ∩ A).card < K.card := by
    refine card_lt_card ⟨inter_subset_left, fun hsub => ?_⟩
    exact (mem_sdiff.mp hx).2 (mem_inter.mp (hsub hxK)).2
  have hle : slack t r ((S \ K) \ (A \ K)).card + 1 ≤ slack t r (S \ A).card := by
    unfold slack
    omega
  have spent := Nat.mul_le_mul_left (t - 1) hle
  rw [Nat.mul_succ] at spent
  rw [hk.size] at cost
  rw [card_sdiff (s := K) (t := A)]
  omega

private lemma pack (ht : 3 ≤ t) (hr : classicalRamsey t (t - 1) ≤ r) (hA : A ⊆ S) (hc : G.IsClique A)
    (h : Ready t r S A) :
    ∃ P : Finset (Finset V), (P : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ K ∈ P, Tile G t K) ∧ P.biUnion id ⊆ S ∧
      S.card - (P.biUnion id).card < r - 1 + t := by
  induction S using Finset.strongInductionOn generalizing A with
  | _ S ih =>
    by_cases done : S.card < r - 1 + t
    · exact ⟨∅, by simp, by simp, by simp, by simpa⟩
    obtain ⟨K, hK, hk, hr⟩ := remove_one ht hr hA hc h (le_of_not_gt done)
    have hn : K.Nonempty := card_pos.mp (hk.size.symm ▸ show 0 < t by omega)
    obtain ⟨P, hd, hp, hs, hh⟩ := ih (S \ K) (sdiff_ssubset hK hn)
      (sdiff_subset_sdiff_left K hA) (hc.subset (coe_subset.mpr sdiff_subset)) hr
    have hdis := (subset_sdiff.mp hs).2.symm
    refine ⟨insert K P, ?_, ?_, ?_, ?_⟩
    · rw [coe_insert]
      refine hd.insert fun L hL _ => ?_
      exact hdis.mono_right (fun x hx => mem_biUnion.mpr ⟨L, hL, hx⟩)
    · intro L hL
      rcases mem_insert.mp hL with rfl | hLP
      · exact hk
      · exact hp L hLP
    · rw [biUnion_insert]
      exact union_subset hK (hs.trans sdiff_subset)
    · rw [biUnion_insert, id_eq, card_union_of_disjoint hdis]
      rw [card_sdiff_of_subset hK] at hh
      omega

/-- A reserve of order minus one modulo the tile size reduces an arbitrary
outside remainder by one, until the sharp deficit is reached. -/
theorem pack_one_block (ht : 3 ≤ t) (hA : A ⊆ S)
    (hc : G.IsClique A ∨ Gᶜ.IsClique A) (ha : (t - 1) * (t - 2) < A.card)
    (hd : t ∣ A.card + 1) :
    ∃ P : Finset (Finset V), (P : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ K ∈ P, G.IsNClique t K ∨ Gᶜ.IsNClique t K) ∧ P.biUnion id ⊆ S ∧
      S.card - (P.biUnion id).card <
        max (classicalRamsey t (t - 1) - 1 + t) (S \ A).card := by
  let r := max (classicalRamsey t (t - 1)) (S \ A).card
  have hr : classicalRamsey t (t - 1) ≤ r := le_max_left ..
  have ready : Ready t r S A := by
    intro _ _
    have hz : slack t r (S \ A).card = 0 := by
      unfold slack r
      omega
    rwa [hz, Nat.mul_zero, Nat.add_zero]
  obtain ⟨P, hdP, hp, hs, hh⟩ :
      ∃ P : Finset (Finset V), (P : Set (Finset V)).PairwiseDisjoint id ∧
        (∀ K ∈ P, Tile G t K) ∧ P.biUnion id ⊆ S ∧
        S.card - (P.biUnion id).card < r - 1 + t := by
    rcases hc with h | h
    · exact pack ht hr hA h ready
    · obtain ⟨P, hP, hp, hs, hh⟩ := pack ht hr hA h ready
      exact ⟨P, hP, fun K hK => (hp K hK).flip, hs, hh⟩
  refine ⟨P, hdP, hp, hs, ?_⟩
  by_cases hbig : (S \ A).card ≤ classicalRamsey t (t - 1)
  · rw [show r = classicalRamsey t (t - 1) from max_eq_left hbig] at hh
    exact lt_of_lt_of_le hh (le_max_left ..)
  rw [show r = (S \ A).card from max_eq_right (le_of_not_ge hbig)] at hh
  have dP : t ∣ (P.biUnion id).card := by
    simp only [card_biUnion hdP, id_eq]
    rw [sum_const_nat (s := P) (m := t) (fun K hK => (hp K hK).size)]
    exact dvd_mul_left ..
  have hsum := card_sdiff_add_card_eq_card hA
  have hcov : A.card < (P.biUnion id).card := by
    by_contra! h
    have := Nat.le_of_dvd (show 0 < A.card + 1 - (P.biUnion id).card by omega)
      (Nat.dvd_sub hd dP)
    omega
  omega

/-- Initial greedy packing, before any block is spent. -/
theorem pack_greedy (G : SimpleGraph V) (ht : 3 ≤ t) (S : Finset V) :
    ∃ P : Finset (Finset V), (P : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ K ∈ P, G.IsNClique t K ∨ Gᶜ.IsNClique t K) ∧ P.biUnion id ⊆ S ∧
      S.card - (P.biUnion id).card < max (classicalRamsey t (t - 1)) (classicalRamsey t t) - 1 + t :=
  pack ht (le_max_left ..) (empty_subset _) (by simp [SimpleGraph.IsClique])
    (fun _ h => (not_lt_of_ge (le_max_right ..) h).elim)

/-- Size sufficient for one monochromatic reserve. -/
noncomputable def reserve (t : ℕ) : ℕ :=
  (t - 1) * (t - 2) + (t - 1) * (classicalRamsey t t - 1 - classicalRamsey t (t - 1)) + 1

/-- A conditional bound for individual colourings. The graph order need not
reach a diagonal Ramsey number when a suitable clique is given. -/
theorem pack_with_reserve (ht : 3 ≤ t) (hA : A ⊆ S)
    (hc : G.IsClique A ∨ Gᶜ.IsClique A) (ha : reserve t ≤ A.card) :
    ∃ P : Finset (Finset V), (P : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ K ∈ P, G.IsNClique t K ∨ Gᶜ.IsNClique t K) ∧ P.biUnion id ⊆ S ∧
      S.card - (P.biUnion id).card < classicalRamsey t (t - 1) - 1 + t := by
  have h : Ready t (classicalRamsey t (t - 1)) S A := by
    intro _ _
    have hle : slack t (classicalRamsey t (t - 1)) (S \ A).card ≤
        classicalRamsey t t - 1 - classicalRamsey t (t - 1) := by
      unfold slack
      omega
    exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _ hle) _) ha
  rcases hc with hr | hb
  · exact pack ht le_rfl hA hr h
  · obtain ⟨P, hd, hp, hs, hh⟩ := pack ht le_rfl hA hb h
    exact ⟨P, hd, fun K hK => (hp K hK).flip, hs, hh⟩

/-- Round the strict packing bound down to the unique possible residue. -/
theorem round_bound {n x : ℕ} (hx : x ≤ n) (hd : t ∣ x)
    (hb : n - x < classicalRamsey t (t - 1) - 1 + t) :
    n - x ≤ erdos_1015.answer t n := by
  unfold erdos_1015.answer
  let r := classicalRamsey t (t - 1) - 1
  by_cases h : n - x ≤ r
  · exact h.trans (Nat.le_add_right _ _)
  obtain ⟨k, rfl⟩ := hd
  change n - t * k ≤ r + (n - r) % t
  have he : n - r = (n - t * k - r) + t * k := by omega
  change n - t * k < r + t at hb
  rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show n - t * k - r < t by omega)]
  omega

/-- Explicit finite sufficient threshold for the upper bound. -/
theorem upper {n : ℕ} (ht : 3 ≤ t) (hn : classicalRamsey (reserve t) (reserve t) ≤ n) :
    CanLeave t n (erdos_1015.answer t n) := by
  intro G
  obtain ⟨A, hA, hc, ha⟩ :
      ∃ A ⊆ (univ : Finset (Fin n)), (G.IsClique A ∨ Gᶜ.IsClique A) ∧ A.card = reserve t := by
    rcases ramsey G univ (reserve t) (reserve t) (by simpa using hn) with
      ⟨A, hA, hc⟩ | ⟨A, hA, hc⟩
    · exact ⟨A, hA, Or.inl hc.isClique, hc.card_eq⟩
    · exact ⟨A, hA, Or.inr hc.isClique, hc.card_eq⟩
  obtain ⟨P, hd, hp, hs, hh⟩ := pack_with_reserve ht hA hc ha.ge
  have hx := card_le_card hs
  rw [card_univ, Fintype.card_fin] at hh hx
  exact ⟨P, hd, hp, round_bound hx (by rw [packed_card hd hp]; exact dvd_mul_left ..) hh⟩

/-- Exact value with an explicit finite threshold. -/
theorem erdos_1015_of_le {t n : ℕ} (ht : 3 ≤ t)
    (h₁ : classicalRamsey t (t - 1) - 1 ≤ n) (h₂ : classicalRamsey (reserve t) (reserve t) ≤ n) :
    f t n = erdos_1015.answer t n := by
  have h := upper ht h₂
  exact le_antisymm (Nat.sInf_le (s := {b | CanLeave t n b}) h)
    (lower ht h₁ (Nat.sInf_mem (s := {b | CanLeave t n b}) ⟨_, h⟩))

open Filter in
/-- The full Formal Conjectures value question, with the same functions
and the same order of quantifiers. -/
theorem erdos_1015 :
    ∀ t ≥ 3, ∀ᶠ n in atTop, f t n = erdos_1015.answer t n := by
  intro t ht
  exact eventually_atTop.mpr ⟨max (classicalRamsey t (t - 1) - 1)
    (classicalRamsey (reserve t) (reserve t)), fun _ h =>
      erdos_1015_of_le ht (le_trans (le_max_left ..) h) (le_trans (le_max_right ..) h)⟩

end Erdos1015

#print axioms Erdos1015.crosses
#print axioms Erdos1015.pack_one_block
#print axioms Erdos1015.pack_with_reserve
#print axioms Erdos1015.erdos_1015_of_le
#print axioms Erdos1015.erdos_1015
