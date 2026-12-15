/-
Copyright 2026 Sven Hardy Benson.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Upper

@[expose] public section

/-!
# A linear pool of vertices with many common neighbors

In the absence of a complementary clique of order k+1, the strict
nonneighbors of any vertex avoid complementary cliques of order k.
Either recurse on such a set or use the entire pool, since two closed
non-neighborhoods together can then lose only a bounded number of vertices.
-/

namespace Erdos1015
open Finset SimpleGraph

/-- Induction starts at one vertex for a forbidden singleton.
The resulting threshold for a forbidden triangle is only 3M+4. -/
theorem common_refined {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {k M : ℕ} (hs : 2^k * (M+1) ≤ S.card + M)
    (hf : ¬ ∃ K ⊆ S, Gᶜ.IsNClique (k+1) K) :
    ∃ U ⊆ S, M ≤ U.card ∧ ∀ u ∈ U, ∀ v ∈ U, u ≠ v →
      M ≤ (S.filter (fun z => G.Adj u z ∧ G.Adj v z)).card := by
  classical
  induction k generalizing S with
  | zero =>
    rw [pow_zero,one_mul] at hs
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    exact (hf ⟨{x}, singleton_subset_iff.mpr hx, by simp⟩).elim
  | succ k ih =>
    rw [pow_succ, mul_comm (2^k) 2, mul_assoc] at hs
    let B (x : V) := (S.erase x).filter (fun y => ¬ G.Adj x y)
    by_cases large : ∃ x ∈ S, 2^k * (M+1) ≤ (B x).card + M
    · obtain ⟨x,hx,hbig⟩ := large
      have hsub : B x ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
      have free : ¬ ∃ K ⊆ B x, Gᶜ.IsNClique (k+1) K := by
        rintro ⟨K,hK,hc⟩
        refine hf ⟨insert x K,insert_subset hx (hK.trans hsub),hc.insert ?_⟩
        intro y hy
        obtain ⟨hy',hny⟩ := mem_filter.mp (hK hy)
        exact (G.compl_adj x y).mpr ⟨(mem_erase.mp hy').1.symm,hny⟩
      obtain ⟨U,hu,hm,hc⟩ := ih (B x) hbig free
      refine ⟨U,hu.trans hsub,hm,?_⟩
      intro u hU v hV hne
      apply (hc u hU v hV hne).trans
      apply card_le_card
      intro z hz
      exact mem_filter.mpr ⟨hsub (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩
    have small (x : V) (hx : x ∈ S) :
        (insert x (B x)).card + M ≤ 2^k * (M+1) := by
      have hh : ¬ 2^k * (M+1) ≤ (B x).card + M := fun h => large ⟨x,hx,h⟩
      have hi := card_insert_le x (B x)
      omega
    have hpow : M+1 ≤ 2^k * (M+1) :=
      Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    refine ⟨S,Subset.rfl,by omega,?_⟩
    intro u hu v hv _
    let D := insert u (B u) ∪ insert v (B v)
    have good (x z : V) (hz : z ∈ S) (hn : z ∉ insert x (B x)) : G.Adj x z := by
      by_contra h
      have hne : z ≠ x := fun he => hn (he.symm ▸ mem_insert_self _ _)
      exact hn (mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨hne,hz⟩,h⟩))
    have inc : S \ D ⊆ S.filter (fun z => G.Adj u z ∧ G.Adj v z) := by
      intro z hz
      obtain ⟨hzS,hno⟩ := mem_sdiff.mp hz
      exact mem_filter.mpr ⟨hzS,good u z hzS (fun h => hno (mem_union.mpr (Or.inl h))),
        good v z hzS (fun h => hno (mem_union.mpr (Or.inr h)))⟩
    have hu' := small u hu
    have hv' := small v hv
    have hD : D.card ≤ (insert u (B u)).card + (insert v (B v)).card :=
      card_union_le _ _
    exact (show M ≤ (S \ D).card from
      (show M ≤ S.card - D.card by omega).trans (le_card_sdiff D S)).trans (card_le_card inc)

/-- A convenient upper bound uniform in all positive target sizes. -/
theorem common {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M)
    (hs : (2^k - 1) * M ≤ S.card)
    (hf : ¬ ∃ K ⊆ S, Gᶜ.IsNClique k K) :
    ∃ U ⊆ S, M ≤ U.card ∧ ∀ u ∈ U, ∀ v ∈ U, u ≠ v →
      M ≤ (S.filter (fun z => G.Adj u z ∧ G.Adj v z)).card := by
  cases k with
  | zero => omega
  | succ k =>
    apply common_refined G S _ hf
    rw [Nat.sub_mul,one_mul,pow_succ,mul_assoc] at hs
    exact (Nat.mul_le_mul_left (2^k) (show M+1 ≤ 2*M by omega)).trans (by omega)

#print axioms common_refined
#print axioms common
end Erdos1015
