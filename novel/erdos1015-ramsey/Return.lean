import Batch

/-!
# Spending a reserve of interchangeable vertices

A single additional tile costs at most t−1 marked vertices. Give every
damaged block one of the spare vertices to keep its original coverage.
-/

open Finset SimpleGraph

namespace Erdos1015

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {t : ℕ} {A B C : Finset V}

theorem flexible_of_exchanges (ht : 3 ≤ t) (ha : A.card = t-1)
    (hb : t^2 * 2^(t+t) ≤ B.card) (hbc : B ⊆ C) (hd : Disjoint C A)
    (repair : ∀ F ⊆ B, ∀ J ⊆ A, J.card = F.card → Tiles G t ((C \ F) ∪ J)) :
    Flexible G t (C ∪ A) := by
  intro S hs
  let X := S \ (C ∪ A)
  have hcard : X.card + (C.card + A.card) = S.card := by
    rw [← card_union_of_disjoint hd]
    exact card_sdiff_add_card_eq_card hs
  change ∃ Q : Finset (Finset V), _ ∧ _ ∧ _ ∧
    S.card - (Q.biUnion id).card < max _ X.card
  by_cases few : X.card < classicalRamsey t (t-1)
  · have hc : Tiles G t C := by simpa using repair ∅ (empty_subset _) ∅ (empty_subset _) rfl
    obtain ⟨P,hp,hc,he⟩ := hc
    exact ⟨P,hp,hc,by rw [he]; exact subset_union_left.trans hs,by rw [he]; omega⟩
  have hdx : Disjoint X (C ∪ A) := sdiff_disjoint
  have hb' : B ⊆ C ∪ A := hbc.trans subset_union_left
  obtain ⟨K,hK,hc,hcost⟩ :=
    any_cross (G := G) ht hb (le_of_not_gt few) (hdx.mono_right hb')
  obtain ⟨J,hJ,he⟩ := exists_subset_card_eq (show (K ∩ B).card ≤ A.card by omega)
  have hr := repair (K ∩ B) inter_subset_right J hJ he
  have hsub : C \ (K ∩ B) ∪ J ⊆ C ∪ A := union_subset_union sdiff_subset hJ
  have hdis : Disjoint K (C \ (K ∩ B) ∪ J) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    rcases mem_union.mp (hK hx) with h | h
    · rcases mem_union.mp hy with hz | hz
      · exact (mem_sdiff.mp hz).2 (mem_inter.mpr ⟨hx,h⟩)
      exact disjoint_left.mp hd (hbc h) (hJ hz)
    exact disjoint_left.mp hdx h (hsub hy)
  obtain ⟨P,hp,hq,hp'⟩ := (Tiles.single hc).union hr hdis
  refine ⟨P,hp,hq,?_,?_⟩
  · rw [hp']
    exact union_subset (hK.trans (union_subset (hb'.trans hs) sdiff_subset)) (hsub.trans hs)
  have hkb : K ∩ B ⊆ C := inter_subset_right.trans hbc
  have := card_le_card hkb
  have hk := hc.elim (·.card_eq) (·.card_eq)
  rw [hp', card_union_of_disjoint hdis, card_union_of_disjoint (hd.mono sdiff_subset hJ),
    card_sdiff_of_subset hkb]
  omega

/-- Maximum cost of the reserve itself. -/
def routeCost (t : ℕ) := (t^2 * (2*t+1)^2 + t) * 2^(t+t)

/-- Population needed for the auxiliary cliques and for the private exchanges. -/
def routeSize (t : ℕ) := routeCost t + 2^(t+t) * (t+1) + t + 3

theorem flexible_of_linked {S U : Finset V} (ht : 3 ≤ t)
    (hu : U ⊆ S) (hs : routeSize t ≤ U.card) (link : Linked G t (routeCost t) U S) :
    ∃ I ⊆ S, I.card ≤ routeCost t ∧ Flexible G t I := by
  have htU : t-1 ≤ U.card := by unfold routeSize at hs; omega
  obtain ⟨A,hA,ha⟩ := exists_subset_card_eq htU
  have hb : A.card + t^2 * 2^(t+t) * (2*t+1)^2 ≤ routeCost t := by
    unfold routeCost
    rw [add_mul, mul_right_comm (t^2) ((2*t+1)^2), add_comm A.card]
    exact Nat.add_le_add_left ((by omega : A.card ≤ t).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))) _
  unfold routeSize at hs
  obtain ⟨B,_,C,hC,hbc,hb',hd,hcc,hr⟩ := batch ht link hu hA ha
    (t^2 * 2^(t+t)) hb (by omega)
  refine ⟨C ∪ A,union_subset hC (hA.trans hu),?_,flexible_of_exchanges ht ha hb'.ge hbc hd hr⟩
  rw [card_union_of_disjoint hd]
  omega

end Erdos1015

#print axioms Erdos1015.flexible_of_exchanges
#print axioms Erdos1015.flexible_of_linked
