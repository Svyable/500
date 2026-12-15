/-
Copyright 2026 Sven Hardy Benson.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Threshold

@[expose] public section

/-!
# A smaller threshold from variable-size packed reserves

While seeking a blue spine in a set without a red tile, record the
remaining forbidden red clique size a. A blue packing of size at most
t · 2^(a+t) suffices. Thus both stages of the Ramsey recursion have the
same factor two per step, including at the transition between stages.
-/

open Finset SimpleGraph

namespace Erdos1015

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {t : ℕ} {S : Finset V}

def adaptiveBound (t : ℕ) := (t^2 + t) * 2^(4*t-2)

namespace Adaptive
open Book

private def Pages (G : SimpleGraph V) (t : ℕ) (B : Finset V) : Prop :=
  B.card ≤ t * wingCount t ∧
  (∃ P : Finset (Finset V), (P : Set (Finset V)).PairwiseDisjoint id ∧
    (∀ K ∈ P, G.IsNClique t K) ∧ P.biUnion id = B) ∧
  (∀ {X : Finset V}, classicalRamsey t (t-1) ≤ X.card → Disjoint X B →
    ∃ K ⊆ B ∪ X, (G.IsNClique t K ∨ Gᶜ.IsNClique t K) ∧ (K ∩ B).card ≤ t-1)

private theorem rich (G : SimpleGraph V) (ht : 3 ≤ t) (S : Finset V)
    (k : ℕ) (hk : k ≤ 2^(t+t)) (hs : t*k ≤ S.card)
    (hr : ∀ U ⊆ S, k ≤ U.card → ∃ L ⊆ U, G.IsNClique t L) :
    Lift G (Pages G t) 0 S := by
  obtain ⟨Y,hY,he⟩ := exists_subset_card_eq hs
  obtain ⟨P,hP,hc,hsub,hsmall⟩ := red_greedy (G := G) (Y := Y) (k := k)
    (show 0 < t by omega) (fun U hU => hr U (hU.trans hY))
  have hb : (t-1)*k < (P.biUnion id).card := by
    rw [card_sdiff_of_subset hsub, he] at hsmall
    rw [Nat.sub_mul, one_mul]
    have hkt := Nat.le_mul_of_pos_left k (by omega : 0 < t)
    omega
  refine ⟨∅, empty_subset _, P.biUnion id, hsub.trans hY, isNClique_empty.mpr rfl,
    by simp, ?_, ⟨P,hP,hc,rfl⟩, ?_⟩
  · refine (card_le_card hsub).trans (he.le.trans (Nat.mul_le_mul_left _ ?_))
    exact hk.trans (Nat.le_mul_of_pos_left _ (by omega))
  exact fun {_} => rich_cross ht hb (fun U hU => hr U (hU.trans (hsub.trans hY)))

private def budget (c i a b : ℕ) := c * 2^(i+a+b)

private theorem step (c i a b : ℕ) :
    budget c i (a+1) (b+1) = budget c i a (b+1) + budget c i (a+1) b := by
  unfold budget
  rw [show i+(a+1)+b = i+a+(b+1) by omega,
    show i+(a+1)+(b+1) = i+a+(b+1)+1 by omega, pow_succ]
  ring

private theorem positive {c : ℕ} (hc : 0 < c) (i a b : ℕ) :
    0 < budget c i a b := Nat.mul_pos hc (Nat.pow_pos (by decide))

/-- At a blue leaf, a red a-clique completes the original red target.
In its absence every 2^(a+t) vertices contain a blue tile. -/
private theorem forced (G : SimpleGraph V) (ht : 3 ≤ t) (b : ℕ) (T : Finset V)
    (hs : budget t t t b ≤ T.card) (hn : ¬ ∃ L ⊆ T, G.IsNClique t L) :
    Lift Gᶜ (Pages Gᶜ t) b T := by
  refine (pascal G (fun _ => True) (Pages Gᶜ t) T (budget t t) (step t t)
    (positive (by omega) _) ?_ ?_ t b T (Subset.refl _) hs).resolve_left ?_
  · intro d U _ _
    exact Or.inl ⟨∅, empty_subset _, ∅, empty_subset _, isNClique_empty.mpr rfl, by simp, trivial⟩
  · intro a U hU hu
    by_cases h : ∃ L ⊆ U, G.IsNClique a L
    · obtain ⟨L,hL,hl⟩ := h
      exact Or.inl ⟨L,hL,∅,empty_subset _,hl,by simp,trivial⟩
    let m := min a t
    have hfree : ¬ ∃ L ⊆ U, G.IsNClique m L := by
      rcases le_total a t with ha | ha
      · rwa [show m = a from min_eq_left ha]
      rw [show m = t from min_eq_right ha]
      exact fun ⟨K,hK,hk⟩ => hn ⟨K,hK.trans hU,hk⟩
    refine Or.inr (rich Gᶜ ht U (2^(m+t)) ?_ ?_ ?_)
    · exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (min_le_right ..) _)
    · refine le_trans (Nat.mul_le_mul_left t (Nat.pow_le_pow_right (by decide : 0 < 2) ?_)) hu
      unfold m
      omega
    intro W hW hw
    rcases ramsey G W m t ((ramsey_le m t).trans hw) with ⟨L,hL,hl⟩ | hblue
    · exact (hfree ⟨L,hL.trans hW,hl⟩).elim
    exact hblue
  rintro ⟨A,hA,_,_,hc,_⟩
  exact hn ⟨A,hA,hc⟩

private theorem boundary (G : SimpleGraph V) (ht : 3 ≤ t) (b : ℕ) (S : Finset V)
    (hs : budget (t^2+t) (t+t) 0 b ≤ S.card) :
    Lift G (Pages G t) 0 S ∨ Lift Gᶜ (Pages Gᶜ t) b S := by
  by_cases h : ∃ T ⊆ S, budget t t t b ≤ T.card ∧ ¬ ∃ K ⊆ T, G.IsNClique t K
  · obtain ⟨T,hT,hsize,hn⟩ := h
    obtain ⟨A,hA,Y,hY,hc,he,hy⟩ := forced G ht b T hsize hn
    exact Or.inr ⟨A,hA.trans hT,Y,hY.trans hT,hc,he,hy⟩
  have hsize : t * wingCount t + budget t t t b ≤ S.card := by
    refine le_trans ?_ hs
    unfold wingCount budget
    rw [Nat.add_zero, Nat.add_mul, pow_two, ← Nat.mul_assoc]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by decide) (Nat.le_add_right _ _))) _
  obtain ⟨A,hA,Y,hY,hc,he,hy,hp⟩ := wings_zero G ht S hsize
    (fun U hU hu => Classical.byContradiction fun hn => h ⟨U,hU,hu,hn⟩)
  refine Or.inl ⟨A,hA,Y,hY,hc,he,hy.le,hp,fun {_} => any_cross ht ?_⟩
  rw [hy,wingCount,pow_two,mul_assoc]

private theorem finish (ht : 3 ≤ t) (h : Lift G (Pages G t) (t-1) S) :
    ∃ C ⊆ S, C.card ≤ bookCost t ∧ Flexible G t C := by
  obtain ⟨A,hA,B,hB,hc,he,hy,⟨P,hp,htP,rfl⟩,cross⟩ := h
  have hd : Disjoint A (P.biUnion id) :=
    disjoint_left.mpr fun x hx hy => (he x hx x hy).ne rfl
  refine ⟨A ∪ P.biUnion id, union_subset hA hB, ?_,
    flexible_of_pages ht hc hd he hp htP cross⟩
  rw [card_union_of_disjoint hd, hc.card_eq, bookCost]
  exact Nat.add_le_add_left hy _

theorem _root_.Erdos1015.adaptive_reserve (G : SimpleGraph V) (ht : 3 ≤ t)
    (S : Finset V) (hs : adaptiveBound t ≤ S.card) :
    ∃ C ⊆ S, C.card ≤ bookCost t ∧ Flexible G t C := by
  have hsize : budget (t^2+t) (t+t) (t-1) (t-1) ≤ S.card := by
    unfold budget
    rw [show t+t+(t-1)+(t-1) = 4*t-2 by omega]
    exact hs
  have h := pascal G (Pages G t) (Pages Gᶜ t) S (budget (t^2+t) (t+t))
    (step _ _) (positive (by omega) _) (fun b T _ => boundary G ht b T)
    (by
      intro a T _ h
      have hh : budget (t^2+t) (t+t) 0 a ≤ T.card := by
        unfold budget at h ⊢
        simp only [Nat.add_zero] at h ⊢
        exact h
      have hh' := boundary Gᶜ ht a T hh
      rw [compl_compl] at hh'
      exact hh'.symm)
    (t-1) (t-1) S (Subset.refl _) hsize
  rcases h with hr | hb
  · exact finish ht hr
  obtain ⟨C,hC,hsize,hf⟩ := finish ht hb
  refine ⟨C,hC,hsize,?_⟩
  intro T hT
  obtain ⟨P,hp,hq,hsub,hbound⟩ := hf T hT
  rw [compl_compl] at hq
  exact ⟨P,hp,fun K hK => (hq K hK).symm,hsub,hbound⟩

end Adaptive

/-- The standard diagonal Ramsey recursion, applied to the number of
reserves needed after greedy packing. -/
theorem ramsey_gap_le (ht : 3 ≤ t) :
    classicalRamsey t t - classicalRamsey t (t-1) ≤ classicalRamsey t (t-1) := by
  classical
  by_contra! h
  let n := classicalRamsey t t - 1
  obtain ⟨G,hr,hb⟩ := critical t t (by omega) (by omega)
  have hrpos := ramsey_pos t (t-1) (by omega) (by omega)
  let x : Fin n := ⟨0, by unfold n; omega⟩
  have few (H : SimpleGraph (Fin n)) (hH : H.CliqueFree t) (hH' : Hᶜ.CliqueFree t)
      (Y : Finset (Fin n)) (hy : ∀ y ∈ Y, H.Adj x y) :
      Y.card < classicalRamsey t (t-1) := by
    by_contra! hm
    rcases ramsey Hᶜ Y t (t-1) hm with ⟨K,_,hk⟩ | ⟨K,hK,hk⟩
    · exact hH' K hk
    rw [compl_compl] at hk
    have := hk.insert (fun y h => hy y (hK h))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at this
    exact hH _ this
  let s := (univ : Finset (Fin n)).erase x
  have h1 := few G hr hb (s.filter (G.Adj x)) (fun _ hy => (mem_filter.mp hy).2)
  have h2 := few Gᶜ hb (by rwa [compl_compl]) (s.filter (fun y => ¬ G.Adj x y))
    (fun y hy => (G.compl_adj _ _).mpr
      ⟨(mem_erase.mp (mem_filter.mp hy).1).1.symm, (mem_filter.mp hy).2⟩)
  have hsum : (s.filter (G.Adj x)).card + (s.filter (fun y => ¬ G.Adj x y)).card = s.card :=
    card_filter_add_card_filter_not _
  have hs : s.card = n - 1 := by
    rw [show s = univ.erase x from rfl,card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin]
  unfold n at hs
  have hf : (s.card + 2) ≤ classicalRamsey t (t-1) + classicalRamsey t (t-1) := by
    rw [← hsum,show (2 : ℕ) = 1 + 1 from rfl, add_add_add_comm]
    exact Nat.add_le_add h1 h2
  omega

theorem adaptive_cost_le (ht : 3 ≤ t) :
    adaptiveBound t + (classicalRamsey t t - classicalRamsey t (t-1)) * bookCost t ≤
      t^2 * 16^t := by
  let d := 2^(t+t)
  let u := t^2 + t
  have hd : 0 < d := Nat.pow_pos (by decide)
  have he : d*d = 16^t := by
    unfold d
    rw [← pow_add, show t+t+(t+t) = 4*t by omega, pow_mul, show 2^4 = 16 by decide]
  have hcount : 2 * (classicalRamsey t t - classicalRamsey t (t-1)) ≤ d := by
    have h := (ramsey_gap_le ht).trans (ramsey_le t (t-1))
    unfold d
    simpa only [← pow_succ', show t+(t-1)+1=t+t by omega] using Nat.mul_le_mul_left 2 h
  have hcost : bookCost t ≤ u*d := by
    unfold bookCost wingCount u
    rw [add_mul, pow_two, mul_assoc]
    rw [add_comm (t-1)]
    exact Nat.add_le_add_left ((Nat.sub_le t 1).trans (Nat.le_mul_of_pos_right t hd)) _
  have hres : 4 * adaptiveBound t = u*(d*d) := by
    unfold adaptiveBound u d
    rw [mul_left_comm, ← pow_add, show 4 = (2:ℕ)^2 by decide, ← pow_add,
      show 2+(2^2*t-2) = t+t+(t+t) by omega]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
  rw [mul_add, hres, ← he]
  have hm := Nat.mul_le_mul hcount hcost
  calc
    _ = u * (d*d) + 2 * (2 * (classicalRamsey t t - classicalRamsey t (t-1)) * bookCost t) :=
      by ring
    _ ≤ u * (d*d) + 2 * (d * (u*d)) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left 2 hm) _
    _ = (3*u) * (d*d) := by ring
    _ ≤ _ := by
      rw [← mul_assoc 4]
      apply Nat.mul_le_mul_right
      unfold u
      nlinarith

theorem erdos_1015_adaptive {n : ℕ} (ht : 3 ≤ t)
    (h₁ : classicalRamsey t (t-1) - 1 ≤ n)
    (h₂ : adaptiveBound t + (classicalRamsey t t - classicalRamsey t (t-1)) * bookCost t ≤ n) :
    f t n = erdos_1015.answer t n := by
  have h : CanLeave t n (erdos_1015.answer t n) := by
    intro G
    obtain ⟨P, hp, hp', hs, hh⟩ := pack_flexible G ht (adaptiveBound t) (bookCost t)
      (adaptive_reserve G ht) (classicalRamsey t t - classicalRamsey t (t-1)) univ
      (by simpa using h₂)
    have hx := card_le_card hs
    rw [card_univ, Fintype.card_fin] at hh hx
    refine ⟨P, hp, hp', round_bound hx ?_ ?_⟩
    · rw [packed_card hp hp']
      exact dvd_mul_left ..
    · omega
  exact le_antisymm (Nat.sInf_le (s := {b | CanLeave t n b}) h)
    (lower ht h₁ (Nat.sInf_mem (s := {b | CanLeave t n b}) ⟨_, h⟩))

theorem erdos_1015_sixteen {n : ℕ} (ht : 3 ≤ t) (hn : t^2 * 16^t ≤ n) :
    f t n = erdos_1015.answer t n := by
  apply erdos_1015_adaptive ht _ ((adaptive_cost_le ht).trans hn)
  calc
    _ ≤ classicalRamsey t (t-1) := Nat.sub_le ..
    _ ≤ 2 ^ (t + (t-1)) := ramsey_le _ _
    _ ≤ 2 ^ (4*t) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 16 ^ t := by rw [pow_mul, show (2 : ℕ)^4 = 16 by decide]
    _ ≤ t^2 * 16^t := Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ n := hn

theorem onset_sixteen (ht : 3 ≤ t) :
    classicalRamsey t t +
      2 * ((classicalRamsey t t - (classicalRamsey t (t-1) + t)) / (t-2)) ≤ onset t ∧
      onset t ≤ t^2 * 16^t :=
  ⟨(onset_sandwich ht).1, Nat.sInf_le
    (s := {n | ∀ m ≥ n, f t m = erdos_1015.answer t m}) (fun _ h => erdos_1015_sixteen ht h)⟩

end Erdos1015

#print axioms Erdos1015.flexible_of_pages
#print axioms Erdos1015.pack_flexible
#print axioms Erdos1015.adaptive_reserve
#print axioms Erdos1015.ramsey_gap_le
#print axioms Erdos1015.adaptive_cost_le
#print axioms Erdos1015.erdos_1015_adaptive
#print axioms Erdos1015.erdos_1015_sixteen
#print axioms Erdos1015.onset_sixteen
