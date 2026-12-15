/-
Copyright 2026 Sven Hardy Benson.
SPDX-License-Identifier: Apache-2.0
-/
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Two-colour Ramsey packing

The first five definitions reproduce those in formal-conjectures at
`d7374a80e898669310656782dac731c1739a4665`, from
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean` and
`FormalConjectures/ErdosProblems/1015.lean`.

The proofs below establish finite Ramsey existence directly and formalize
the exceptional-vertex obstruction in the theorem of Burr, Erdős and Spencer.
-/

namespace SimpleGraph

noncomputable def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

noncomputable def classicalRamsey (k l : ℕ) : ℕ :=
  graphRamsey (completeGraph (Fin k)) (completeGraph (Fin l))

end SimpleGraph

namespace Erdos1015

local notation "R(" k ", " l ")" => SimpleGraph.classicalRamsey k l

def CanLeave (t n b : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), ∃ P : Finset (Finset (Fin n)),
    (P : Set (Finset (Fin n))).PairwiseDisjoint id ∧
    (∀ K ∈ P, G.IsNClique t K ∨ Gᶜ.IsNClique t K) ∧
    n - (P.biUnion id).card ≤ b

noncomputable def f (t n : ℕ) : ℕ :=
  sInf {b | CanLeave t n b}

noncomputable def erdos_1015.answer (t n : ℕ) : ℕ :=
  R(t, t - 1) - 1 + (n - (R(t, t - 1) - 1)) % t

open SimpleGraph Finset

private theorem finite_ramsey {V : Type} (G : SimpleGraph V) (s : Finset V)
    (a b : ℕ) (h : 2 ^ (a+b) ≤ s.card) :
    (∃ K ⊆ s, G.IsNClique a K) ∨ (∃ K ⊆ s, Gᶜ.IsNClique b K) := by
  classical
  induction a generalizing s b with
  | zero => exact Or.inl ⟨∅, empty_subset _, isNClique_empty.mpr rfl⟩
  | succ a iha =>
    induction b generalizing s with
    | zero => exact Or.inr ⟨∅, empty_subset _, isNClique_empty.mpr rfl⟩
    | succ b ihb =>
      obtain ⟨x,hx⟩ := card_pos.mp (lt_of_lt_of_le (Nat.pow_pos (by decide)) h)
      let A := (s.erase x).filter (G.Adj x)
      let B := (s.erase x).filter (fun y => ¬ G.Adj x y)
      have hA : A ⊆ s := (filter_subset _ _).trans (erase_subset _ _)
      have hB : B ⊆ s := (filter_subset _ _).trans (erase_subset _ _)
      have hsum : A.card + B.card = s.card - 1 :=
        (card_filter_add_card_filter_not _).trans (card_erase_of_mem hx)
      by_cases ha : 2 ^ (a + b.succ) ≤ A.card
      · rcases iha A b.succ ha with ⟨K,hK,hc⟩ | ⟨K,hK,hc⟩
        · exact Or.inl ⟨insert x K, insert_subset hx (hK.trans hA),
            hc.insert (fun y hy => (mem_filter.mp (hK hy)).2)⟩
        · exact Or.inr ⟨K,hK.trans hA,hc⟩
      · have hb : 2 ^ (a.succ + b) ≤ B.card := by
          rw [show a.succ + b = a + b.succ by omega]
          rw [show a.succ + b.succ = a + b.succ + 1 by omega, pow_succ] at h
          omega
        rcases ihb B hb with ⟨K,hK,hc⟩ | ⟨K,hK,hc⟩
        · exact Or.inl ⟨K,hK.trans hB,hc⟩
        · refine Or.inr ⟨insert x K, insert_subset hx (hK.trans hB), hc.insert ?_⟩
          intro y hy
          obtain ⟨hy',hny⟩ := mem_filter.mp (hK hy)
          exact (G.compl_adj x y).mpr ⟨(mem_erase.mp hy').1.symm,hny⟩

private def Good (a b : ℕ) : Set ℕ :=
  {n | ∀ G : SimpleGraph (Fin n), completeGraph (Fin a) ⊑ G ∨ completeGraph (Fin b) ⊑ Gᶜ}

private theorem pow_mem_good (a b : ℕ) : 2 ^ (a + b) ∈ Good a b := by
  intro G
  rcases finite_ramsey G univ a b (by simp) with ⟨_,_,h⟩ | ⟨_,_,h⟩
  · exact Or.inl ((not_cliqueFree_iff_top_isContained _).mp h.not_cliqueFree)
  · exact Or.inr ((not_cliqueFree_iff_top_isContained _).mp h.not_cliqueFree)

theorem ramsey_le (a b : ℕ) : R(a,b) ≤ 2 ^ (a + b) :=
  Nat.sInf_le (pow_mem_good a b)

private theorem ramsey_good (a b : ℕ) : R(a,b) ∈ Good a b :=
  Nat.sInf_mem ⟨_,pow_mem_good a b⟩

private theorem lift_clique {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V ↪ W) (hf : ∀ x y, G.Adj x y → H.Adj (f x) (f y))
    {K : Finset V} {k : ℕ} (hc : G.IsNClique k K) : H.IsNClique k (K.map f) := by
  refine ⟨?_, (card_map _).trans hc.card_eq⟩
  intro x hx y hy hxy
  obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
  exact hf u v (hc.isClique hu hv (fun h => hxy (congrArg f h)))

/-- Ramsey extraction on an arbitrary finite subset, including equality at
the exact minimum in the Formal Conjectures definition. -/
theorem ramsey {V : Type} (G : SimpleGraph V) (s : Finset V) (k l : ℕ)
    (h : R(k,l) ≤ s.card) :
    (∃ K ⊆ s, G.IsNClique k K) ∨ (∃ K ⊆ s, Gᶜ.IsNClique l K) := by
  classical
  obtain ⟨S,hs,hS⟩ := exists_subset_card_eq h
  let e : Fin R(k,l) ↪ V :=
    (equivFinOfCardEq hS).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have he (K : Finset (Fin R(k,l))) : K.map e ⊆ s := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact hs ((equivFinOfCardEq hS).symm i).property
  rcases ramsey_good k l (G.comap e) with hred | hblue
  · have hc := hred.not_cliqueFree
    unfold CliqueFree at hc
    obtain ⟨K,hK⟩ := not_forall.mp hc
    exact Or.inl ⟨K.map e,he _,lift_clique e (fun _ _ h => h) (not_not.mp hK)⟩
  · have hc := hblue.not_cliqueFree
    unfold CliqueFree at hc
    obtain ⟨K,hK⟩ := not_forall.mp hc
    refine Or.inr ⟨K.map e,he _,lift_clique e ?_ (not_not.mp hK)⟩
    intro x y hxy
    have hn := ((G.comap e).compl_adj x y).mp hxy
    exact (G.compl_adj _ _).mpr ⟨fun heq => hn.1 (e.injective heq),hn.2⟩

theorem ramsey_pos (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : 0 < R(a,b) := by
  by_contra hn
  rcases ramsey (⊥ : SimpleGraph (Fin 0)) univ a b (by omega) with
    ⟨K,_,hc⟩ | ⟨K,_,hc⟩
  · have h := hc.card_eq ▸ K.card_le_univ
    simp only [Fintype.card_fin] at h
    omega
  · have h := hc.card_eq ▸ K.card_le_univ
    simp only [Fintype.card_fin] at h
    omega

/-- A coloring just below the threshold has neither forbidden clique. -/
theorem critical (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∃ H : SimpleGraph (Fin (R(a,b) - 1)), H.CliqueFree a ∧ Hᶜ.CliqueFree b := by
  have hn : R(a,b) - 1 ∉ Good a b := by
    intro h
    have hl : R(a,b) ≤ R(a,b) - 1 := Nat.sInf_le h
    have := ramsey_pos a b ha hb
    omega
  change ¬ ∀ H : SimpleGraph (Fin (R(a,b) - 1)),
    completeGraph (Fin a) ⊑ H ∨ completeGraph (Fin b) ⊑ Hᶜ at hn
  obtain ⟨H,hH⟩ := not_forall.mp hn
  refine ⟨H,?_,?_⟩
  · by_contra h
    exact hH (Or.inl ((not_cliqueFree_iff_top_isContained _).mp h))
  · by_contra h
    exact hH (Or.inr ((not_cliqueFree_iff_top_isContained _).mp h))

/-- Extend a critical coloring by a red clique. All cross edges are blue. -/
private def pad {r : ℕ} (n : ℕ) (H : SimpleGraph (Fin r)) : SimpleGraph (Fin n) where
  Adj x y :=
    (∃ (hx : x.val < r) (hy : y.val < r), H.Adj ⟨x.val,hx⟩ ⟨y.val,hy⟩) ∨
    (r ≤ x.val ∧ r ≤ y.val ∧ x ≠ y)
  symm := by
    constructor
    rintro x y (⟨hx,hy,h⟩ | ⟨hx,hy,h⟩)
    · exact Or.inl ⟨hy,hx,h.symm⟩
    · exact Or.inr ⟨hy,hx,h.symm⟩
  loopless := by
    constructor
    rintro x (⟨_,_,h⟩ | ⟨_,_,h⟩)
    · exact h.ne rfl
    · exact h rfl

private theorem restrict_clique {r n t : ℕ} {K : Finset (Fin n)}
    {H : SimpleGraph (Fin r)} (hfree : H.CliqueFree t)
    (hcard : K.card = t) (hsmall : ∀ x ∈ K, x.val < r)
    (hpair : ∀ x (hx : x ∈ K) y (hy : y ∈ K), x ≠ y →
      H.Adj ⟨x.val,hsmall x hx⟩ ⟨y.val,hsmall y hy⟩) : False := by
  let e : K ↪ Fin r :=
    ⟨fun x => ⟨x.val.val,hsmall x.val x.property⟩,
      fun _ _ h => Subtype.ext (Fin.ext (congrArg (@Fin.val r) h))⟩
  refine hfree (K.attach.map e) ⟨?_,by rw [card_map,card_attach,hcard]⟩
  intro x hx y hy hxy
  obtain ⟨u,_,rfl⟩ := mem_map.mp hx
  obtain ⟨v,_,rfl⟩ := mem_map.mp hy
  exact hpair u.val u.property v.val v.property (fun h => hxy (congrArg e (Subtype.ext h)))

private theorem pad_no_red {r n t : ℕ} {H : SimpleGraph (Fin r)}
    (hfree : H.CliqueFree t) {K : Finset (Fin n)} (hred : (pad n H).IsNClique t K)
    {x : Fin n} (hx : x ∈ K) : r ≤ x.val := by
  by_contra! h
  have ha (y) (hy : y ∈ K) : y.val < r := by
    by_cases hxy : x = y
    · exact hxy ▸ h
    rcases hred.isClique hx hy hxy with ⟨_,h',_⟩ | ⟨h',_⟩
    · exact h'
    · exact (not_le.mpr h h').elim
  refine restrict_clique hfree hred.card_eq ha ?_
  intro y hy z hz hyz
  rcases hred.isClique hy hz hyz with ⟨_,_,hadj⟩ | ⟨h',_⟩
  · exact hadj
  · exact (not_le.mpr (ha y hy) h').elim

private theorem pad_no_blue {r n t : ℕ} {H : SimpleGraph (Fin r)}
    (hfree : Hᶜ.CliqueFree (t-1)) {K : Finset (Fin n)}
    (hblue : (pad n H)ᶜ.IsNClique t K) (hpos : 0 < t) : False := by
  obtain ⟨x,hx,hsmall⟩ : ∃ x ∈ K, ∀ y ∈ K.erase x, y.val < r := by
    by_cases he : ∃ x ∈ K, r ≤ x.val
    · obtain ⟨x,hx,hx'⟩ := he
      refine ⟨x,hx,?_⟩
      intro y hy
      obtain ⟨hyx,hy'⟩ := mem_erase.mp hy
      by_contra! h
      exact (((pad n H).compl_adj y x).mp (hblue.isClique hy' hx hyx)).2
        (Or.inr ⟨h,hx',hyx⟩)
    · obtain ⟨x,hx⟩ := card_pos.mp (hblue.card_eq.symm ▸ hpos)
      exact ⟨x,hx,fun y hy => lt_of_not_ge fun h => he ⟨y,(mem_erase.mp hy).2,h⟩⟩
  have hc := hblue.erase_of_mem hx
  refine restrict_clique hfree hc.card_eq hsmall ?_
  intro y hy z hz hyz
  refine (H.compl_adj _ _).mpr ⟨fun h => hyz (Fin.ext (congrArg (@Fin.val r) h)),?_⟩
  intro hadj
  exact (((pad n H).compl_adj y z).mp (hc.isClique hy hz hyz)).2
    (Or.inl ⟨_,_,hadj⟩)

/-- The total coverage is a multiple of the clique size. -/
theorem packed_card {t n : ℕ} {G : SimpleGraph (Fin n)} {P : Finset (Finset (Fin n))}
    (hd : (P : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hc : ∀ K ∈ P, G.IsNClique t K ∨ Gᶜ.IsNClique t K) :
    (P.biUnion id).card = P.card * t := by
  rw [card_biUnion hd]
  exact sum_const_nat (fun K hK => (hc K hK).elim (·.card_eq) (·.card_eq))

/-- For every coloring size at least the order of the critical graph, the
exceptional block forces at least the claimed, congruence-rounded remainder. -/
theorem lower {t n b : ℕ} (ht : 3 ≤ t) (hn : R(t,t-1) - 1 ≤ n)
    (h : CanLeave t n b) : erdos_1015.answer t n ≤ b := by
  classical
  let r := R(t,t-1) - 1
  obtain ⟨H,hred,hblue⟩ := critical t (t-1) (by omega) (by omega)
  obtain ⟨P,hd,hc,hb⟩ := h (pad n H)
  let S := P.biUnion id
  have hlarge (x : Fin n) (hx : x ∈ S) : r ≤ x.val := by
    obtain ⟨K,hK,hxK⟩ := mem_biUnion.mp hx
    rcases hc K hK with hK' | hK'
    · exact pad_no_red hred hK' hxK
    · exact (pad_no_blue hblue hK' (by omega)).elim
  let e : Fin r ↪ Fin n := Fin.castLEEmb hn
  have hdisj : Disjoint (univ.map e) S := by
    refine disjoint_left.mpr ?_
    intro x hx hxs
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact (not_le.mpr i.isLt) (hlarge _ hxs)
  have hsum := (univ.map e ∪ S).card_le_univ
  rw [card_union_of_disjoint hdisj,card_map,card_univ,Fintype.card_fin,
    Fintype.card_fin] at hsum
  have hcard : S.card = P.card * t := packed_card hd hc
  have heq : n - r = (n - r - S.card) + P.card * t := by omega
  change r + (n - r) % t ≤ b
  rw [heq,Nat.add_mul_mod_self_right]
  have := Nat.mod_le (n - r - S.card) t
  change n - S.card ≤ b at hb
  omega

end Erdos1015

#print axioms Erdos1015.ramsey
#print axioms Erdos1015.ramsey_le
#print axioms Erdos1015.lower
