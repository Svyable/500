/-
Copyright 2026 Sven Hardy Benson.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Ramsey
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The three growth variants of Erdős 1015

A counting proof of the standard two-colour Ramsey lower bound, followed
by the critical coloring obstruction. The upper bound uses greedy removal
and works for every graph order, including orders below the main theorem's
threshold. The statements follow Formal Conjectures, Erdős 1015.
-/

namespace Erdos1015

open SimpleGraph Finset Filter

/-- There are at most two choices for the colour of a monochromatic clique.
Once that colour is fixed, all its internal edges can be omitted. -/
private theorem fixed_card {E : Type} [Fintype E] [DecidableEq E] (S : Finset E) (c : Bool) :
    (univ.filter (fun f : E → Bool => ∀ e ∈ S, f e = c)).card ≤
      2 ^ (Fintype.card E - S.card) := by
  classical
  have he : 2 ^ (Fintype.card E - S.card) =
      (univ : Finset (↥Sᶜ → Bool)).card := by
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, card_compl]
  rw [he]
  refine card_le_card_of_injOn (fun f (e : ↥Sᶜ) => f e.val) (fun _ _ => mem_univ _) ?_
  intro f hf g hg h
  funext e
  by_cases he : e ∈ S
  · exact ((mem_filter.mp hf).2 e he).trans ((mem_filter.mp hg).2 e he).symm
  · exact congrFun h ⟨e, mem_compl.mpr he⟩

private def coloring {n : ℕ} (f : Sym2 (Fin n) → Bool) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ f s(x,y) = true
  symm := by
    constructor
    intro x y h
    exact ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- First moment bound. Including the diagonal in the sample space gives
every simple graph the same multiplicity, so no loop choices enter the bound. -/
theorem ramsey_count {k n : ℕ} (h : 2 * n.choose k < 2 ^ (k.choose 2)) :
    n < classicalRamsey (k+1) k := by
  classical
  by_contra! hn
  let E := Sym2 (Fin n)
  let M := Fintype.card E
  let J := (univ : Finset Bool) ×ˢ (univ : Finset (Fin n)).powersetCard k
  let edges := fun K : Finset (Fin n) => K.offDiag.image Sym2.mk.uncurry
  let bad := fun j : Bool × Finset (Fin n) =>
    univ.filter (fun f : E → Bool => ∀ e ∈ edges j.2, f e = j.1)
  have cover : (univ : Finset (E → Bool)) ⊆ J.biUnion bad := by
    intro f _
    obtain ⟨K,c,hK,hc⟩ : ∃ (K : Finset (Fin n)) (c : Bool),
        K.card = k ∧ ∀ x ∈ K, ∀ y ∈ K, x ≠ y → f s(x,y) = c := by
      rcases ramsey (coloring f) univ (k+1) k (by simpa using hn) with
        ⟨L,_,hL⟩ | ⟨L,_,hL⟩
      · obtain ⟨K,hK,hc⟩ := exists_subset_card_eq
          (show k ≤ L.card by rw [hL.card_eq]; omega)
        exact ⟨K,true,hc,fun _ hx _ hy hxy => (hL.isClique (hK hx) (hK hy) hxy).2⟩
      · refine ⟨L,false,hL.card_eq,?_⟩
        intro x hx y hy hxy
        have hb := (((coloring f).compl_adj x y).mp (hL.isClique hx hy hxy)).2
        exact Bool.eq_false_iff.mpr (fun ht => hb ⟨hxy,ht⟩)
    refine mem_biUnion.mpr ⟨(c,K),
      mem_product.mpr ⟨mem_univ _,mem_powersetCard.mpr ⟨subset_univ _,hK⟩⟩,
      mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro e he
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp he
    obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hxy
    exact hc x hx y hy hne
  have hbound : 2 ^ M ≤ 2 * n.choose k * 2 ^ (M - k.choose 2) := by
    calc
      2 ^ M = (univ : Finset (E → Bool)).card := by
        rw [card_univ,Fintype.card_fun,Fintype.card_bool]
      _ ≤ (J.biUnion bad).card := card_le_card cover
      _ ≤ ∑ j ∈ J, (bad j).card := card_biUnion_le
      _ ≤ ∑ _j ∈ J, 2 ^ (M - k.choose 2) := by
        apply sum_le_sum
        intro j hj
        have hc : j.2.card = k := (mem_powersetCard.mp (mem_product.mp hj).2).2
        have he : (edges j.2).card = k.choose 2 := by
          unfold edges
          rw [Sym2.card_image_offDiag,hc]
        rw [← he]
        exact fixed_card (edges j.2) j.1
      _ = 2 * n.choose k * 2 ^ (M - k.choose 2) := by
        rw [sum_const, smul_eq_mul]
        unfold J
        rw [card_product,card_powersetCard,card_univ,Fintype.card_bool,card_univ,Fintype.card_fin]
  have hdim : k.choose 2 ≤ M := by
    obtain ⟨j,hj,_⟩ := mem_biUnion.mp (cover (mem_univ (fun _ => false)))
    have hc : j.2.card = k := (mem_powersetCard.mp (mem_product.mp hj).2).2
    have he := (j.2.offDiag.image Sym2.mk.uncurry).card_le_univ
    rwa [Sym2.card_image_offDiag,hc] at he
  have hall := hbound.trans_lt (Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos (by decide)))
  rw [← pow_add,Nat.add_sub_of_le hdim] at hall
  exact (lt_irrefl _ hall)

/-- An explicit subsequence retaining the exponential base √2. -/
theorem ramsey_exponential {m : ℕ} (hm : 1 ≤ m) :
    2 ^ m < classicalRamsey (2*m+3) (2*m+2) := by
  apply ramsey_count
  calc
    _ ≤ 2 * (2 ^ m) ^ (2*m+2) := Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)
    _ = 2 ^ (m * (2*m+2) + 1) := by rw [← pow_mul, pow_succ 2 (m * (2*m+2)), mul_comm]
    _ < 2 ^ ((2*m+2).choose 2) := by
      apply Nat.pow_lt_pow_right (by decide)
      rw [Nat.choose_two_right,show 2*m+2-1 = 2*m+1 by omega]
      have he : (2*m+2)*(2*m+1) = 2*(m*(2*m+2)+m+1) := by ring
      omega

/-- The finite obstruction already gives an exponential lower bound
without requiring the eventual formula. -/
theorem exponential {m : ℕ} (hm : 1 ≤ m) :
    ∀ᶠ n in atTop, 2 ^ m ≤ f (2*m+3) n := by
  let t := 2*m+3
  refine eventually_atTop.mpr ⟨classicalRamsey t (t-1) - 1,?_⟩
  intro n hn
  have htriv : CanLeave t n n := fun _ => ⟨∅, by simp, by simp, by simp⟩
  have h := lower (t := t) (by unfold t; omega) hn
    (Nat.sInf_mem (s := {b | CanLeave t n b}) ⟨n,htriv⟩)
  apply le_trans _ h
  unfold erdos_1015.answer
  have hr : 2 ^ m < classicalRamsey t (t-1) := ramsey_exponential hm
  omega

theorem erdos_1015.variants.linear :
    ¬ ∃ C : ℝ, ∀ t ≥ 1, ∀ᶠ n in atTop, (f t n : ℝ) ≤ C * t := by
  rintro ⟨C,hC⟩
  obtain ⟨m,hm⟩ := exists_nat_gt (max (7*C) 1)
  have hmC : 7*C < (m : ℝ) := lt_of_le_of_lt (le_max_left ..) hm
  have hm1 : (1 : ℝ) < m := lt_of_le_of_lt (le_max_right ..) hm
  have hm' : 1 < m := by exact_mod_cast hm1
  obtain ⟨n,hn,hf⟩ := ((exponential (m := 2*m) (by omega)).and
    (hC (2*(2*m)+3) (by omega))).exists
  have hpow : (m : ℝ) < 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self
  have hsq : (m : ℝ) ^ 2 < 2 ^ (2*m) := by
    rw [Nat.mul_comm,pow_mul]
    exact pow_lt_pow_left₀ hpow (by positivity) (by decide)
  have hcast : (2 : ℝ) ^ (2*m) ≤ f (2*(2*m)+3) n := by exact_mod_cast hn
  have hmul := mul_lt_mul_of_pos_right hmC (show 0 < 4*(m : ℝ)+3 by positivity)
  have hlt := hsq.trans_le (hcast.trans hf)
  push_cast at hlt
  nlinarith

theorem erdos_1015.variants.root :
    ¬ ∀ ε > (0 : ℝ), ∀ᶠ t : ℕ in atTop, ∀ᶠ n in atTop,
      (f t n : ℝ) ^ (1 / (t : ℝ)) ≤ 1 + ε := by
  intro h
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.mp (h (1/10) (by norm_num))
  let m := m₀ + 1
  let t := 2*m+3
  have hm : 1 ≤ m := by unfold m; omega
  have ht : 0 < t := by unfold t; omega
  obtain ⟨n,hn,hf⟩ := ((exponential hm).and
    (hm₀ t (by unfold t m; omega))).exists
  have hcast : (2 : ℝ) ^ m ≤ f t n := by exact_mod_cast hn
  have hup := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) hf t
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),
    div_mul_cancel₀ _ (show (t : ℝ) ≠ 0 by positivity), Real.rpow_one] at hup
  have hs : (1 + 1/10 : ℝ) ^ t < 2 ^ m := by
    calc
      _ ≤ (1 + 1/10 : ℝ) ^ (5*m) :=
        pow_le_pow_right₀ (by norm_num) (by unfold t; omega)
      _ < _ := by
        rw [pow_mul]
        exact pow_lt_pow_left₀ (by norm_num) (by positivity) (by omega)
  exact hs.not_ge (hcast.trans hup)

/-- Greedily remove one clique at a time to leave fewer than the diagonal
Ramsey number, for any positive t and any graph order. -/
theorem greedy {t n : ℕ} (ht : 1 ≤ t) : f t n < classicalRamsey t t := by
  classical
  have h : CanLeave t n (classicalRamsey t t - 1) := by
    intro G
    suffices hpack : ∀ S : Finset (Fin n), ∃ P : Finset (Finset (Fin n)),
        (P : Set (Finset (Fin n))).PairwiseDisjoint id ∧
        (∀ K ∈ P, G.IsNClique t K ∨ Gᶜ.IsNClique t K) ∧ P.biUnion id ⊆ S ∧
        S.card - (P.biUnion id).card ≤ classicalRamsey t t - 1 by
      obtain ⟨P,hd,hc,_,hb⟩ := hpack univ
      exact ⟨P,hd,hc,by simpa using hb⟩
    intro S
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases hs : classicalRamsey t t ≤ S.card
      · obtain ⟨K,hK,hc⟩ : ∃ K ⊆ S, G.IsNClique t K ∨ Gᶜ.IsNClique t K := by
          rcases ramsey G S _ _ hs with ⟨K,hK,hc⟩ | ⟨K,hK,hc⟩
          · exact ⟨K,hK,Or.inl hc⟩
          · exact ⟨K,hK,Or.inr hc⟩
        have hcard : K.card = t := hc.elim (·.card_eq) (·.card_eq)
        have hne : K.Nonempty := card_pos.mp (by omega)
        obtain ⟨P,hd,hc',hp,hb⟩ := ih (S \ K) (sdiff_ssubset hK hne)
        have hdis := (subset_sdiff.mp hp).2.symm
        refine ⟨insert K P,?_,?_,?_,?_⟩
        · rw [coe_insert]
          refine hd.insert fun L hL _ => ?_
          exact hdis.mono_right (fun x hx => mem_biUnion.mpr ⟨L,hL,hx⟩)
        · intro L hL
          rcases mem_insert.mp hL with rfl | hL'
          · exact hc
          · exact hc' L hL'
        · rw [biUnion_insert]
          exact union_subset hK (hp.trans sdiff_subset)
        · rw [biUnion_insert,id_eq,card_union_of_disjoint hdis, ← Nat.sub_sub]
          rwa [card_sdiff_of_subset hK] at hb
      · exact ⟨∅,by simp,by simp,by simp,by simp; omega⟩
  have hle : f t n ≤ classicalRamsey t t - 1 := Nat.sInf_le (s := {b | CanLeave t n b}) h
  have hr := ramsey_pos t t ht ht
  omega

theorem erdos_1015.variants.upper :
    ∃ C : ℝ, ∀ t ≥ 1, ∀ᶠ n in atTop, (f t n : ℝ) ≤ C * 4 ^ t := by
  refine ⟨1,fun t ht => Eventually.of_forall fun n => ?_⟩
  have h := (greedy (n := n) ht).le.trans (ramsey_le t t)
  rw [← two_mul,pow_mul] at h
  rw [one_mul]
  exact_mod_cast h

end Erdos1015

#print axioms Erdos1015.ramsey_count
#print axioms Erdos1015.ramsey_exponential
#print axioms Erdos1015.exponential
#print axioms Erdos1015.greedy
#print axioms Erdos1015.erdos_1015.variants.linear
#print axioms Erdos1015.erdos_1015.variants.root
#print axioms Erdos1015.erdos_1015.variants.upper
