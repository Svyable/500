/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Sven Hardy Benson
-/
module

public import SplicingBudget
public import Mathlib.GroupTheory.Perm.Cycle.FixedProfile
import Mathlib.Tactic

/-!
# Exact acyclic chain-length profiles on a prescribed removed set

The PaperLib splicing interface from `SplicingBudget` has an additional
inverse construction: delete precisely the edges of a permutation whose
targets are retained. If every cycle was hit by the retained set, the
remaining partial bijection is acyclic. This transfers the consolidated
Mathlib fixed positive-return profile theorem to the exact chain budget.

The criterion differs from that of arbitrary permutation first returns:
the profile sum must equal, not merely be bounded by, the removed size.
-/
public section

open scoped BigOperators

namespace Equiv.Perm

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Delete the retained-arrival edges of a permutation whose every cycle
meets the retained complement. The partial bijection left behind is acyclic.
The proof uses the least backwards hitting time as a natural-valued rank. -/
theorem exists_acyclic_partialBij_of_saturation (A : Finset α) (p : Perm α)
    (hsat : p.returnSaturation Aᶜ = Finset.univ) :
    ∃ (T : Finset α) (f : T ≃ A), IsAcyclicPartialBij f ∧
      ∀ x : T, p x.val = (f x).val := by
  classical
  let T := A.map p.symm.toEmbedding
  have hm (x : α) : x ∈ T ↔ p x ∈ A := by
    change x ∈ A.map p.symm.toEmbedding ↔ p x ∈ A
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      simpa using hy
    · intro hx
      exact Finset.mem_map.mpr ⟨p x, hx, p.symm_apply_apply x⟩
  let f : T ≃ A := Equiv.subtypeEquiv p hm
  have he (x : T) : p x.val = (f x).val := rfl
  have hback (z : α) : ∃ n : ℕ, ((p⁻¹ : Perm α) ^ n) z ∈ Aᶜ := by
    have hz : z ∈ p.returnSaturation Aᶜ := by rw [hsat]; exact Finset.mem_univ _
    obtain ⟨x, hx, hcycle⟩ := (p.mem_returnSaturation Aᶜ z).mp hz
    obtain ⟨n, hn⟩ := hcycle.symm.inv.exists_nat_pow_eq
    exact ⟨n, hn.symm ▸ hx⟩
  let τ (z : α) := Nat.find (hback z)
  have hhit (z : α) : ((p⁻¹ : Perm α) ^ τ z) z ∈ Aᶜ := Nat.find_spec (hback z)
  have hstep (x y : α) (h : PartialBijStep f x y) : τ x < τ y := by
    obtain ⟨hx, hxy⟩ := h
    have heq : p x = y := (he ⟨x, hx⟩).trans hxy
    have hy : y ∈ A := hxy ▸ (f ⟨x, hx⟩).property
    have hp : 0 < τ y := by
      by_contra! hz
      have h0 : τ y = 0 := by omega
      have h := hhit y
      rw [h0, pow_zero, one_apply] at h
      exact (Finset.mem_compl.mp h) hy
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    have h := hhit y
    rw [hn, pow_succ, mul_apply, ← heq] at h
    have hh : ((p⁻¹ : Perm α) ^ n) x ∈ Aᶜ := by simpa using h
    have hle : τ x ≤ n := Nat.find_min' (hback x) hh
    omega
  refine ⟨T, f, ?_, he⟩
  intro x h
  have hl {x y : α} (hxy : Relation.TransGen (PartialBijStep f) x y) : τ x < τ y := by
    induction hxy with
    | single h => exact hstep _ _ h
    | tail _ h ih => exact ih.trans (hstep _ _ h)
  exact (Nat.lt_irrefl _) (hl h)

/-- Every nonnegative chain length profile on the prescribed complement is
realizable if and only if its exact budget equals the removed cardinality. -/
theorem exists_acyclic_chainProfile_iff (A : Finset α) (L : (Aᶜ : Finset α) → ℕ) :
    (∃ (T : Finset α) (f : T ≃ A) (hf : IsAcyclicPartialBij f),
      ∀ x : (Aᶜ : Finset α), chainExitTime f hf x.val = L x) ↔
      ∑ x, L x = A.card := by
  classical
  constructor
  · rintro ⟨T, f, hf, hL⟩
    calc
      _ = ∑ x : (Aᶜ : Finset α), chainExitTime f hf x.val :=
        Finset.sum_congr rfl (fun x _ => (hL x).symm)
      _ = _ := sum_chainExitTime_eq_card hf
  · intro hL
    have hsum : ∑ x : (Aᶜ : Finset α), (L x + 1) = Fintype.card α := by
      rw [Finset.sum_add_distrib, hL, ← Fintype.card_eq_sum_ones, Fintype.card_coe,
        Finset.card_compl]
      have := Finset.card_le_univ A
      omega
    obtain ⟨p, hp⟩ := (exists_firstReturnTime_iff Aᶜ (fun x => L x + 1)).mpr
      ⟨fun _ => Nat.succ_pos _, hsum.le⟩
    have hsat : p.returnSaturation Aᶜ = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_univ, ← p.sum_firstReturnTime_eq_card_saturation, hp, hsum]
    obtain ⟨T, f, hf, he⟩ := exists_acyclic_partialBij_of_saturation A p hsat
    refine ⟨T, f, hf, ?_⟩
    intro x
    have h := firstReturnTime_compl_eq_chainExitTime_add_one hf he x
    have hpx := congrFun hp x
    change p.firstReturnTime Aᶜ x = L x + 1 at hpx
    rw [hpx] at h
    exact Nat.add_right_cancel h.symm

/-- The long-chain bound is attained for every positive threshold and every
prescribed removed set with a nonempty retained complement. All leftover
budget is placed on an already-long chain, or on a single short chain when
the maximum is zero. -/
theorem exists_acyclic_chainTail_sharp (A : Finset α)
    (hS : (Aᶜ : Finset α).Nonempty) (ℓ : ℕ) (hℓ : 0 < ℓ) :
    ∃ (T : Finset α) (f : T ≃ A) (hf : IsAcyclicPartialBij f),
      (Finset.univ.filter (fun x : (Aᶜ : Finset α) => ℓ ≤ chainExitTime f hf x.val)).card =
        min (Aᶜ : Finset α).card (A.card / ℓ) := by
  classical
  let S := (Aᶜ : Finset α)
  let r := min S.card (A.card / ℓ)
  have hrS : r ≤ S.card := min_le_left _ _
  have hrA : r ≤ A.card / ℓ := min_le_right _ _
  have hfit : r * ℓ ≤ A.card := (Nat.le_div_iff_mul_le hℓ).mp hrA
  obtain ⟨U, _, hu⟩ := Finset.exists_subset_card_eq
    (show r ≤ (Finset.univ : Finset S).card by simpa)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : S, 0 < r → x₀ ∈ U := by
    by_cases hr : 0 < r
    · have hnon : U.Nonempty := Finset.card_pos.mp (hu.symm ▸ hr)
      obtain ⟨x, hx⟩ := hnon
      exact ⟨x, fun _ => hx⟩
    · obtain ⟨x, hx⟩ := hS
      exact ⟨⟨x, hx⟩, fun h => False.elim (hr h)⟩
  let D := A.card - r * ℓ
  let L (x : S) := (if x ∈ U then ℓ else 0) + (if x = x₀ then D else 0)
  have hsum : ∑ x, L x = A.card := by
    simp only [L, Finset.sum_add_distrib]
    have hbase : (∑ x : S, if x ∈ U then ℓ else 0) = r * ℓ := by
      have hfil : (Finset.univ : Finset S).filter (· ∈ U) = U := by
        ext x
        simp
      rw [← Finset.sum_filter, hfil, Finset.sum_const, nsmul_eq_mul, hu, Nat.cast_id]
    have hrest : (∑ x : S, if x = x₀ then D else 0) = D := by simp
    rw [hbase, hrest]
    dsimp [D]
    omega
  obtain ⟨T, f, hf, hL⟩ := (exists_acyclic_chainProfile_iff A L).mpr hsum
  refine ⟨T, f, hf, ?_⟩
  have hfilter : Finset.univ.filter (fun x : S => ℓ ≤ chainExitTime f hf x.val) = U := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hL x]
    by_cases hx : x ∈ U
    · simp [L, hx]
    · simp only [hx, iff_false, L, ite_false, zero_add]
      by_cases hxx : x = x₀
      · subst x
        have hr0 : r = 0 := by
          by_contra hne
          exact hx (hx₀ (Nat.pos_of_ne_zero hne))
        have hspos : 0 < S.card := Finset.card_pos.mpr hS
        have hsmall : A.card < ℓ := by
          by_contra! hh
          have hdiv : 1 ≤ A.card / ℓ :=
            (Nat.le_div_iff_mul_le hℓ).mpr (by simpa using hh)
          have hrp : 0 < r := by dsimp [r]; omega
          omega
        simpa [D, hr0] using (not_le_of_gt hsmall : ¬ ℓ ≤ A.card)
      · simp [hxx, hℓ.ne']
  rw [hfilter, hu]

/-- A zero tail is subject to an additional capacity restriction that does not
arise for general cycle walking, because acyclic splicing cannot hide
unallocated budget in cycles that miss the retained set. -/
theorem card_le_of_no_long_chains (A : Finset α) {T : Finset α} {f : T ≃ A}
    (hf : IsAcyclicPartialBij f) (ℓ : ℕ)
    (hshort : ∀ x : (Aᶜ : Finset α), chainExitTime f hf x.val < ℓ) :
    A.card ≤ (Aᶜ : Finset α).card * (ℓ - 1) := by
  rw [← sum_chainExitTime_eq_card hf]
  have h : (∑ x : (Aᶜ : Finset α), chainExitTime f hf x.val) ≤
      ∑ _x : (Aᶜ : Finset α), (ℓ - 1) :=
    Finset.sum_le_sum fun x _ => by have := hshort x; omega
  simpa using h

section ProfileControls

def scatteredRemoved : Finset (Fin 7) := {1,2,4,5,6}

/-- Unequal chain lengths, including a zero chain, on an explicitly scattered
removed set. No selected ambient completion or change of labels is required. -/
theorem scattered_chain_profile :
    ∃ (T : Finset (Fin 7)) (f : T ≃ scatteredRemoved) (hf : IsAcyclicPartialBij f),
      ∀ x : (scatteredRemovedᶜ : Finset (Fin 7)),
        chainExitTime f hf x.val = if x.val = 0 then 0 else 5 := by
  apply (exists_acyclic_chainProfile_iff scatteredRemoved
    (fun x => if x.val = 0 then 0 else 5)).mpr
  decide +kernel

/-- Removing the entire nonempty universe cannot yield an acyclic partial
bijection onto it. This is the empty-complement boundary of the profile law. -/
theorem no_acyclic_full_removal :
    ¬ ∃ (T : Finset (Fin 2)) (f : T ≃ (Finset.univ : Finset (Fin 2))),
      IsAcyclicPartialBij f := by
  rintro ⟨T, f, hf⟩
  have h := sum_chainExitTime_eq_card hf
  have hc : ((Finset.univ : Finset (Fin 2))ᶜ : Finset (Fin 2)) = ∅ := by simp
  have h0 : Fintype.card (((Finset.univ : Finset (Fin 2))ᶜ : Finset (Fin 2))) = 0 := by
    rw [hc]
    simp
  have : IsEmpty (((Finset.univ : Finset (Fin 2))ᶜ : Finset (Fin 2))) :=
    Fintype.card_eq_zero_iff.mp h0
  simp at h

end ProfileControls

end Equiv.Perm

#print axioms Equiv.Perm.exists_acyclic_partialBij_of_saturation
#print axioms Equiv.Perm.exists_acyclic_chainProfile_iff
#print axioms Equiv.Perm.exists_acyclic_chainTail_sharp
#print axioms Equiv.Perm.card_le_of_no_long_chains

#print axioms Equiv.Perm.scattered_chain_profile
#print axioms Equiv.Perm.no_acyclic_full_removal
