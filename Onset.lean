/-
Copyright 2026 Sven Hardy Benson.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Upper
public import Variants

@[expose] public section

/-!
# Onset of the exact Erdős 1015 formula

The least threshold is measured for the precise natural-number formula in
Formal Conjectures, including its convention below R(t,t−1) − 1.
-/

namespace Erdos1015

open SimpleGraph Finset

noncomputable def onset (t : ℕ) : ℕ :=
  sInf {n | ∀ m ≥ n, f t m = erdos_1015.answer t m}

private theorem eventual_set {t : ℕ} (ht : 3 ≤ t) :
    {n | ∀ m ≥ n, f t m = erdos_1015.answer t m}.Nonempty := by
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp (erdos_1015 t ht)
  exact ⟨n, hn⟩

theorem onset_spec {t : ℕ} (ht : 3 ≤ t) :
    ∀ m ≥ onset t, f t m = erdos_1015.answer t m :=
  Nat.sInf_mem (eventual_set ht)

theorem onset_lower {t : ℕ} (ht : 3 ≤ t) :
    classicalRamsey t (t - 1) - 1 ≤ onset t := by
  have h : f t (onset t) ≤ onset t :=
    Nat.sInf_le (s := {b | CanLeave t (onset t) b})
      (show CanLeave t (onset t) (onset t) from fun _ => ⟨∅, by simp, by simp, by simp⟩)
  rw [onset_spec ht _ le_rfl] at h
  exact (Nat.le_add_right _ _).trans h

/-- A uniform lower bound covering even and odd t. -/
theorem onset_exponential_lower {t : ℕ} (ht : 5 ≤ t) :
    2 ^ ((t - 3) / 2) ≤ onset t := by
  let m := (t - 3) / 2
  have hm : 1 ≤ m := by unfold m; omega
  have h : classicalRamsey (2*m+3) (2*m+2) ≤ classicalRamsey t (t-1) := by
    by_contra! hf
    obtain ⟨G, hr, hb⟩ := critical (2*m+3) (2*m+2) (by omega) (by omega)
    rcases ramsey G univ t (t-1) (by rw [card_univ, Fintype.card_fin]; omega)
      with ⟨K, _, hK⟩ | ⟨K, _, hK⟩
    · obtain ⟨L, hL, hl⟩ := exists_subset_card_eq
        (show 2*m+3 ≤ K.card by rw [hK.card_eq]; unfold m; omega)
      exact hr L ⟨hK.isClique.subset (coe_subset.mpr hL), hl⟩
    obtain ⟨L, hL, hl⟩ := exists_subset_card_eq
      (show 2*m+2 ≤ K.card by rw [hK.card_eq]; unfold m; omega)
    exact hb L ⟨hK.isClique.subset (coe_subset.mpr hL), hl⟩
  have := (ramsey_exponential hm).trans_le h
  apply le_trans _ (onset_lower (by omega : 3 ≤ t))
  change 2 ^ m ≤ _
  omega

/-- A single term of the weighted binomial expansion. -/
theorem choose_weight {t : ℕ} (ht : 3 ≤ t) :
    4 * (2^(t+t) * (3*t-2).choose (t-1)) ≤ 27^t := by
  let a := 3*t-2
  let b := t-1
  have he : (27 : ℕ)^t = (1 + 2 : ℕ)^a * 9 := by
    rw [show 27 = (1 + 2 : ℕ)^3 by decide, ← pow_mul,
      show 3*t = a+2 by unfold a; omega, pow_add, show (1 + 2 : ℕ)^2 = 9 by decide]
  have h : 2^(a-b) * a.choose b ≤ (1+2 : ℕ)^a := by
    rw [add_pow]
    simp only [Nat.cast_id]
    simpa only [one_pow, one_mul] using Finset.single_le_sum
      (f := fun i => (1 : ℕ)^i * 2^(a-i) * a.choose i)
      (fun i _ => Nat.zero_le _) (show b ∈ range (a+1) by rw [mem_range]; unfold a b; omega)
  rw [he, show t+t = (a-b)+1 by unfold a b; omega, pow_succ]
  change 4 * (2^(a-b) * 2 * a.choose b) ≤ _
  rw [show 4 * (2^(a-b) * 2 * a.choose b) = 2^(a-b) * a.choose b * 8 by ring]
  exact Nat.mul_le_mul h (by decide)

theorem power_slack {t : ℕ} (ht : 3 ≤ t) : 4 * (2^(t+t) * 2^(t+t)) ≤ 27^t := by
  rw [show 2^(t+t) = (4 : ℕ)^t by rw [← two_mul, pow_mul, show (2 : ℕ)^2 = 4 by decide], ← mul_pow]
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t _ ih =>
    rw [pow_succ, pow_succ 27, ← mul_assoc]
    exact Nat.mul_le_mul ih (by decide)

end Erdos1015

#print axioms Erdos1015.onset_spec
#print axioms Erdos1015.onset_lower
#print axioms Erdos1015.onset_exponential_lower
#print axioms Erdos1015.choose_weight
#print axioms Erdos1015.power_slack
