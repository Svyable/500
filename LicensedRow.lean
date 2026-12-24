/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import JSP000704.Sifted
public import Mathlib.Data.Nat.Dist
public import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# Restricted Romanoff rows on the licensed sieve

This is the first independent analytic replacement slice for the #16 linear
thinning proof. The singular factor comes from the Apache-2.0 #851 donor
(haoruilee, pinned in the provenance file); fixed-modulus PNT is in Mathlib.
The old plby proof library is not imported. The finite row accounting below
does not yet prove Escape.rowEnergy: its asymptotic cutoff and diagonal
estimates must still be attached.
-/

@[expose] public noncomputable section

open Filter Finset
open scoped BigOperators Nat Topology Classical

namespace LicensedRomanoff

def singular (W z h : ℕ) : ℝ :=
  ∏ p ∈ (Ioc W z).filter (fun p => p.Prime ∧ p ∣ 2 ^ h - 1),
    (1 + (1 : ℝ) / ((p : ℝ) - 1))

theorem singular_nonneg (W z h : ℕ) : 0 ≤ singular W z h := by
  unfold singular
  apply Finset.prod_nonneg
  intro p hp
  have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.1.two_le
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  exact add_nonneg zero_le_one (div_nonneg zero_le_one (by linarith))

/-- Split the two sides of the fixed exponent: the partner gap occurs at
most once on each side. -/
theorem row_sum_le (W z J k : ℕ) (hk : k < J) :
    ∑ l ∈ (range J).erase k, singular W z (Nat.dist k l) ≤
      2 * ∑ h ∈ Ico 1 J, singular W z h := by
  have hlow : (∑ l ∈ (range J).erase k with l < k,
      singular W z (Nat.dist k l)) = ∑ h ∈ Ioc 0 k, singular W z h := by
    apply Finset.sum_bij (fun l _ => k - l)
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_erase] at hl
      simp only [Finset.mem_Ioc]
      omega
    · intro l₁ hl₁ l₂ hl₂ he
      simp only [Finset.mem_filter, Finset.mem_erase] at hl₁ hl₂
      omega
    · intro h hh
      simp only [Finset.mem_Ioc] at hh
      refine ⟨k-h, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
        omega
      · omega
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_erase] at hl
      rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hl.2.le]
  have hupp : (∑ l ∈ (range J).erase k with ¬ l < k,
      singular W z (Nat.dist k l)) =
      ∑ h ∈ Ioc 0 (J-1-k), singular W z h := by
    apply Finset.sum_bij (fun l _ => l-k)
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hl
      simp only [Finset.mem_Ioc]
      omega
    · intro l₁ hl₁ l₂ hl₂ he
      simp only [Finset.mem_filter, Finset.mem_erase] at hl₁ hl₂
      omega
    · intro h hh
      simp only [Finset.mem_Ioc] at hh
      refine ⟨k+h, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
        omega
      · omega
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_erase] at hl
      rw [Nat.dist_eq_sub_of_le (by omega : k ≤ l)]
  have hs1 : Ioc 0 k ⊆ Ico 1 J := by
    intro h hh
    simp only [Finset.mem_Ioc, Finset.mem_Ico] at hh ⊢
    omega
  have hs2 : Ioc 0 (J-1-k) ⊆ Ico 1 J := by
    intro h hh
    simp only [Finset.mem_Ioc, Finset.mem_Ico] at hh ⊢
    omega
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hs1
    (fun i _ _ => singular_nonneg W z i)
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg hs2
    (fun i _ _ => singular_nonneg W z i)
  calc
    _ = (∑ l ∈ (range J).erase k with l < k, singular W z (Nat.dist k l)) +
        ∑ l ∈ (range J).erase k with ¬ l < k, singular W z (Nat.dist k l) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    _ = (∑ h ∈ Ioc 0 k, singular W z h) + ∑ h ∈ Ioc 0 (J-1-k), singular W z h := by
      rw [hlow, hupp]
    _ ≤ _ := by linarith

/-- The licensed Romanoff tail theorem supplies a uniform bound for every
row, not merely a double average over all exponents. -/
theorem exists_uniform_row_bound :
    ∃ W₀ : ℕ, 2 ≤ W₀ ∧ ∀ W z J k : ℕ, W₀ ≤ W → k < J →
      ∑ l ∈ (range J).erase k, singular W z (Nat.dist k l) ≤ 4 * (J : ℝ) := by
  obtain ⟨W₀, hW₀, hrom⟩ := JSP000704.exists_romanoff_tail_cutoff
    (η := (1 : ℝ)) (by norm_num)
  refine ⟨W₀, hW₀, ?_⟩
  intro W z J k hW hk
  have hJ : 0 < (J : ℝ) := by exact_mod_cast (show 0 < J by omega)
  have hr := hrom W z J hW (by omega : 1 ≤ J)
  change (∑ h ∈ Ico 1 J, singular W z h) / (J : ℝ) ≤ 1 + 1 at hr
  have hh := (div_le_iff₀ hJ).mp hr
  have hrow := row_sum_le W z J k hk
  linarith

/-- Fixed finite row accounting: diagonal priced separately, other pairs
priced by their actual singular factors. This is the exact interface of
the analytic cutoff argument. -/
theorem row_cost {J k : ℕ} {X V rem diag : ℝ} (hk : k < J)
    (hX : 0 ≤ X) (hrem : 0 ≤ rem)
    (C S : ℕ → ℝ)
    (hdiag : C k ≤ diag)
    (hoff : ∀ l ∈ (range J).erase k, C l ≤ 2 * X * V^2 * S l + rem)
    (hs : ∑ l ∈ (range J).erase k, S l ≤ 4 * (J : ℝ)) :
    (J : ℝ) * ∑ l ∈ range J, C l ≤
      (J : ℝ) * diag + 8 * X * ((J : ℝ) * V)^2 + (J : ℝ)^2 * rem := by
  have hk' : k ∈ range J := mem_range.mpr hk
  have hcard : (((range J).erase k).card : ℝ) ≤ J := by
    have h1 := Finset.card_erase_le (s := range J) (a := k)
    have h2 : (range J).card = J := Finset.card_range J
    exact_mod_cast h1.trans h2.le
  have hJ : 0 ≤ (J : ℝ) := Nat.cast_nonneg _
  have hV : 0 ≤ 2 * X * V^2 := by positivity
  have hother : ∑ l ∈ (range J).erase k, C l ≤
      2 * X * V^2 * (4 * (J : ℝ)) + (J : ℝ) * rem := by
    calc
      _ ≤ ∑ l ∈ (range J).erase k, (2 * X * V^2 * S l + rem) :=
        Finset.sum_le_sum hoff
      _ = 2 * X * V^2 * (∑ l ∈ (range J).erase k, S l) +
          (((range J).erase k).card : ℝ) * rem := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hs hV)
        (mul_le_mul_of_nonneg_right hcard hrem)
  have hsplit := Finset.add_sum_erase (range J) C hk'
  rw [← hsplit]
  calc
    _ ≤ (J : ℝ) * (diag + (2 * X * V^2 * (4 * (J : ℝ)) + (J : ℝ) * rem)) :=
      mul_le_mul_of_nonneg_left (add_le_add hdiag hother) hJ
    _ = _ := by ring

/-- Pin the two licensed analytic inputs at the same Mathlib revision. -/
example {q a : ℕ} [NeZero q] (ha : a.Coprime q) :
    Tendsto (fun x : ℝ ↦
      (((Ioc 0 ⌊x⌋₊).filter (fun p => p.Prime ∧ p ≡ a [MOD q])).card : ℝ)
        * Real.log x / x) atTop (𝓝 ((Nat.totient q : ℝ)⁻¹)) :=
  Nat.tendsto_card_prime_modEq_mul_log_div_atTop ha

end LicensedRomanoff

#print axioms JSP000704.card_sifted_2d_upper
#print axioms JSP000704.exists_romanoff_tail_cutoff
#print axioms Nat.tendsto_card_prime_modEq_mul_log_div_atTop
#print axioms LicensedRomanoff.exists_uniform_row_bound
#print axioms LicensedRomanoff.row_cost
