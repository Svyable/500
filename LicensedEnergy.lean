/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LicensedCutoff
public import LicensedSupply

/-!
# Licensed restricted Romanoff energy

The finite sieve is combined with its fixed dyadic cutoff and an exact
incidence count. These statements use the same exponent range and
strict prime gate as the original Escape.Bridge.
-/

@[expose] public noncomputable section

open Finset Filter
open scoped BigOperators Nat Topology Classical

namespace LicensedRomanoff

def powers (X n : ℕ) : Finset ℕ :=
  (range (Nat.log 2 X)).filter fun k => X < n - 2^k ∧ (n - 2^k).Prime

def RowEnergy : Prop := ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ k < Nat.log 2 X,
  (Nat.log 2 X : ℝ) * ∑ n ∈ (Ioc X (2*X)).filter (fun n => k ∈ powers X n),
    ((powers X n).card : ℝ) ≤ C * X

def Energy : Prop := ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
  (∑ n ∈ Ioc X (2*X), ((powers X n).card : ℝ)^2) ≤ C * X

private theorem row_count (X k : ℕ) (hk : k < Nat.log 2 X) :
    ∑ n ∈ (Ioc X (2*X)).filter (fun n => k ∈ powers X n),
      ((powers X n).card : ℝ) =
    ∑ l ∈ range (Nat.log 2 X), (pairCount X k l : ℝ) := by
  have he : (Ioc X (2*X)).filter (fun n => k ∈ powers X n) = event X k := by
    ext n
    simp [powers, event, hk]
  rw [he]
  calc
    _ = ∑ n ∈ event X k, ∑ l ∈ range (Nat.log 2 X),
      if X < n - 2^l ∧ (n - 2^l).Prime then (1:ℝ) else 0 := by
        apply sum_congr rfl
        intro n _
        rw [← Finset.sum_filter]
        simp [powers]
    _ = ∑ l ∈ range (Nat.log 2 X), ∑ n ∈ event X k,
      if X < n - 2^l ∧ (n - 2^l).Prime then (1:ℝ) else 0 := Finset.sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro l _
      rw [← Finset.sum_filter]
      have h : (event X k).filter (fun n => X < n - 2^l ∧ (n - 2^l).Prime) =
          event X k ∩ event X l := by
        ext n
        simp only [event, mem_filter, mem_inter]
        tauto
      rw [h]
      simp [pairCount]

theorem rowEnergy : RowEnergy := by
  obtain ⟨W₀, hW₀, hrom⟩ := exists_uniform_row_bound
  obtain ⟨w, hw⟩ := exists_nat_gt (Real.exp 40)
  let W := max W₀ w
  have hW : 2 ≤ W := hW₀.trans (le_max_left _ _)
  have hWL : 40 ≤ Real.log (W : ℝ) := by
    apply (Real.le_log_iff_exp_le (by exact_mod_cast (show 0 < W by omega))).mpr
    exact hw.le.trans (by exact_mod_cast le_max_right W₀ w)
  obtain ⟨b₀, hb₀⟩ := exists_nat_gt (8 * Real.exp 8)
  let b := b₀ + 12
  have hb : 12 ≤ b := by dsimp [b]; omega
  have hbpow : 8 * Real.exp 8 ≤ (2 : ℝ)^b := by
    have h : b₀ ≤ 2^b := (show b₀ ≤ b by dsimp [b]; omega).trans
      (show b < 2^b from Nat.lt_two_pow_self).le
    exact hb₀.le.trans (by exact_mod_cast h)
  have hsmall : 4 * Real.exp 8 * (2 : ℝ)^(-(b : ℤ)) ≤ 1/2 := by
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  let t := 32*(b+2)
  have ht : 0 < t := by dsimp [t]; positivity
  let B := 2 * (t : ℝ) * Real.exp (40 / Real.log W) * Real.log W / Real.log 2
  have hB : 0 ≤ B := by
    unfold B
    have : 0 < Real.log (W : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < W by omega))
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  refine ⟨2*B+8*B^2+2, by positivity, ?_⟩
  let J₀ := max 32 (max (2*t) (W*t))
  filter_upwards [eventually_ge_atTop (2^J₀)] with X hX
  intro k hk
  let J := Nat.log 2 X
  let z := 2^(J/t)
  have hJ₀ : J₀ ≤ J := Nat.le_log_of_pow_le (by decide) hX
  have hJ32 : 32 ≤ J := (le_max_left _ _).trans hJ₀
  have hJt : 2*t ≤ J := (le_max_left _ _).trans ((le_max_right _ _).trans hJ₀)
  have hJW : W*t ≤ J := (le_max_right _ _).trans ((le_max_right _ _).trans hJ₀)
  have hWX : W ≤ z := by
    have hdiv : W ≤ J/t := (Nat.le_div_iff_mul_le ht).mpr hJW
    exact hdiv.trans (show J/t < 2^(J/t) from Nat.lt_two_pow_self).le
  have hXP : 0 < X := by
    have : 0 < 2^J₀ := by positivity
    omega
  have hzX : z ≤ X := (Nat.pow_le_pow_right (by decide) (Nat.div_le_self J t)).trans
    (Nat.pow_le_of_le_log hXP.ne' le_rfl)
  have hpow : ∀ l < J, 2^l ≤ X := fun l hl =>
    Nat.pow_le_of_le_log hXP.ne' hl.le
  have hS := hrom W z J k (le_max_left _ _) hk
  have hV : (J:ℝ)*volume W z ≤ B := cutoff_volume hW ht hJt hWX
  have hR : (J:ℝ)^2*remainder z b ≤ X :=
    (cutoff_remainder hJ32 (le_refl t)).trans (by exact_mod_cast (Nat.pow_le_of_le_log hXP.ne' (le_refl J)))
  rw [row_count X k hk]
  exact actual_row_cost hk hB hWL hWX hzX hb hsmall hpow hS hV hR

theorem energy_of_rowEnergy (h : RowEnergy) : Energy := by
  obtain ⟨C, hC, he⟩ := h
  refine ⟨C, hC, ?_⟩
  filter_upwards [he, eventually_ge_atTop (2 : ℕ)] with X hX hTwo
  let J := Nat.log 2 X
  have hJ' : 1 ≤ J := Nat.le_log_of_pow_le (by decide) (by simpa using hTwo)
  have hJ : 0 < (J:ℝ) := by
    exact_mod_cast (show 0 < J by omega)
  have hsum :
      ∑ k ∈ range J, ∑ n ∈ (Ioc X (2*X)).filter (fun n => k ∈ powers X n),
        ((powers X n).card : ℝ) =
      ∑ n ∈ Ioc X (2*X), ((powers X n).card : ℝ)^2 := by
    calc
      _ = ∑ k ∈ range J, ∑ n ∈ Ioc X (2*X),
          if k ∈ powers X n then ((powers X n).card : ℝ) else 0 := by
        apply sum_congr rfl
        intro k _
        rw [Finset.sum_filter]
      _ = ∑ n ∈ Ioc X (2*X), ∑ k ∈ range J,
          if k ∈ powers X n then ((powers X n).card : ℝ) else 0 := Finset.sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro n _
        rw [← Finset.sum_filter]
        have hfilter : (range J).filter (fun k => k ∈ powers X n) = powers X n := by
          ext k
          simp only [mem_filter]
          exact ⟨fun hm => hm.2, fun hm => ⟨(mem_filter.mp hm).1, hm⟩⟩
        rw [hfilter]
        simp [pow_two]
  have hbound := Finset.sum_le_sum (fun k hk => hX k (mem_range.mp hk))
  rw [← Finset.mul_sum, hsum] at hbound
  simp only [sum_const, card_range, nsmul_eq_mul] at hbound
  exact le_of_mul_le_mul_left hbound hJ

theorem energy : Energy := energy_of_rowEnergy rowEnergy

end LicensedRomanoff

#print axioms LicensedRomanoff.rowEnergy
#print axioms LicensedRomanoff.energy
