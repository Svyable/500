/-
Copyright 2026 Sven Hardy Benson; AI-assisted.
SPDX-License-Identifier: Apache-2.0
Extracted from Svyable/500@09680b6cebe115952fc173a1ac83c20d59269446.
-/
module
public import Bridge
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

open Finset
namespace Erdos539Upper

theorem exists_depth {L : ℝ} (hL : 1 ≤ L) :
    ∃ s : ℕ, (2 : ℝ) ^ s ≤ Real.sqrt L ∧ Real.sqrt L < 2 * (2 : ℝ) ^ s := by
  set N₀ := ⌊Real.sqrt L⌋₊ with hN₀
  have hsqrt : (1 : ℝ) ≤ Real.sqrt L := by
    rw [Real.one_le_sqrt]
    exact hL
  have hN₀pos : 1 ≤ N₀ := Nat.floor_pos.mpr hsqrt
  refine ⟨Nat.log 2 N₀, ?_, ?_⟩
  · calc (2 : ℝ) ^ Nat.log 2 N₀ = ((2 ^ Nat.log 2 N₀ : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (N₀ : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      _ ≤ Real.sqrt L := Nat.floor_le (Real.sqrt_nonneg L)
  · have h1 : Real.sqrt L < N₀ + 1 := Nat.lt_floor_add_one _
    have h2 : N₀ < 2 ^ (Nat.log 2 N₀ + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) N₀
    have h3 : (N₀ : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ Nat.log 2 N₀ := by
      have h4 : N₀ + 1 ≤ 2 * 2 ^ Nat.log 2 N₀ := by
        have he : 2 ^ (Nat.log 2 N₀ + 1) = 2 * 2 ^ Nat.log 2 N₀ := by
          rw [pow_succ]; ring
        omega
      exact_mod_cast h4
    linarith

def stripTri (W : ℕ) : Finset (ℕ × ℕ) :=
  ((range (W-1)).offDiag).filter (fun p => p.1 < p.2)

theorem mem_stripTri {W : ℕ} {p : ℕ × ℕ} :
    p ∈ stripTri W ↔ p.1 < p.2 ∧ p.2 < W-1 := by
  simp only [stripTri, mem_filter, mem_offDiag, mem_range]
  omega

theorem stripTri_double_card (W : ℕ) (hW : 2 ≤ W) :
    2 * (stripTri W).card = (W-1)*(W-2) := by
  let S := (range (W-1)).offDiag
  let T := S.filter (fun p => ¬ p.1 < p.2)
  have hswap : (stripTri W).card = T.card := by
    refine Finset.card_bij'
      (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro p hp
      rw [mem_stripTri] at hp
      simp only [T, S, mem_filter, mem_offDiag, mem_range, Prod.fst_swap, Prod.snd_swap]
      omega
    · intro p hp
      simp only [T, S, mem_filter, mem_offDiag, mem_range] at hp
      rw [mem_stripTri]
      simp only [Prod.fst_swap, Prod.snd_swap]
      omega
    · intro p hp
      cases p
      rfl
    · intro p hp
      cases p
      rfl
  have hsum := Finset.card_filter_add_card_filter_not (s := S) (fun p => p.1 < p.2)
  change (stripTri W).card + T.card = S.card at hsum
  have hc : S.card = (W-1)*(W-1)-(W-1) := by simp [S, Finset.offDiag_card]
  calc
    2*(stripTri W).card = S.card := by omega
    _ = (W-1)*(W-1)-(W-1) := hc
    _ = (W-1)*((W-1)-1) := by
      conv_rhs => rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    _ = (W-1)*(W-2) := by congr 1

theorem exp_add_one_le_exp_add_hundred_thousandth {x : ℝ} (hx : 20 ≤ x) :
    Real.exp x + 1 ≤ Real.exp (x + 1 / 100000) := by
  have h1 : (100000 : ℝ) ≤ Real.exp x := by
    have h2 : Real.exp 20 ≤ Real.exp x := Real.exp_le_exp.mpr hx
    have h3 : (1048576 : ℝ) ≤ Real.exp 20 := by
      have h4 : Real.exp 20 = (Real.exp 1) ^ 20 := by
        rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      rw [h4]
      calc (1048576 : ℝ) = 2 ^ 20 := by norm_num
        _ ≤ (Real.exp 1) ^ 20 :=
            pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _
    linarith
  have h5 : (1 : ℝ) / 100000 + 1 ≤ Real.exp (1 / 100000) := Real.add_one_le_exp _
  rw [Real.exp_add]
  nlinarith [Real.exp_pos x, h1, h5,
    mul_nonneg (show (0:ℝ) ≤ Real.exp x - 100000 by linarith)
      (show (0:ℝ) ≤ Real.exp (1/100000)-1-1/100000 by linarith)]


end Erdos539Upper
