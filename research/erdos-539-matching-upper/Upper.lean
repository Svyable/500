import Bounds
import Bridge
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Erdős #539 — matching logarithmic upper bound

Optimizing the iterated suspension gadget (`Bounds.lean`) against `n`
gives, for every `n ≥ 3`,

  `h(n) ≤ √n * exp (9 * √(log n))`,

where `h` is the literal zero-inclusive Formal Conjectures threshold.
Together with a lower bound of the same shape `√n * exp (c * √(log n))`
this pins `log (h(n) / √n) = Θ (√(log n))`; the exact order of `h(n)`
(up to constant factors, and the best exponent constant) remains open.

The construction is Schmitt et al.'s (ProofCouncil, arXiv:2607.09474,
Appendix A); the contribution here is the Lean formalization with an
explicit constant.  Constants are deliberately crude (`9`, and `32` in
the gadget estimate) to keep the scalar optimization short.
-/

open Finset

namespace Erdos539Upper

/-- Choose the suspension depth: a power of two `t = 2 ^ s` with
`t ≤ √(log n) < 2t`. -/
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

/-- **Matching logarithmic upper bound.**  For every `n ≥ 3`,
`h(n) ≤ √n * exp (9 * √(log n))` for the literal zero-inclusive
Formal Conjectures threshold `h`. -/
theorem erdos539_sqrtlog_upper_9 {n : ℕ} (hn : 3 ≤ n) :
    (cofactorThreshold n : ℝ) ≤
      Real.sqrt n * Real.exp (9 * Real.sqrt (Real.log n)) := by
  set L := Real.log (n : ℝ) with hLdef
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hnRpos : (0 : ℝ) < n := by linarith
  have hL : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hnRpos]
    calc Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
      _ ≤ n := hnR
  obtain ⟨s, ht_le, ht_lt⟩ := exists_depth hL
  set t : ℕ := 2 ^ s with htdef
  have ht1 : 1 ≤ t := Nat.one_le_two_pow
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have htpos : (0 : ℝ) < t := by linarith
  have htcast : (t : ℝ) = (2 : ℝ) ^ s := by rw [htdef]; push_cast; ring
  have ht_le' : (t : ℝ) ≤ Real.sqrt L := by rw [htcast]; exact ht_le
  have ht_lt' : Real.sqrt L < 2 * t := by
    rw [htcast]
    linarith [ht_lt]
  have hLlt : L < 4 * (t : ℝ) ^ 2 := by
    have h1 : Real.sqrt L ^ 2 = L := Real.sq_sqrt (by linarith)
    nlinarith [ht_lt', Real.sqrt_nonneg L, htpos]
  have hlog2 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_one_gt_two.le
  -- the scale `W`
  set W : ℕ := ⌈Real.exp (L / (4 * t) + 1)⌉₊ with hWdef
  have hexp_pos : (0 : ℝ) < Real.exp (L / (4 * t) + 1) := Real.exp_pos _
  have hWge : Real.exp (L / (4 * t) + 1) ≤ W := Nat.le_ceil _
  have hW1 : 1 ≤ W := Nat.one_le_ceil_iff.mpr hexp_pos
  have hWle : (W : ℝ) ≤ Real.exp (Real.log 2 + L / (4 * t) + 1) := by
    have h1 : (W : ℝ) ≤ Real.exp (L / (4 * t) + 1) + 1 :=
      (Nat.ceil_lt_add_one hexp_pos.le).le
    have h2 : (1 : ℝ) ≤ Real.exp (L / (4 * t) + 1) := by
      rw [Real.one_le_exp_iff]
      have hnn : (0 : ℝ) ≤ L / (4 * t) := by positivity
      linarith
    calc (W : ℝ) ≤ 2 * Real.exp (L / (4 * t) + 1) := by linarith
      _ = Real.exp (Real.log 2) * Real.exp (L / (4 * t) + 1) := by
          rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      _ = Real.exp (Real.log 2 + L / (4 * t) + 1) := by
          rw [← Real.exp_add]
          congr 1
          ring
  obtain ⟨hm, hq, _hr⟩ := gadget_bounds s W hW1
  -- the gadget has at least `n` points
  have hm_ge : (n : ℝ) ≤ (gadget s W).card := by
    refine le_trans ?_ hm
    have hhalf : Real.exp (-(t : ℝ)) ≤ (1 / 2 : ℝ) ^ (2 ^ s) := by
      rw [← htdef, show (-(t : ℝ)) = t * (-1) by ring, Real.exp_nat_mul]
      apply pow_le_pow_left₀ (Real.exp_nonneg _)
      rw [Real.exp_neg]
      have h := (inv_le_inv₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 2)).mpr Real.exp_one_gt_two.le
      norm_num at h ⊢
      exact h
    have hWpow : Real.exp (((4 * t - 1 : ℕ) : ℝ) * (L / (4 * t) + 1)) ≤
        (W : ℝ) ^ (4 * 2 ^ s - 1) := by
      rw [← htdef, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_nonneg _) hWge _
    have hcast41 : ((4 * t - 1 : ℕ) : ℝ) = 4 * t - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 4 * t)]
      push_cast
      ring
    have hexp_le : Real.exp L ≤
        Real.exp (-(t : ℝ)) * Real.exp (((4 * t - 1 : ℕ) : ℝ) * (L / (4 * t) + 1)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [hcast41]
      have hdiv : L / (4 * t) < t := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * t)]
        nlinarith [hLlt, htpos]
      have heq : (4 * (t : ℝ) - 1) * (L / (4 * t) + 1) =
          L - L / (4 * t) + 4 * t - 1 := by
        field_simp
        ring
      rw [heq]
      linarith [hdiv, htR]
    calc (n : ℝ) = Real.exp L := by rw [hLdef, Real.exp_log hnRpos]
      _ ≤ Real.exp (-(t : ℝ)) *
            Real.exp (((4 * t - 1 : ℕ) : ℝ) * (L / (4 * t) + 1)) := hexp_le
      _ ≤ (1 / 2 : ℝ) ^ (2 ^ s) * (W : ℝ) ^ (4 * 2 ^ s - 1) :=
          mul_le_mul hhalf hWpow (Real.exp_nonneg _) (by positivity)
  -- the gadget has few positive differences
  have hq_le : ((posDiff (gadget s W)).card : ℝ) ≤
      Real.exp (L / 2 + 9 * Real.sqrt L) := by
    refine le_trans hq ?_
    have h32 : (1 / 2 : ℝ) * 32 ^ (2 ^ s) ≤ Real.exp (5 * t) := by
      rw [← htdef, show (5 : ℝ) * t = t * 5 by ring, Real.exp_nat_mul]
      have h32le : (32 : ℝ) ≤ Real.exp 5 := by
        have h1 : Real.exp 5 = (Real.exp 1) ^ 5 := by
          rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        rw [h1]
        calc (32 : ℝ) = 2 ^ 5 := by norm_num
          _ ≤ (Real.exp 1) ^ 5 :=
              pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _
      calc (1 / 2 : ℝ) * 32 ^ t ≤ 32 ^ t := by
            have hnn : (0 : ℝ) ≤ (32 : ℝ) ^ t := by positivity
            linarith
        _ ≤ (Real.exp 5) ^ t := pow_le_pow_left₀ (by norm_num) h32le _
    have hWpow : (W : ℝ) ^ (2 * 2 ^ s) ≤
        Real.exp (2 * t * (Real.log 2 + L / (4 * t) + 1)) := by
      rw [← htdef, show (2 : ℝ) * t * (Real.log 2 + L / (4 * t) + 1) =
          (2 * t : ℕ) * (Real.log 2 + L / (4 * t) + 1) by push_cast; ring,
        Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) hWle _
    calc (1 / 2 : ℝ) * 32 ^ (2 ^ s) * (W : ℝ) ^ (2 * 2 ^ s)
        ≤ Real.exp (5 * t) * Real.exp (2 * t * (Real.log 2 + L / (4 * t) + 1)) :=
          mul_le_mul h32 hWpow (by positivity) (Real.exp_nonneg _)
      _ = Real.exp (5 * t + 2 * t * (Real.log 2 + L / (4 * t) + 1)) := by
          rw [Real.exp_add]
      _ ≤ Real.exp (L / 2 + 9 * Real.sqrt L) := by
          apply Real.exp_le_exp.mpr
          have heq : 2 * (t : ℝ) * (Real.log 2 + L / (4 * t) + 1) =
              2 * t * Real.log 2 + L / 2 + 2 * t := by
            field_simp
            ring
          rw [heq]
          have h2tlog : 2 * (t : ℝ) * Real.log 2 ≤ 2 * t := by
            have h := mul_le_mul_of_nonneg_left hlog2 (by positivity : (0 : ℝ) ≤ 2 * t)
            linarith [h]
          linarith [ht_le', h2tlog]
  -- assemble
  obtain ⟨A, hAcard, hAcof, _hApos⟩ := exists_set_of_gadget (gadget s W)
  have hn_le_A : n ≤ A.card := by
    rw [hAcard]
    exact_mod_cast hm_ge
  obtain ⟨A', hA'sub, hA'card⟩ := Finset.exists_subset_card_eq hn_le_A
  have hnat : cofactorThreshold n ≤ (posDiff (gadget s W)).card :=
    (cofactorThreshold_le hA'card).trans
      ((Finset.card_le_card (cofactors_mono hA'sub)).trans hAcof)
  calc (cofactorThreshold n : ℝ) ≤ ((posDiff (gadget s W)).card : ℝ) := by
        exact_mod_cast hnat
    _ ≤ Real.exp (L / 2 + 9 * Real.sqrt L) := hq_le
    _ = Real.sqrt n * Real.exp (9 * Real.sqrt (Real.log n)) := by
        rw [Real.exp_add, Real.exp_half, hLdef, Real.exp_log hnRpos]

/-- Existential form, matching the shape of the lower bound. -/
theorem erdos539_sqrtlog_upper_exists :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      (cofactorThreshold n : ℝ) ≤
        Real.sqrt n * Real.exp (C * Real.sqrt (Real.log n)) :=
  ⟨9, by norm_num, 3, fun n hn => erdos539_sqrtlog_upper_9 hn⟩

#print axioms erdos539_sqrtlog_upper_9
#print axioms erdos539_sqrtlog_upper_exists

end Erdos539Upper
