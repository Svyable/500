import Upper

/-!
# Erdős #539 — sharpened upper constant `3 / 2` for large `n`

The merged bound in `Upper.lean` (`erdos539_sqrtlog_upper_9`) uses the
crude depth `t ≈ √(log n)` and scale `W = ⌈exp (log n / (4t) + 1)⌉`,
giving the exponent constant `9`.  The gadget estimate itself
(`gadget_bounds`, with constants `1 / 2` and `32`) supports a much
better scalar optimization, which is all that changes here:

* depth `t = 2 ^ s` with `√L / 8 < t ≤ √L / 4`, where `L = log n`
  (applying the merged `exists_depth` to `L / 16`);
* scale `W = ⌈exp y⌉` with the adaptive exponent
  `y = L / (4t) + L / (16t²) + 1 / 5`.  The middle term exactly
  cancels the `−L / (4t)` defect in `(4t − 1) · L / (4t)`, so the
  gadget still has at least `n` points, while the positive-difference
  excess is `39t / 10 + L / (8t) + 1 / 2 ≤ (3 / 2) · √L` on the whole
  dyadic window (the key quadratic factors as
  `(8t − √L)(39t − 10√L) ≤ 0`).

**THEOREM.** For `log n ≥ 262144`,

  `h(n) ≤ √n · exp ((3 / 2) · √(log n))`,

for the literal zero-inclusive Formal Conjectures threshold `h`.
Together with a lower bound of the same shape this keeps
`log (h(n) / √n) = Θ (√(log n))`; the best exponent constant and the
exact order of `h(n)` remain open.  This is not a solution of
Erdős #539.  The construction is Schmitt et al.'s (ProofCouncil,
arXiv:2607.09474, Appendix A); no novelty or priority is claimed for
the construction or the bound.
-/

open Finset

namespace Erdos539Upper

/-- **Sharpened logarithmic upper bound.**  For `log n ≥ 262144`,
`h(n) ≤ √n * exp ((3 / 2) * √(log n))` for the literal zero-inclusive
Formal Conjectures threshold `h`. -/
theorem erdos539_sqrtlog_upper_three_halves {n : ℕ}
    (hn : 262144 ≤ Real.log (n : ℝ)) :
    (cofactorThreshold n : ℝ) ≤
      Real.sqrt n * Real.exp ((3 / 2) * Real.sqrt (Real.log n)) := by
  set L := Real.log (n : ℝ) with hLdef
  set v := Real.sqrt L with hvdef
  have hL : (262144 : ℝ) ≤ L := hn
  have hLpos : (0 : ℝ) < L := by linarith
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [hLdef] at hL
    simp at hL
    norm_num at hL
  have hnRpos : (0 : ℝ) < n := by
    exact_mod_cast Nat.pos_of_ne_zero hn0
  have hv2 : v ^ 2 = L := by
    rw [hvdef]
    exact Real.sq_sqrt hLpos.le
  have hv : (512 : ℝ) ≤ v := by
    rw [hvdef]
    apply Real.le_sqrt_of_sq_le
    nlinarith [hL]
  have hvpos : (0 : ℝ) < v := by linarith
  -- depth: `t = 2 ^ s` with `v / 8 < t ≤ v / 4`
  obtain ⟨s, ht_le, ht_lt⟩ := exists_depth (show (1 : ℝ) ≤ L / 16 by linarith)
  have hsqrt16 : Real.sqrt (L / 16) = v / 4 := by
    rw [show L / 16 = (v / 4) ^ 2 by rw [← hv2]; ring]
    exact Real.sqrt_sq (by positivity)
  rw [hsqrt16] at ht_le ht_lt
  set t : ℕ := 2 ^ s with htdef
  have htcast : (t : ℝ) = (2 : ℝ) ^ s := by rw [htdef]; push_cast; ring
  have ht_le' : (t : ℝ) ≤ v / 4 := by rw [htcast]; exact ht_le
  have ht_gt' : v / 8 < (t : ℝ) := by rw [htcast]; linarith [ht_lt]
  have ht64 : (64 : ℝ) < t := by linarith
  have ht1 : 1 ≤ t := by
    rw [htdef]
    exact Nat.one_le_two_pow
  have htpos : (0 : ℝ) < t := by linarith
  have hlog2 : Real.log 2 ≤ 7 / 10 := by
    have h := Real.log_two_lt_d9
    linarith
  have hexp710 : (2 : ℝ) ≤ Real.exp (7 / 10) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_le_exp.mpr hlog2
  -- the adaptive scale `W`
  set y : ℝ := L / (4 * t) + L / (16 * (t : ℝ) ^ 2) + 1 / 5 with hydef
  set W : ℕ := ⌈Real.exp y⌉₊ with hWdef
  have hexp_pos : (0 : ℝ) < Real.exp y := Real.exp_pos _
  have hWge : Real.exp y ≤ W := Nat.le_ceil _
  have hW1 : 1 ≤ W := Nat.one_le_ceil_iff.mpr hexp_pos
  obtain ⟨hm, hq, _hr⟩ := gadget_bounds s W hW1
  -- `y ≥ v`, so the ceiling costs at most `exp (1 / v)`
  have hy_ge : v ≤ y := by
    have h1 : v ≤ L / (4 * t) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * t)]
      nlinarith [ht_le', hv2, hvpos]
    have h2 : (0 : ℝ) ≤ L / (16 * (t : ℝ) ^ 2) := by positivity
    rw [hydef]
    linarith
  have hWle : (W : ℝ) ≤ Real.exp (y + 1 / v) := by
    have h1 : (W : ℝ) ≤ Real.exp y + 1 :=
      (Nat.ceil_lt_add_one hexp_pos.le).le
    have h2 : Real.exp y + 1 ≤ Real.exp (y + 1 / v) := by
      have h3 : (1 : ℝ) + 1 / v ≤ Real.exp (1 / v) := by
        have h := Real.add_one_le_exp (1 / v)
        linarith
      have h4 : v ≤ Real.exp y := by
        calc v ≤ y := hy_ge
          _ ≤ Real.exp y := by
              have := Real.add_one_le_exp y
              linarith
      calc Real.exp y + 1 ≤ Real.exp y + Real.exp y / v := by
            have h5 : (1 : ℝ) ≤ Real.exp y / v := by
              rw [le_div_iff₀ hvpos]
              linarith [h4]
            linarith
        _ = Real.exp y * (1 + 1 / v) := by
            rw [mul_add, mul_one, mul_one_div]
        _ ≤ Real.exp y * Real.exp (1 / v) :=
            mul_le_mul_of_nonneg_left h3 hexp_pos.le
        _ = Real.exp (y + 1 / v) := by
            rw [Real.exp_add]
    linarith
  -- the gadget has at least `n` points
  have hm_ge : (n : ℝ) ≤ (gadget s W).card := by
    refine le_trans ?_ hm
    have hhalf : Real.exp (-(7 / 10) * t) ≤ (1 / 2 : ℝ) ^ (2 ^ s) := by
      rw [← htdef, show (-(7 / 10) : ℝ) * t = t * (-(7 / 10)) by ring,
        Real.exp_nat_mul]
      apply pow_le_pow_left₀ (Real.exp_nonneg _)
      rw [Real.exp_neg]
      have h := (inv_le_inv₀ (Real.exp_pos (7 / 10))
        (by norm_num : (0 : ℝ) < 2)).mpr hexp710
      norm_num at h ⊢
      exact h
    have hWpow : Real.exp (((4 * t - 1 : ℕ) : ℝ) * y) ≤
        (W : ℝ) ^ (4 * 2 ^ s - 1) := by
      rw [← htdef, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_nonneg _) hWge _
    have hcast41 : ((4 * t - 1 : ℕ) : ℝ) = 4 * t - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 4 * t)]
      push_cast
      ring
    have hdefect : L / (16 * (t : ℝ) ^ 2) ≤ 4 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 16 * (t : ℝ) ^ 2)]
      nlinarith [ht_gt', hv2, hvpos, htpos]
    have hexp_le : Real.exp L ≤
        Real.exp (-(7 / 10) * t) * Real.exp (((4 * t - 1 : ℕ) : ℝ) * y) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [hcast41, hydef]
      have heq : (4 * (t : ℝ) - 1) *
            (L / (4 * t) + L / (16 * (t : ℝ) ^ 2) + 1 / 5) =
          L - L / (16 * (t : ℝ) ^ 2) + (4 * t - 1) / 5 := by
        field_simp
        ring
      rw [heq]
      linarith [hdefect, ht64]
    calc (n : ℝ) = Real.exp L := by rw [hLdef, Real.exp_log hnRpos]
      _ ≤ Real.exp (-(7 / 10) * t) *
            Real.exp (((4 * t - 1 : ℕ) : ℝ) * y) := hexp_le
      _ ≤ (1 / 2 : ℝ) ^ (2 ^ s) * (W : ℝ) ^ (4 * 2 ^ s - 1) :=
          mul_le_mul hhalf hWpow (Real.exp_nonneg _) (by positivity)
  -- the gadget has few positive differences
  have hq_le : ((posDiff (gadget s W)).card : ℝ) ≤
      Real.exp (L / 2 + (3 / 2) * v) := by
    refine le_trans hq ?_
    have h32 : (1 / 2 : ℝ) * 32 ^ (2 ^ s) ≤ Real.exp (7 * t / 2) := by
      have h32le : (32 : ℝ) ≤ Real.exp (7 / 2) := by
        calc (32 : ℝ) = 2 ^ 5 := by norm_num
          _ ≤ (Real.exp (7 / 10)) ^ 5 :=
              pow_le_pow_left₀ (by norm_num) hexp710 _
          _ = Real.exp (7 / 2) := by
              rw [show (7 / 2 : ℝ) = ((5 : ℕ) : ℝ) * (7 / 10) by norm_num,
                Real.exp_nat_mul]
      rw [← htdef, show (7 : ℝ) * t / 2 = t * (7 / 2) by ring, Real.exp_nat_mul]
      calc (1 / 2 : ℝ) * 32 ^ t ≤ 32 ^ t := by
            have hnn : (0 : ℝ) ≤ (32 : ℝ) ^ t := by positivity
            linarith
        _ ≤ (Real.exp (7 / 2)) ^ t := pow_le_pow_left₀ (by norm_num) h32le _
    have hWpow : (W : ℝ) ^ (2 * 2 ^ s) ≤
        Real.exp (2 * t * (y + 1 / v)) := by
      rw [← htdef, show (2 : ℝ) * t * (y + 1 / v) =
          (2 * t : ℕ) * (y + 1 / v) by push_cast; ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) hWle _
    have hkey : 39 * (t : ℝ) / 10 + L / (8 * t) ≤ 119 * v / 80 := by
      have hmul : (39 * (t : ℝ) / 10 + L / (8 * t)) * (8 * t) ≤
          (119 * v / 80) * (8 * t) := by
        have he1 : (39 * (t : ℝ) / 10 + L / (8 * t)) * (8 * t) =
            156 * (t : ℝ) ^ 2 / 5 + L := by
          field_simp
          ring
        have he2 : (119 * v / 80) * (8 * t) = 119 * v * t / 10 := by ring
        rw [he1, he2]
        have hfac : (0 : ℝ) ≤ (8 * t - v) * (10 * v - 39 * t) :=
          mul_nonneg (by linarith) (by linarith [ht_le', hvpos])
        nlinarith [hfac, hv2]
      exact le_of_mul_le_mul_right hmul (by positivity)
    calc (1 / 2 : ℝ) * 32 ^ (2 ^ s) * (W : ℝ) ^ (2 * 2 ^ s)
        ≤ Real.exp (7 * t / 2) * Real.exp (2 * t * (y + 1 / v)) :=
          mul_le_mul h32 hWpow (by positivity) (Real.exp_nonneg _)
      _ = Real.exp (7 * t / 2 + 2 * t * (y + 1 / v)) := by
          rw [Real.exp_add]
      _ ≤ Real.exp (L / 2 + (3 / 2) * v) := by
          apply Real.exp_le_exp.mpr
          have htv : 2 * (t : ℝ) / v ≤ 1 / 2 := by
            rw [div_le_iff₀ hvpos]
            linarith [ht_le']
          have heq : 2 * (t : ℝ) * y = L / 2 + L / (8 * t) + 2 * t / 5 := by
            rw [hydef]
            field_simp
            ring
          have heq2 : 2 * (t : ℝ) * (y + 1 / v) =
              2 * t * y + 2 * t / v := by
            field_simp
          rw [heq2, heq]
          linarith [hkey, htv, hv]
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
    _ ≤ Real.exp (L / 2 + (3 / 2) * v) := hq_le
    _ = Real.sqrt n * Real.exp ((3 / 2) * Real.sqrt (Real.log n)) := by
        rw [Real.exp_add, Real.exp_half, hLdef, Real.exp_log hnRpos]

/-- Existential form: the exponent constant `3 / 2` holds for all
sufficiently large `n`. -/
theorem erdos539_sqrtlog_upper_three_halves_exists :
    ∃ N : ℕ, ∀ n ≥ N,
      (cofactorThreshold n : ℝ) ≤
        Real.sqrt n * Real.exp ((3 / 2) * Real.sqrt (Real.log n)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp 262144)
  refine ⟨N, fun n hn => ?_⟩
  apply erdos539_sqrtlog_upper_three_halves
  have hnR : Real.exp 262144 < (n : ℝ) :=
    lt_of_lt_of_le hN (by exact_mod_cast hn)
  have hnRpos : (0 : ℝ) < n := lt_trans (Real.exp_pos _) hnR
  have hlog : (262144 : ℝ) < Real.log (n : ℝ) :=
    (Real.lt_log_iff_exp_lt hnRpos).mpr hnR
  linarith

#print axioms erdos539_sqrtlog_upper_three_halves
#print axioms erdos539_sqrtlog_upper_three_halves_exists

end Erdos539Upper
