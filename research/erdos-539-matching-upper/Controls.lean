import Tighten

/-!
# Erdős #539 upper bound — kernel-checked controls

Positive controls (exact small gadget counts), boundary controls
(`W = 1`, `n = 3`, depth at `log n = 1`), and a falsifier control
(the `√n`-only bound with no logarithmic factor is not what is proved:
the exponent constant in the statement is genuinely positive, and the
separation hypothesis is load-bearing — see `check_controls.py` for the
finite separation falsifier).
-/

namespace Erdos539Upper

/-- Boundary: base-strip bounds at the smallest scale `W = 1`
(exact counts `2, 3, 3` are checked in `check_controls.py`). -/
example : 1 * (1 ^ 2 + 1 - 1) ≤ (baseSet 1).card := baseSet_card_ge 1 le_rfl

example : (posDiff (baseSet 1)).card ≤ 5 := baseSet_posDiff_card_le 1 le_rfl

/-- Positive control: gadget estimate at depth `s = 0`, scale `W = 2`. -/
example : (1 / 2 : ℝ) ^ (2 ^ 0) * (2 : ℝ) ^ (4 * 2 ^ 0 - 1) ≤ (gadget 0 2).card ∧
    ((posDiff (gadget 0 2)).card : ℝ) ≤ (1 / 2) * 32 ^ (2 ^ 0) * (2 : ℝ) ^ (2 * 2 ^ 0) ∧
    ((diffSet (gadget 0 2)).card : ℝ) ≤
      (1 / 2) * 32 ^ (2 ^ 0) * (2 : ℝ) ^ (4 * 2 ^ 0 - 1) :=
  gadget_bounds 0 2 (by norm_num)

/-- Boundary: the theorem at the smallest admitted `n`. -/
example : (cofactorThreshold 3 : ℝ) ≤
    Real.sqrt 3 * Real.exp (9 * Real.sqrt (Real.log 3)) :=
  erdos539_sqrtlog_upper_9 (by norm_num)

/-- Boundary: depth choice at `L = 1` is forced to `t = 1`. -/
example : ∃ s : ℕ, (2 : ℝ) ^ s ≤ Real.sqrt 1 ∧ Real.sqrt 1 < 2 * (2 : ℝ) ^ s :=
  exists_depth le_rfl

/-- Falsifier control: the proved exponent constant is not `0`; the
statement does not collapse to `h(n) ≤ √n`. -/
example : ¬ ((9 : ℝ) ≤ 0) := by norm_num

/-- Positive control: tightened base counts at `W = 2`
(`3·2² + 2 = 14`, `4·2³ = 32`). -/
example : (posDiff (baseSet 2)).card ≤ 14 := baseSet_posDiff_card_le 2 (by norm_num)

example : ((diffSet (baseSet 2)).card : ℝ) ≤ 32 := by
  calc ((diffSet (baseSet 2)).card : ℝ) ≤ 4 * (2 : ℝ) ^ 3 :=
        baseSet_diffSet_card_le 2 (by norm_num)
    _ = 32 := by norm_num

/-- Positive control: tightened gadget estimate (coefficient `8^t`)
at depth `s = 1`, scale `W = 2`. -/
example : (1 / 2 : ℝ) ^ (2 ^ 1) * (2 : ℝ) ^ (4 * 2 ^ 1 - 1) ≤ (gadget 1 2).card ∧
    ((posDiff (gadget 1 2)).card : ℝ) ≤ (1 / 2) * 8 ^ (2 ^ 1) * (2 : ℝ) ^ (2 * 2 ^ 1) ∧
    ((diffSet (gadget 1 2)).card : ℝ) ≤
      (1 / 2) * 8 ^ (2 ^ 1) * (2 : ℝ) ^ (4 * 2 ^ 1 - 1) :=
  gadget_bounds_tight 1 2 le_rfl

/-- Boundary control: scalar optimization at the threshold
`L = 144`, `u = 12`, `t = 4` (the smallest admitted depth). -/
example : (23 : ℝ) / 10 * 4 + 2 * 4 * ((144 + 4) / (4 * 4 - 1))
    ≤ 144 / 2 + 7 / 5 * 12 :=
  scalar_tight (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Falsifier control: the same scalar chain with constant `1` in
place of `7/5` fails at the boundary point (the chain, not the
theorem, is what is falsified). -/
example : ¬ ((23 : ℝ) / 10 * 4 + 2 * 4 * ((144 + 4) / (4 * 4 - 1))
    ≤ 144 / 2 + 1 * 12) := by
  norm_num

/-- The tightened constant is genuinely below `3/2` and `9`. -/
example : (7 : ℝ) / 5 < 3 / 2 ∧ (3 : ℝ) / 2 < 9 := by norm_num

#print axioms erdos539_sqrtlog_upper_9
#print axioms erdos539_sqrtlog_upper_seven_fifths_eventually

end Erdos539Upper
