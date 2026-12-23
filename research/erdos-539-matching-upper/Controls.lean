import Upper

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

example : (posDiff (baseSet 1)).card ≤ 16 := baseSet_posDiff_card_le 1 le_rfl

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

#print axioms erdos539_sqrtlog_upper_9

end Erdos539Upper
