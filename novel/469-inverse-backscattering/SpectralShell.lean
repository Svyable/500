import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SpectralShell

/-- Pay for the square-root growth of the inverse by a radial exponential weight.
Here u is the square root of the radial increment. -/
theorem exponent_budget (L u lam B : ℝ) (hlam : 0 < lam)
    (h : L ^ 2 ≤ 4 * lam * B) : L * u - lam * u ^ 2 ≤ B := by
  apply le_of_mul_le_mul_left _ (show 0 < 4 * lam by linarith)
  nlinarith [sq_nonneg (2 * lam * u - L)]

/-- Iteration with leakage. Only a fixed finite set of cutoffs is needed. -/
theorem cutoff_iteration (X : ℕ → ℝ) (a b : ℝ) (ha : 0 ≤ a)
    (ha' : 2 * a ≤ 1) (hb : 0 ≤ b) (n : ℕ)
    (step : ∀ j < n, X j ≤ a * X (j + 1) + b) :
    X 0 ≤ a ^ n * X n + 2 * b := by
  induction n generalizing X with
  | zero =>
      rw [pow_zero, one_mul]
      linarith
  | succ n ih =>
      have tail : X 1 ≤ a ^ n * X (n + 1) + 2 * b :=
        ih (fun j => X (j + 1)) (fun j hj => step (j + 1) (Nat.succ_lt_succ hj))
      have err := mul_le_mul_of_nonneg_right ha' hb
      have first := step 0 (Nat.succ_pos n)
      rw [pow_succ]
      nlinarith only [first, err, mul_le_mul_of_nonneg_left tail ha]

/-- Remove the radial weight once, after all cutoff comparisons.
M is the full shell maximum and low is the unweighted low-mode maximum. -/
theorem shell_escape (X : ℕ → ℝ) (a b M W low ε : ℝ) (n : ℕ)
    (ha : 0 ≤ a) (ha' : 2 * a ≤ 1) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (hW : 0 ≤ W) (hend : X n ≤ M) (hstart : low ≤ W * X 0)
    (step : ∀ j < n, X j ≤ a * X (j + 1) + b * M)
    (budget : W * (a ^ n + 2 * b) ≤ ε) : low ≤ ε * M := by
  have h := cutoff_iteration X a (b * M) ha ha' (mul_nonneg hb hM) n step
  calc
    low ≤ W * X 0 := hstart
    _ ≤ W * (a ^ n * M + 2 * (b * M)) :=
      mul_le_mul_of_nonneg_left (h.trans
        (add_le_add (mul_le_mul_of_nonneg_left hend (pow_nonneg ha n)) (le_refl _))) hW
    _ = W * (a ^ n + 2 * b) * M := by ring
    _ ≤ ε * M := mul_le_mul_of_nonneg_right budget hM

/-- At a shell maximum, the orthogonal complement must carry the remaining
energy. The spectral gap on that complement then forces angular energy. -/
theorem record_energy (M low tail G gap ε : ℝ)
    (hl : 0 ≤ low) (he : low ≤ ε * M)
    (split : M ^ 2 = low ^ 2 + tail ^ 2)
    (hgap : 0 ≤ gap) (spectral : gap * tail ^ 2 ≤ G ^ 2) :
    gap * (1 - ε ^ 2) * M ^ 2 ≤ G ^ 2 := by
  have bound : (1 - ε ^ 2) * M ^ 2 ≤ tail ^ 2 := by
    nlinarith only [split, mul_self_le_mul_self hl he]
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left bound hgap).trans spectral

#print axioms exponent_budget
#print axioms cutoff_iteration
#print axioms shell_escape
#print axioms record_energy

end SpectralShell
