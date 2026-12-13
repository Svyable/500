import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Atlas 320 lane #5: the residual 40 lines of a hypothetical order-12
plane containing a degree-3 maximal arc, and why a fractional residual
incidence collapses to integral. This does not decide order 12.
-/
namespace ProofAtlas500.Plane12Residual
open Finset

/-- Residual counts: 157 points/lines, 117 secants, 40 residual lines,
130 exterior points, 520 residual incidences, 780 line pairs. -/
theorem residual_counts :
    27 + 130 = 157 ∧ 117 + 40 = 157 ∧ 40 * 13 = 520 ∧
    130 * 4 = 520 ∧ 40 * 39 / 2 = 780 ∧ 130 * (4 * 3 / 2) = 780 ∧
    10 * 4 = 40 := by
  decide

/-- The uniform fractional incidence `N = 1/10` has the right row and
column sums but the wrong Gram matrix: pairwise column inner product
`13/10 ≠ 1`, diagonal `13/10 ≠ 13`. -/
theorem uniform_gram_fails :
    (130 : ℚ) * (1 / 10) ^ 2 = 13 / 10 ∧ (13 : ℚ) / 10 ≠ 1 ∧
    (40 : ℚ) * (1 / 10) = 4 ∧ (130 : ℚ) * (1 / 10) = 13 := by
  norm_num

/-- **Fractional residual collapse.** If `N : Fin 130 → Fin 40 → ℚ`
has entries in `[0,1]`, every row sum `4` (each exterior point on four
residual lines) and total squared mass `520 = 40 * 13` (the trace of
the Gram identity `NᵀN = 12I + J`), then every entry is `0` or `1`:
a fractional extension of the class cover to the residual lines is
automatically an integral decomposition. -/
theorem residual_collapse (N : Fin 130 → Fin 40 → ℚ)
    (h01 : ∀ i j, 0 ≤ N i j ∧ N i j ≤ 1)
    (hrow : ∀ i, ∑ j, N i j = 4)
    (hsq : ∑ i, ∑ j, (N i j) ^ 2 = 520) :
    ∀ i j, N i j = 0 ∨ N i j = 1 := by
  have hterm : ∀ i j, 0 ≤ N i j - (N i j) ^ 2 := by
    intro i j
    obtain ⟨h0, h1⟩ := h01 i j
    nlinarith [sq_nonneg (N i j), mul_nonneg h0 (sub_nonneg.mpr h1)]
  have hsum : ∑ i, ∑ j, (N i j - (N i j) ^ 2) = 0 := by
    have hrowsum : ∑ i, ∑ j, N i j = 520 := by
      rw [Finset.sum_congr rfl (fun i _ => hrow i)]
      simp
      norm_num
    have step1 : ∀ i, (∑ j, (N i j - (N i j) ^ 2))
        = (∑ j, N i j) - (∑ j, (N i j) ^ 2) :=
      fun i => Finset.sum_sub_distrib _ _
    rw [Finset.sum_congr rfl (fun i _ => step1 i),
      Finset.sum_sub_distrib, hrowsum, hsq]
    norm_num
  intro i j
  have hzero : N i j - (N i j) ^ 2 = 0 := by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ) (f := fun i => ∑ j, (N i j - (N i j) ^ 2))
      (fun i _ => Finset.sum_nonneg (fun j _ => hterm i j))).mp hsum i
      (Finset.mem_univ i)
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => hterm i j)).mp h1 j (Finset.mem_univ j)
  have : N i j * (1 - N i j) = 0 := by linarith [hzero]
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

#print axioms residual_counts
#print axioms uniform_gram_fails
#print axioms residual_collapse

end ProofAtlas500.Plane12Residual
