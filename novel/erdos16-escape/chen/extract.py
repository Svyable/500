"""Expose two internal estimates from the pinned Price/#851 formalization.

Retain the original Lean proofs up to the points where the second moment
and parameter selection are available. Both modified goals are rechecked.
"""
from pathlib import Path

src = Path("ErdosProblems/Erdos851/FinalAssembly.lean").read_text()
def between(a, b):
    start = src.index(a)
    return src[start:src.index(b, start)]

Path("Moments.lean").write_text("""import ErdosProblems.Erdos851.UniformBetaEstimates
import Row
open Filter
open scoped BigOperators Topology
namespace Erdos851
open ShiftSieve
""" + between("theorem eventually_roughSupport_of_betaCardinalEstimates",
              "    ∀ᶠ X : ℕ in atTop,\n      (1 - 18").replace(
    "eventually_roughSupport_of_betaCardinalEstimates", "rawSecond") + """
    ∀ᶠ X : ℕ in atTop,
      let J := logIndex X
      let y := roughCutoff S J
      let mu := (J : ℝ) * localEulerProduct oneShiftDensity z y
      (∑ a ∈ dyadicInterval X, (roughCount z (y+1) J a : ℝ)^2) ≤
        (1 + 2 * (3*theta)) * mu^2 * X + mu * X := by
""" + between("  have hthetaNonneg : 0 ≤ theta", "  have hsupport := one_sub_six") + """
  exact hmoments.2

theorem chooseSecond :
    ∃ S z : ℕ, 0 < S ∧ 2 ≤ z ∧ ∀ᶠ X : ℕ in atTop,
      let J := logIndex X
      let y := roughCutoff S J
      let mu := (J : ℝ) * localEulerProduct oneShiftDensity z y
      (∑ a ∈ dyadicInterval X, (roughCount z (y+1) J a : ℝ)^2) ≤
        2 * mu^2 * X + mu * X := by
  let epsilon : ℝ := 1/2
  have hepsilon : epsilon ∈ Set.Ioo (0:ℝ) 1 := by norm_num [epsilon]
  have hbeta := uniform_beta_cardinal_estimates
""" + between("  let theta : ℝ := epsilon / 36", "  have hsupport := eventually_roughSupport") + """
  refine ⟨S,z,hS,hz,?_⟩
  filter_upwards [rawSecond htheta hthetaSmall hz htail hbetaAt hmassX] with X hx
  apply hx.trans
  apply add_le_add _ le_rfl
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by norm_num [theta, epsilon]) (sq_nonneg _)) (Nat.cast_nonneg _)

set_option linter.unusedVariables false in
/-- One row of the second moment, from the same sieve inputs: fixing one
exponent costs a factor `J`. -/
""" + between("theorem eventually_roughSupport_of_betaCardinalEstimates",
              "    ∀ᶠ X : ℕ in atTop,\n      (1 - 18").replace(
    "eventually_roughSupport_of_betaCardinalEstimates", "rawRow") + """
    ∀ᶠ X : ℕ in atTop, ∀ k ∈ powIndices (logIndex X),
      (logIndex X : ℝ) * ∑ l ∈ powIndices (logIndex X),
        ((siftedShiftCandidates {2 ^ k, 2 ^ l} X z
          (roughCutoff S (logIndex X) + 1)).card : ℝ) ≤
      (2 * ((logIndex X : ℝ) * localEulerProduct oneShiftDensity z
          (roughCutoff S (logIndex X))) ^ 2 +
        2 * ((logIndex X : ℝ) * localEulerProduct oneShiftDensity z
          (roughCutoff S (logIndex X))) + 2) * X := by
""" + between("  have hthetaNonneg : 0 ≤ theta", "  have hmoments := roughMoment") + """
  intro k hk
  exact rowBound (V := V) (E1 := E1) (E2 := E2) hz hthetaNonneg hthetaSmall htail
    (oneShift_localEulerProduct_pos (z := z) (y := y)).le hE2 hfirstError hscaleReal
    honeUpper htwoUpper hk

theorem chooseRow :
    ∃ S z : ℕ, 0 < S ∧ 2 ≤ z ∧
    ∀ᶠ X : ℕ in atTop, ∀ k ∈ powIndices (logIndex X),
      (logIndex X : ℝ) * ∑ l ∈ powIndices (logIndex X),
        ((siftedShiftCandidates {2 ^ k, 2 ^ l} X z
          (roughCutoff S (logIndex X) + 1)).card : ℝ) ≤
      (2 * ((logIndex X : ℝ) * localEulerProduct oneShiftDensity z
          (roughCutoff S (logIndex X))) ^ 2 +
        2 * ((logIndex X : ℝ) * localEulerProduct oneShiftDensity z
          (roughCutoff S (logIndex X))) + 2) * X := by
  let epsilon : ℝ := 1/2
  have hepsilon : epsilon ∈ Set.Ioo (0:ℝ) 1 := by norm_num [epsilon]
  have hbeta := uniform_beta_cardinal_estimates
""" + between("  let theta : ℝ := epsilon / 36", "  have hsupport := eventually_roughSupport") + """
  exact ⟨S, z, hS, hz, rawRow htheta hthetaSmall hz htail hbetaAt hmassX⟩

end Erdos851
""")
