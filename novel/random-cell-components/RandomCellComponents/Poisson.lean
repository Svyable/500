import RandomCellComponents.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Poissonization of the exact cluster count

Mix the `n`-point model over `n ~ Poisson(t)`.  Each inclusion–exclusion term
`((M - b - j)/M)^n` turns into an exponential, and the alternating sum collapses by the
binomial theorem to `(1 - q)^|S| q^|∂S|` with `q = e^{-t/M}`: exactly the Bernoulli site
probability with `p = 1 - e^{-t/M}` (`hasSum_poisson_prob_isCluster`).  Summing over connected
`S`, the Poisson-mixed expected cluster count equals the Bernoulli cluster expansion
(`hasSum_poisson_expect_numClusters`), which is the same as the Bernoulli expectation
`∑_O κ(O) w_p(O)` by `expect_numClusters`.

Classical ingredients: the exponential series and the binomial theorem (Poisson thinning in its
finite form).
-/

open Finset Real
open scoped Nat Classical

namespace RandomCellComponents

noncomputable section

variable {V : Type*} [Fintype V]

/-- Poisson weight `e^{-t} t^n / n!`. -/
def poissonWeight (t : ℝ) (n : ℕ) : ℝ := exp (-t) * t ^ n / n !

lemma card_pos_of_connected (G : SimpleGraph V) {S : Finset V}
    (hS : (G.induce (S : Set V)).Connected) : 0 < Fintype.card V := by
  obtain ⟨⟨v, _⟩⟩ := hS.nonempty
  exact Fintype.card_pos_iff.mpr ⟨v⟩

/-- **Poissonized cluster probability.**  With `n ~ Poisson(t)` uniform points on the `M` cells,
a connected cell set `S` is an occupied cluster with probability
`(1 - e^{-t/M})^|S| (e^{-t/M})^|∂S|`. -/
theorem hasSum_poisson_prob_isCluster (G : SimpleGraph V) (S : Finset V)
    (hS : (G.induce (S : Set V)).Connected) (t : ℝ) :
    HasSum (fun n => poissonWeight t n *
        (((univ.filter fun ω : Fin n → V => IsCluster G (occ n ω) S).card : ℝ)
          / (Fintype.card V : ℝ) ^ n))
      ((1 - exp (-t / Fintype.card V)) ^ S.card
        * (exp (-t / Fintype.card V)) ^ (boundary G S).card) := by
  set M : ℝ := (Fintype.card V : ℝ)
  have hM : M ≠ 0 := by
    have := card_pos_of_connected G hS
    simp only [M]; positivity
  set b : ℕ := (boundary G S).card
  set s : ℕ := S.card
  set q : ℝ := exp (-t / M)
  -- each inclusion–exclusion term sums to an exponential
  have hj : ∀ j ∈ range (s + 1), HasSum
      (fun n => (-1) ^ j * (s.choose j : ℝ) * (exp (-t) * ((t * ((M - b - j) / M)) ^ n / n !)))
      ((-1) ^ j * (s.choose j : ℝ) * (q ^ b * q ^ j)) := by
    intro j _
    have h := (NormedSpace.expSeries_div_hasSum_exp (t * ((M - b - j) / M))).mul_left
      ((-1) ^ j * (s.choose j : ℝ) * exp (-t))
    rw [← Real.exp_eq_exp_ℝ] at h
    convert h using 1
    · funext n; ring
    · have : q ^ b * q ^ j = exp (-t) * exp (t * ((M - b - j) / M)) := by
        simp only [q, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        field_simp
        ring
      rw [this]; ring
  have hsum := hasSum_sum hj
  convert hsum using 1
  · funext n
    rw [prob_isCluster_points n G S hS, poissonWeight, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow]
    ring
  · -- binomial collapse
    have hbin : (1 - q) ^ s = ∑ j ∈ range (s + 1), (-1) ^ j * (s.choose j : ℝ) * q ^ j := by
      rw [sub_eq_neg_add, add_pow]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [neg_pow, one_pow, mul_one]
      ring
    rw [hbin, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

/-- **Poissonized cluster expansion.**  With `n ~ Poisson(t)` points, the expected number of
occupied clusters is `∑_{S connected} (1 - e^{-t/M})^|S| (e^{-t/M})^|∂S|`, the Bernoulli cluster
expansion at `p = 1 - e^{-t/M}`. -/
theorem hasSum_poisson_expect_numClusters (G : SimpleGraph V) (t : ℝ) :
    HasSum (fun n => poissonWeight t n *
        (((∑ ω : Fin n → V, numClusters G (occ n ω) : ℕ) : ℝ) / (Fintype.card V : ℝ) ^ n))
      (∑ S ∈ univ.filter (fun S : Finset V => (G.induce (S : Set V)).Connected),
        (1 - exp (-t / Fintype.card V)) ^ S.card
          * (exp (-t / Fintype.card V)) ^ (boundary G S).card) := by
  have h := hasSum_sum fun S (hS : S ∈ univ.filter
      (fun S : Finset V => (G.induce (S : Set V)).Connected)) =>
    hasSum_poisson_prob_isCluster G S (by simpa using hS) t
  convert h using 1
  funext n
  rw [← Finset.mul_sum, ← Finset.sum_div]
  congr 2
  have := congrArg (Int.cast : ℤ → ℝ) (sum_numClusters_points n G)
  push_cast at this ⊢
  rw [this]
  refine Finset.sum_congr rfl fun S hS => ?_
  have h2 := congrArg (Int.cast : ℤ → ℝ) (card_isCluster_points n G S (by simpa using hS))
  push_cast at h2
  rw [h2]

/-- The Poisson-mixed expected cluster count equals the Bernoulli expectation `∑_O κ(O) w_p(O)`
at `p = 1 - e^{-t/M}`. -/
theorem hasSum_poisson_eq_bernoulli (G : SimpleGraph V) (t : ℝ) :
    HasSum (fun n => poissonWeight t n *
        (((∑ ω : Fin n → V, numClusters G (occ n ω) : ℕ) : ℝ) / (Fintype.card V : ℝ) ^ n))
      (∑ O : Finset V, (numClusters G O : ℝ) * weight (1 - exp (-t / Fintype.card V)) O) := by
  rw [expect_numClusters]
  simpa using hasSum_poisson_expect_numClusters G t

end

end RandomCellComponents
