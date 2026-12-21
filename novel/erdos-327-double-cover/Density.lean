import Erdos327.Analytic.Unconditional

/-! Independent statement check for the proof of Donald Della Pietra,
building on Will Sawin. No assertions about the numerical upper bounds. -/

namespace Density

/-- For all large N there are sets beating the odd-number density by a fixed
amount, and positive-density sets avoiding the doubled divisibility condition. -/
theorem answers :
    (∃ ε : ℝ, 0 < ε ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ A : Finset ℕ,
      A ⊆ Finset.Icc 1 N ∧
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ (a + b ∣ a * b)) ∧
      (1 / 2 + ε) * (N : ℝ) ≤ A.card) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ A : Finset ℕ,
      A ⊆ Finset.Icc 1 N ∧
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ (a + b ∣ 2 * a * b)) ∧
      c * (N : ℝ) ≤ A.card) :=
  Erdos327.Analytic.erdos327FullConclusion_unconditional

#print axioms answers
end Density
