/-
Copyright (c) 2026 Sven Hardy Benson. Apache-2.0.
Actual effective abc consumed from Bhavik Mehta's Apache-2.0 module-system
port of OpenAI's proof, pinned at 3a83dd7b2f8c75e6f79ed946f42bc19884ffd0f7.
-/
module

public import FactorialShiftSharpCore
import OAI.NumberTheory.ABC.Effective.Main
import Mathlib.Tactic

@[expose] public section

noncomputable section
namespace FactorialShift
open ShiftLedger Filter UniqueFactorizationMonoid

/-- Actual explicit abc provider, transported to Mathlib's radical. -/
theorem actual_integer_abc : Conjecture := by
  intro ε hε
  let K : ℝ := OAI.NumberTheory.ABC.Effective.cutoff ε
  refine ⟨max K 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro a b c ha hb _hc he hcop
  have hs := OAI.NumberTheory.ABC.Effective.explicit_abc_bound ε hε a b c ha hb he hcop
  have hr : UniqueFactorizationMonoid.radical (a*b*c) =
      OAI.NumberTheory.ABC.radical (a*b*c) := by
    simp [Nat.radical_eq_prod_primeFactors, OAI.NumberTheory.ABC.radical]
  rw [← hr] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right (le_max_left K 1)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- Uniform signed power-sized shifts, coefficient strictly below 1−θ. -/
theorem factorial_uniform_prime_sharp {θ c : ℝ}
    (hθ : 0≤θ) (hc : 0<c) (hgap : θ+c<1) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℤ, r ≠ 0 →
      (r.natAbs : ℝ) ≤ (n.factorial : ℝ)^θ →
      c*(n : ℝ)*ℓ n < Nat.maxPrimeFac (shift n r) :=
  uniform_prime_sharp actual_integer_abc hθ hc hgap

end FactorialShift
