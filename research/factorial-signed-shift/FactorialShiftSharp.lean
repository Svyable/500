/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Apache-2.0 wrapper. Henriksson's signed-bound core is imported unchanged.
The compatible actual abc proof is separately credited to the Sernau edition.
-/
import FactorialShiftSharpCore
import Theorems.Abc

noncomputable section
namespace FactorialShift
open FactorialHeights Filter OAI.NumberTheory.ABC

/-- Exact radical-definition bridge, not a new proof of abc. -/
theorem sernau_integer_abc : Conjecture := by
  intro ε hε
  obtain ⟨K,hK⟩ := Theorems.abc hε
  refine ⟨max K 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro a b c ha hb _hc he hcop
  have hs := hK a b c ha hb hcop he
  have hr : UniqueFactorizationMonoid.radical (a*b*c) =
      OAI.NumberTheory.ABC.radical (a*b*c) := by
    simp [Nat.radical_eq_prod_primeFactors, OAI.NumberTheory.ABC.radical]
  rw [hr] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- Uniform signed shifts of size ≤ (n!)^θ have greatest prime factor
greater than c n log n for every positive c < 1−θ.
No coprimality, fixed-shift or sign restriction. -/
theorem factorial_uniform_prime_sharp
    {θ c : ℝ} (hθ : 0≤θ) (hc : 0<c) (hgap : θ+c<1) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℤ, r ≠ 0 →
      (r.natAbs : ℝ) ≤ (n.factorial : ℝ)^θ →
      c*(n : ℝ)*ℓ n < Nat.maxPrimeFac (shift n r) :=
  uniform_prime_sharp sernau_integer_abc hθ hc hgap
end FactorialShift
