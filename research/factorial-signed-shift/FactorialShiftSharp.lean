/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Apache-2.0 wrapper. Henriksson and Mathlib donors imported at exact pins.
-/
module

public import FactorialShift
public import FactorialShiftSharpCore

@[expose] public section

noncomputable section
namespace FactorialShift
open FactorialHeights Filter

/-- Uniform signed shifts of size ≤ (n!)^θ have greatest prime factor
greater than c n log n for every positive c < 1−θ.
No coprimality, fixed-shift or sign restriction. -/
theorem factorial_uniform_prime_sharp
    {θ c : ℝ} (hθ : 0≤θ) (hc : 0<c) (hgap : θ+c<1) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℤ, r ≠ 0 →
      (r.natAbs : ℝ) ≤ (n.factorial : ℝ)^θ →
      c*(n : ℝ)*ℓ n < Nat.maxPrimeFac (shift n r) :=
  factorial_uniform_prime_sharp_of_primorial primorial_linear_tariff hθ hc hgap
end FactorialShift
