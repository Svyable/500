/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Apache-2.0 wrapper; donor attribution in README.
-/
import FactorialShiftCore
import FactorialHeights.OpenAI

noncomputable section
namespace FactorialShift
open FactorialHeights Filter

/-- All signed shifts share one threshold; gcd restriction is not needed. -/
theorem factorial_uniform_radical {θ γ : ℝ} (hθ : 0 ≤ θ)
    (hγ : 0 < γ) (hgap : θ+γ<1) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℤ, r ≠ 0 →
      (r.natAbs : ℝ) ≤ (n.factorial : ℝ)^θ →
      γ*L n ≤ R (shift n r) := by
  filter_upwards [uniform_radical integer_abc hθ hγ hgap] with n hn r hr hs
  exact hn r hr (log_of_power_shift hr hs)

/-- The actual largest prime factor is uniformly at least c n log n
for every c < (1−θ)/log 4 in the power-sized signed window. -/
theorem factorial_uniform_prime {θ c : ℝ} (hθ : 0 ≤ θ) (hc : 0 < c)
    (hgap : θ+c*ℓ 4<1) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℤ, r ≠ 0 →
      (r.natAbs : ℝ) ≤ (n.factorial : ℝ)^θ →
      c*(n : ℝ)*ℓ n < Nat.maxPrimeFac (shift n r) :=
  uniform_prime integer_abc hθ hc hgap

/-- The coefficient 1−θ follows once the linear PNT upper tariff is imported. -/
theorem factorial_uniform_prime_sharp_of_primorial
    (hPNT : ∀ A : ℝ, 1 < A → ∃ D : ℝ, 0≤D ∧
      ∀ k : ℕ, ℓ (primorial k) ≤ D+A*k)
    {θ c : ℝ} (hθ : 0≤θ) (hc : 0<c) (hgap : θ+c<1) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℤ, r ≠ 0 →
      (r.natAbs : ℝ) ≤ (n.factorial : ℝ)^θ →
      c*(n : ℝ)*ℓ n < Nat.maxPrimeFac (shift n r) :=
  uniform_prime_sharp_of_primorial integer_abc hPNT hθ hc hgap

end FactorialShift

#print axioms FactorialShift.factorial_uniform_radical
#print axioms FactorialShift.factorial_uniform_prime
#print axioms FactorialShift.factorial_uniform_prime_sharp_of_primorial
