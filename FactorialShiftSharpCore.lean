/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Apache-2.0 wrapper.
-/
module

public import FactorialShiftCore
public import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic

@[expose] public section

noncomputable section
namespace FactorialShift
open ShiftLedger Filter UniqueFactorizationMonoid
open scoped Topology

/-- Mathlib's actual PNT discharges the exact linear upper tariff. -/
theorem primorial_linear_tariff (A : ℝ) (hA : 1 < A) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ k : ℕ, ℓ (primorial k) ≤ D+A*k := by
  have hlim : Tendsto (fun k : ℕ ↦ ℓ (primorial k)/(k:ℝ)) atTop (𝓝 1) := by
    simpa [ℓ] using Nat.tendsto_log_primorial_div_atTop
  obtain ⟨K,hK⟩ := eventually_atTop.1 (hlim.eventually_lt_const hA)
  refine ⟨ℓ (primorial K),ℓ_nonneg _,?_⟩
  intro k
  by_cases hk : k≤K
  · have hm := ℓ_mono (primorial_monotone hk)
    linarith [mul_nonneg (show 0≤A by linarith) (Nat.cast_nonneg (α:=ℝ) k)]
  · have hp : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
    have hs := (div_lt_iff₀ hp).mp (hK k (by omega))
    linarith [ℓ_nonneg (primorial K)]

/-- Prime coefficient 1−θ, from abc plus Mathlib PNT, before the donor abc instantiation. -/
theorem uniform_prime_sharp (abc : Conjecture)
    {θ c : ℝ} (hθ : 0≤θ) (hc : 0<c) (hgap : θ+c<1) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℤ, r ≠ 0 →
      (r.natAbs : ℝ) ≤ (n.factorial : ℝ)^θ →
      c*(n : ℝ)*ℓ n < Nat.maxPrimeFac (shift n r) :=
  uniform_prime_sharp_of_primorial abc primorial_linear_tariff hθ hc hgap
end FactorialShift
