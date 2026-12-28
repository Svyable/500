/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Apache-2.0 wrapper; actual abc proof is the credited pinned Sernau edition.
-/
import FactorialShiftGcdCore
import FactorialShiftSharp

noncomputable section
namespace FactorialShift
open FactorialHeights Filter OAI.NumberTheory.ABC

/-- Unconditional primitive-tariff strengthening of the signed-shift theorem. -/
theorem factorial_uniform_prime_primitive {θ c : ℝ}
    (hθ : 0≤θ) (hc : 0<c) (hgap : θ+c<1) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℤ, r≠0 →
      primitiveTariff n r≤θ*L n →
      c*(n:ℝ)*ℓ n < Nat.maxPrimeFac (shift n r) :=
  uniform_prime_primitive sernau_integer_abc hθ hc hgap

/-- Arbitrary exponents, either sign: the nearby prime p>n pays only log p,
rather than the logarithm of the whole power p^k. -/
theorem factorial_uniform_nearby_prime_power {c : ℝ} (hc : 0<c) (hc1 : c<1) :
    ∀ᶠ n : ℕ in atTop, ∀ (p k : ℕ) (r : ℤ), p.Prime → n<p → p≤2*n →
      r.natAbs=p^k → c*(n:ℝ)*ℓ n < Nat.maxPrimeFac (shift n r) := by
  let θ := (1-c)/2
  have hθ : 0<θ := by dsimp [θ]; linarith
  have hgap : θ+c<1 := by dsimp [θ]; linarith
  have log_unbounded : Tendsto ℓ atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [factorial_uniform_prime_primitive hθ.le hc hgap,
    log_unbounded.eventually_gt_atTop (2:ℝ),
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (4/θ),
    eventually_ge_atTop (2:ℕ)] with n hmain hlog hnlarge hn
  intro p k r hp hnp hpn hr
  have rn : r≠0 := by
    intro he
    rw [he,Int.natAbs_zero] at hr
    exact (pow_pos hp.pos k).ne' hr.symm
  apply hmain r rn
  apply (primitiveTariff_prime_pow hp hnp hr).trans
  have lp : ℓ p≤ℓ 2+ℓ n := by
    have h := ℓ_mono hpn
    rw [ℓ_mul (by decide) (by omega : 0<n)] at h
    exact h
  have l2 := ℓ_mono hn
  have hL := (factorial_log_bounds n (by omega)).1
  have hN : (4:ℝ)<(n:ℝ)*θ := by
    simpa [mul_comm] using (div_lt_iff₀ hθ).mp hnlarge
  have h1 := mul_le_mul_of_nonneg_left hL hθ.le
  have h2 := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (show 0≤ℓ n-2 by linarith)
  have h3 := mul_nonneg hθ.le h2
  have h4 := mul_le_mul_of_nonneg_right (show 4≤(n:ℝ)*θ by linarith) (ℓ_nonneg n)
  nlinarith

end FactorialShift
