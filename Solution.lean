/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Apache-2.0. The exact statement is proved by the module-compatible provider composition.
-/
module

public import Mathlib.Data.Nat.Prime.Factorial
import FactorialShiftSharp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

open Filter

namespace FactorialSignedShift

/-- The power-sized signed shift window has a uniform greatest-prime-factor
lower bound for every coefficient c strictly below 1−θ. -/
theorem uniform_prime {θ c : ℝ} (hθ : 0 ≤ θ) (hc : 0 < c) (hgap : θ + c < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℤ, r ≠ 0 →
      (r.natAbs : ℝ) ≤ (n.factorial : ℝ) ^ θ →
      c * (n : ℝ) * Real.log (n : ℝ) <
        (Nat.maxPrimeFac ((n.factorial : ℤ) + r).natAbs : ℝ) := by
  simpa [FactorialShift.shift, ShiftLedger.ℓ] using
    FactorialShift.factorial_uniform_prime_sharp hθ hc hgap


/-- A single threshold works simultaneously for every exponent and gain with
a prescribed positive margin. The input is the pointwise-in-parameters theorem. -/
theorem uniform_margin {P : ℕ → ℤ → ℝ}
    (h : ∀ {θ c : ℝ}, 0 ≤ θ → 0 < c → θ + c < 1 →
      ∀ᶠ n : ℕ in atTop, ∀ r : ℤ, r ≠ 0 →
      (r.natAbs : ℝ) ≤ (n.factorial : ℝ)^θ →
      c*(n : ℝ)*Real.log n < P n r)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ θ c : ℝ, 0 ≤ θ → 0 < c → θ+c ≤ 1-ε →
      ∀ r : ℤ, r ≠ 0 → (r.natAbs : ℝ) ≤ (n.factorial : ℝ)^θ →
      c*(n : ℝ)*Real.log n < P n r := by
  let d := ε/2
  have hd : 0 < d := by unfold d; linarith
  have grid (k : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ θ c : ℝ, θ ≤ k*d →
      0 ≤ θ → 0 < c → θ+c ≤ 1-ε → ∀ r : ℤ, r ≠ 0 →
      (r.natAbs : ℝ) ≤ (n.factorial : ℝ)^θ →
      c*(n : ℝ)*Real.log n < P n r := by
    induction k with
    | zero =>
      by_cases hp : 0 < 1-ε
      · filter_upwards [h (θ := 0) le_rfl hp (by linarith), eventually_ge_atTop 1]
          with n hn hn1 θ c ht ht0 hc hg r hr hR
        have hzero : θ = 0 := by norm_num at ht; linarith
        subst θ
        have hl := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn1)
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith : c ≤ 1-ε) (Nat.cast_nonneg n)) hl)
          (hn r hr hR)
      · filter_upwards with n θ c ht ht0 hc hg
        exfalso
        linarith
    | succ k ih =>
      let C : ℝ := 1-ε-k*d
      have step : ∀ᶠ n : ℕ in atTop, 0 < C → ∀ r : ℤ, r ≠ 0 →
          (r.natAbs : ℝ) ≤ (n.factorial : ℝ)^(((k:ℝ)+1)*d) →
          C*(n : ℝ)*Real.log n < P n r := by
        by_cases hp : 0 < C
        · filter_upwards [h (θ := ((k:ℝ)+1)*d) (by positivity) hp
            (by unfold C d; linarith)] with n hn _
          exact hn
        · filter_upwards with n hpos
          exact (hp hpos).elim
      filter_upwards [ih, step, eventually_ge_atTop 1] with n hn hs hn1 θ c ht ht0 hc hg r hr hR
      by_cases hb : θ ≤ k*d
      · exact hn θ c hb ht0 hc hg r hr hR
      have hC : c ≤ C := by unfold C; linarith
      have hl := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn1)
      push_cast at ht
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg n)) hl)
        (hs (hc.trans_le hC) r hr (hR.trans (Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast Nat.factorial_pos n : (1:ℝ) ≤ n.factorial) ht)))
  obtain ⟨k,hk⟩ := exists_nat_gt (1/d)
  filter_upwards [grid k] with n hn θ c ht hc hg
  exact hn θ c (by linarith [(div_lt_iff₀ hd).mp hk]) ht hc hg
#print axioms uniform_margin
theorem common_cutoff {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ θ c : ℝ, 0 ≤ θ → 0 < c → θ+c ≤ 1-ε →
      ∀ r : ℤ, r ≠ 0 → (r.natAbs : ℝ) ≤ (n.factorial : ℝ)^θ →
      c * (n : ℝ) * Real.log (n : ℝ) <
        (Nat.maxPrimeFac ((n.factorial : ℤ) + r).natAbs : ℝ) :=
  uniform_margin (P := fun n r => (Nat.maxPrimeFac ((n.factorial : ℤ) + r).natAbs : ℝ))
    (fun {_ _} ht hc hg => uniform_prime ht hc hg) he
#print axioms common_cutoff

end FactorialSignedShift

#print axioms FactorialSignedShift.uniform_prime
