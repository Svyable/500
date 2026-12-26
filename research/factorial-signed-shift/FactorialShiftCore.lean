/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Apache-2.0 for this wrapper. Imported Henriksson source is CC BY 4.0;
its OAI modules retain their separate Apache-2.0 notices.
-/
import FactorialHeights.ABC
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.MaxPrimeFac
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

noncomputable section
namespace FactorialShift
open FactorialHeights Filter OAI.NumberTheory.ABC

/-- The absolute value of the signed factorial shift. -/
def shift (n : ℕ) (r : ℤ) : ℕ := ((n.factorial : ℤ) + r).natAbs

theorem factorial_radical_le (n : ℕ) : R n.factorial ≤ (n : ℝ) * ℓ 4 := by
  calc
    R n.factorial ≤ ℓ (primorial n) := by
      apply ℓ_mono
      apply Nat.le_of_dvd (primorial_pos _)
      apply rad_primorial
      intro p hp
      exact (Nat.prime_of_mem_primeFactors hp).dvd_factorial.mp
        (Nat.dvd_of_mem_primeFactors hp)
    _ ≤ ℓ (4 ^ n) := ℓ_mono (primorial_le_four_pow n)
    _ = _ := ℓ_pow 4 n

theorem radical_le_prime_cap (m : ℕ) :
    R m ≤ ℓ (primorial (Nat.maxPrimeFac m)) := by
  apply ℓ_mono
  apply Nat.le_of_dvd (primorial_pos _)
  apply rad_primorial
  intro p hp
  exact Nat.le_maxPrimeFac (by intro hm; subst m; simp at hp)
    (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)

/-- The entire shift size pays for the gcd only once, by Henriksson's signed bound. -/
theorem shift_budget (abc : Conjecture) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (r : ℤ), r ≠ 0 →
      (n.factorial : ℤ) + r ≠ 0 →
      L n ≤ C + (1 + ε) *
        ((n : ℝ) * ℓ 4 + R (shift n r) + ℓ r.natAbs) := by
  obtain ⟨C,hC,h⟩ := difference_bound abc hε
  refine ⟨C,hC,?_⟩
  intro n r hr hy
  have hx : (n.factorial : ℤ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hd : (n.factorial : ℤ) ≠ (n.factorial : ℤ) + r := by omega
  have hb := signed_bound hε hC h hx hy hd
  have hdiff : ((n.factorial : ℤ) - ((n.factorial : ℤ) + r)).natAbs = r.natAbs := by
    rw [show (n.factorial : ℤ) - ((n.factorial : ℤ) + r) = -r by ring, Int.natAbs_neg]
  rw [Int.natAbs_natCast, hdiff] at hb
  change L n ≤ C + (1+ε) * (R n.factorial + R (shift n r) + ℓ r.natAbs) at hb
  exact hb.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (add_le_add_right (add_le_add_right (factorial_radical_le n) _) _)
    (by linarith)) _)

private theorem tendsto_log_nat : Tendsto ℓ atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- A uniform lower bound for the logarithmic radical, without a coprimality premise.
The logarithmic shift budget is equivalent to the power budget for nonzero shifts. -/
theorem uniform_radical (abc : Conjecture) {θ γ : ℝ} (hθ : 0 ≤ θ)
    (hγ : 0 < γ) (hgap : θ + γ < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℤ, r ≠ 0 → ℓ r.natAbs ≤ θ * L n →
      γ * L n ≤ R (shift n r) := by
  let ε : ℝ := (1 - θ - γ) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let a : ℝ := 1 - (1 + ε) * (θ + γ)
  have ha : 0 < a := by
    have hmul := mul_le_mul_of_nonneg_left (show θ + γ ≤ 1 by linarith) hε.le
    dsimp [a]
    dsimp [ε] at *
    nlinarith
  obtain ⟨C,hC,hb⟩ := shift_budget abc hε
  have hC4 : 0 ≤ C + (1+ε)*ℓ 4 := by
    exact add_nonneg hC (mul_nonneg (by linarith) (ℓ_nonneg 4))
  filter_upwards [tendsto_log_nat.eventually_gt_atTop (1 + (C+(1+ε)*ℓ 4)/a),
    eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnpos : (0 : ℝ) < n := by linarith
  have hL := (factorial_log_bounds n (by omega)).1
  have hlarge : C+(1+ε)*ℓ 4 < (ℓ n-1)*a :=
    (div_lt_iff₀ ha).mp (by linarith)
  have hfin : C + (1+ε)*(n : ℝ)*ℓ 4 < a*L n := calc
    _ ≤ (n : ℝ)*(C+(1+ε)*ℓ 4) := by
      nlinarith [mul_nonneg hC (sub_nonneg.mpr hnR)]
    _ < (n : ℝ)*((ℓ n-1)*a) := mul_lt_mul_of_pos_left hlarge hnpos
    _ = a*((n : ℝ)*ℓ n-n) := by ring
    _ ≤ a*L n := mul_le_mul_of_nonneg_left hL ha.le
  have hLpos : 0 < L n := by
    by_contra! h
    have hleft : 0 ≤ C+(1+ε)*(n : ℝ)*ℓ 4 := by
      exact add_nonneg hC (mul_nonneg (mul_nonneg (by linarith) hnpos.le) (ℓ_nonneg 4))
    linarith [mul_nonpos_of_nonneg_of_nonpos ha.le h]
  intro r hr hs
  have hy : (n.factorial : ℤ) + r ≠ 0 := by
    intro he
    have er : r = -(n.factorial : ℤ) := by omega
    rw [er, Int.natAbs_neg, Int.natAbs_natCast] at hs
    change L n ≤ θ * L n at hs
    nlinarith [mul_pos (show 0 < 1-θ by linarith) hLpos]
  by_contra! hR
  have hM := mul_le_mul_of_nonneg_left
    (show (n : ℝ)*ℓ 4 + R (shift n r) + ℓ r.natAbs ≤
        (n : ℝ)*ℓ 4 + (θ+γ)*L n by nlinarith)
    (show 0 ≤ 1+ε by linarith)
  have hbudget := hb n r hr hy
  have hh : a*L n ≤ C+(1+ε)*(n : ℝ)*ℓ 4 := by
    dsimp [a]
    nlinarith
  linarith

/-- The general prime-support transfer: any linear upper tariff on log primorial
turns the radical bound into a lower bound for the actual greatest prime divisor. -/
theorem uniform_prime_of_primorial (abc : Conjecture) {θ c A D : ℝ}
    (hθ : 0 ≤ θ) (hc : 0 < c) (hA : 0 < A) (hD : 0 ≤ D)
    (hgap : θ + c*A < 1)
    (hprim : ∀ k : ℕ, ℓ (primorial k) ≤ D + A*k) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℤ, r ≠ 0 → ℓ r.natAbs ≤ θ*L n →
      c*(n : ℝ)*ℓ n < Nat.maxPrimeFac (shift n r) := by
  let γ := (1-θ+c*A)/2
  have hγ : 0 < γ := by
    dsimp [γ]
    nlinarith [mul_pos hc hA]
  have hγgap : θ+γ<1 := by dsimp [γ]; linarith
  have hδ : 0 < γ-c*A := by dsimp [γ]; linarith
  filter_upwards [uniform_radical abc hθ hγ hγgap,
    tendsto_log_nat.eventually_gt_atTop ((D+γ)/(γ-c*A)),
    eventually_ge_atTop (1 : ℕ)] with n hrad hn hn1
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnpos : (0 : ℝ) < n := by linarith
  have hL := (factorial_log_bounds n (by omega)).1
  have hsmall : D+γ < ℓ n*(γ-c*A) := (div_lt_iff₀ hδ).mp hn
  have hstrict : D+A*(c*(n : ℝ)*ℓ n) < γ*L n := by
    have h₁ : D+γ*(n : ℝ) ≤ (n : ℝ)*(D+γ) := by
      nlinarith [mul_nonneg hD (sub_nonneg.mpr hnR)]
    have h₂ := mul_lt_mul_of_pos_left hsmall hnpos
    have h₃ := mul_le_mul_of_nonneg_left hL hγ.le
    nlinarith
  intro r hr hs
  have hrad' := hrad r hr hs
  have hmax := (radical_le_prime_cap (shift n r)).trans (hprim _)
  by_contra! h
  have htariff := mul_le_mul_of_nonneg_left h hA.le
  linarith

/-- Matched to the usual power-sized shift window. -/
theorem log_of_power_shift {n : ℕ} {r : ℤ} {θ : ℝ} (hr : r ≠ 0)
    (h : (r.natAbs : ℝ) ≤ (n.factorial : ℝ)^θ) : ℓ r.natAbs ≤ θ*L n := by
  have hp : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hlog := Real.log_le_log (Nat.cast_pos.mpr (Int.natAbs_pos.mpr hr)) h
  rw [Real.log_rpow hp] at hlog
  simpa [ℓ,L] using hlog

/-- The exact elementary coefficient, using the global Chebyshev upper bound. -/
theorem uniform_prime (abc : Conjecture) {θ c : ℝ}
    (hθ : 0 ≤ θ) (hc : 0 < c) (hgap : θ+c*ℓ 4<1) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℤ, r ≠ 0 →
      (r.natAbs : ℝ) ≤ (n.factorial : ℝ)^θ →
      c*(n : ℝ)*ℓ n < Nat.maxPrimeFac (shift n r) := by
  have hA : 0 < ℓ 4 := by unfold ℓ; exact Real.log_pos (by norm_num)
  have hprim (k : ℕ) : ℓ (primorial k) ≤ 0 + ℓ 4*k := by
    have h := ℓ_mono (primorial_le_four_pow k)
    rw [ℓ_pow] at h
    simpa [mul_comm] using h
  filter_upwards [uniform_prime_of_primorial abc hθ hc hA (le_refl (0:ℝ)) hgap hprim]
    with n hn r hr hs
  exact hn r hr (log_of_power_shift hr hs)

/-- Exact endpoint with the prime-number-theorem upper tariff as a named input. -/
theorem uniform_prime_sharp_of_primorial (abc : Conjecture)
    (hPNT : ∀ A : ℝ, 1 < A → ∃ D : ℝ, 0 ≤ D ∧
      ∀ k : ℕ, ℓ (primorial k) ≤ D + A*k)
    {θ c : ℝ} (hθ : 0 ≤ θ) (hc : 0 < c) (hgap : θ+c<1) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℤ, r ≠ 0 →
      (r.natAbs : ℝ) ≤ (n.factorial : ℝ)^θ →
      c*(n : ℝ)*ℓ n < Nat.maxPrimeFac (shift n r) := by
  let A := 1+(1-θ-c)/(2*c)
  have hA : 1 < A := by
    dsimp [A]
    linarith [div_pos (show 0<1-θ-c by linarith) (show 0<2*c by positivity)]
  have he : 2*c*A = 2*c+(1-θ-c) := by
    dsimp [A]
    field_simp
    <;> ring
  have hgap' : θ+c*A<1 := by linarith
  obtain ⟨D,hD,hprim⟩ := hPNT A hA
  filter_upwards [uniform_prime_of_primorial abc hθ hc (by linarith : 0<A) hD hgap' hprim]
    with n hn r hr hs
  exact hn r hr (log_of_power_shift hr hs)

/-- The radius exponent cannot reach one: an allowed nonzero shift can make the result one. -/
theorem boundary_shift (n : ℕ) (hn : 1 < n.factorial) :
    ∃ r : ℤ, r ≠ 0 ∧ r.natAbs ≤ n.factorial ∧ shift n r = 1 := by
  refine ⟨1-(n.factorial : ℤ), ?_, ?_, ?_⟩
  · omega
  · omega
  · unfold shift
    rw [show (n.factorial : ℤ)+(1-(n.factorial : ℤ)) = 1 by ring]
    decide

end FactorialShift

#print axioms FactorialShift.shift_budget
#print axioms FactorialShift.uniform_radical
#print axioms FactorialShift.uniform_prime
#print axioms FactorialShift.uniform_prime_sharp_of_primorial
#print axioms FactorialShift.boundary_shift
