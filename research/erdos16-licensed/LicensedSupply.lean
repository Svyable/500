/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# Fixed-modulus prime-window supply from Mathlib

Only the weighted prime-counting PNT is needed: take a difference of counts
at X and X + floor(X/2), then bound each prime's logarithmic weight.
This removes the old #387 dependency without requiring its stronger
uniform interval PNT interface.
-/

@[expose] public noncomputable section

open Filter Finset
open scoped BigOperators Nat Topology Classical

namespace LicensedRomanoff

def classPrimes (q a n : ℕ) : Finset ℕ :=
  (Ioc 0 n).filter fun p => p.Prime ∧ p ≡ a [MOD q]

def thetaNat (q a n : ℕ) : ℝ :=
  ∑ p ∈ classPrimes q a n, Real.log (p : ℝ)

def primeWindow (q a X : ℕ) : Finset ℕ :=
  (Ioc X (X + X/2)).filter fun p => p.Prime ∧ p % q = a % q

theorem supply :
    ∀ q a : ℕ, 0 < q → a.Coprime q →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
        c * X ≤ (Nat.log 2 X : ℝ) * (primeWindow q a X).card := by
  intro q a hq ha
  let : NeZero q := ⟨hq.ne'⟩
  let F : ℝ := (q.totient : ℝ)⁻¹
  have hF : 0 < F := by
    unfold F
    exact inv_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr hq)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpnt := Chebyshev.tendsto_sum_log_prime_modEq_div_atTop ha
  have htheta : Tendsto (fun X : ℕ => thetaNat q a X / (X : ℝ))
      atTop (𝓝 F) := by
    have ht := hpnt.comp (tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
    simpa [Function.comp_def, thetaNat, classPrimes, F, Nat.floor_natCast] using ht
  have hupper : ∀ᶠ X : ℕ in atTop,
      thetaNat q a X / (X : ℝ) < 17 / 16 * F :=
    htheta.eventually_lt_const (by linarith)
  have hlower : ∀ᶠ X : ℕ in atTop,
      15 / 16 * F < thetaNat q a X / (X : ℝ) :=
    htheta.eventually_const_lt (by linarith)
  have hY : Tendsto (fun X : ℕ => X + X/2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun x hx => by omega⟩
  refine ⟨F / (32 * Real.log 2), by positivity, ?_⟩
  filter_upwards [hupper, hY.eventually hlower, eventually_ge_atTop (3 : ℕ)]
    with X hU hL hX
  let Y := X + X/2
  have hXpos : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hYpos : 0 < (Y : ℝ) := by exact_mod_cast (show 0 < Y by dsimp [Y]; omega)
  have hYX : (4 : ℝ) * X ≤ 3 * (Y : ℝ) := by
    exact_mod_cast (show 4*X ≤ 3*Y by dsimp [Y]; omega)
  have U := (div_lt_iff₀ hXpos).mp hU
  change 15 / 16 * F < thetaNat q a Y / (Y : ℝ) at hL
  have L := (lt_div_iff₀ hYpos).mp hL
  have hdiff : 3 / 16 * F * X ≤ thetaNat q a Y - thetaNat q a X := by
    nlinarith only [U, L, mul_le_mul_of_nonneg_left hYX hF.le]
  let A := classPrimes q a X
  let B := classPrimes q a Y
  let Q := primeWindow q a X
  have hAB : A ⊆ B := by
    intro p hp
    simp only [A, B, classPrimes, Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans (by dsimp [Y]; omega)⟩, hp.2⟩
  have hQ : B \ A = Q := by
    ext p
    change p ∈ B \ A ↔ p ∈ Q
    constructor
    · intro hp
      obtain ⟨hb, ha⟩ := Finset.mem_sdiff.mp hp
      have hb' : p ∈ classPrimes q a Y := hb
      obtain ⟨hI, hP, hm⟩ := Finset.mem_filter.mp hb'
      have hpY := (Finset.mem_Ioc.mp hI).2
      have hpX : X < p := by
        by_contra! hle
        apply ha
        change p ∈ classPrimes q a X
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hI).1, hle⟩, hP, hm⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpX, hpY⟩, hP, hm⟩
    · intro hp
      have hp' : p ∈ primeWindow q a X := hp
      obtain ⟨hI, hP, hm⟩ := Finset.mem_filter.mp hp'
      obtain ⟨hpX, hpY⟩ := Finset.mem_Ioc.mp hI
      apply Finset.mem_sdiff.mpr
      refine ⟨?_, ?_⟩
      · change p ∈ classPrimes q a Y
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hpY⟩, hP, hm⟩
      · intro ha
        have ha' : p ∈ classPrimes q a X := ha
        have hle := (Finset.mem_Ioc.mp (Finset.mem_filter.mp ha').1).2
        omega
  have hsplit : (∑ p ∈ B \ A, Real.log (p : ℝ)) +
      (∑ p ∈ A, Real.log (p : ℝ)) = ∑ p ∈ B, Real.log (p : ℝ) :=
    Finset.sum_sdiff hAB
  rw [hQ] at hsplit
  change (∑ p ∈ Q, Real.log (p : ℝ)) + thetaNat q a X = thetaNat q a Y at hsplit
  have hmain : 3 / 16 * F * X ≤ ∑ p ∈ Q, Real.log (p : ℝ) := by
    linarith
  have hweight : (∑ p ∈ Q, Real.log (p : ℝ)) ≤
      (Q.card : ℝ) * Real.log (2 * (X : ℝ)) := by
    calc
      _ ≤ ∑ p ∈ Q, Real.log (2*(X : ℝ)) := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hI, hprime, _⟩ := Finset.mem_filter.mp hp
        apply Real.log_le_log (by exact_mod_cast hprime.pos)
        exact_mod_cast (show p ≤ 2*X from (Finset.mem_Ioc.mp hI).2.trans (by omega))
      _ = _ := by simp
  have hlogX : Real.log (X : ℝ) ≤ 2 * (Nat.log 2 X : ℝ) * Real.log 2 := by
    have hJ : 1 ≤ Nat.log 2 X :=
      Nat.le_log_of_pow_le (by decide) (by simp; omega)
    have hJ' : (1 : ℝ) ≤ Nat.log 2 X := by exact_mod_cast hJ
    have ht := Real.log_le_log hXpos (show (X : ℝ) ≤ 2^(Nat.log 2 X+1) by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) X).le)
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at ht
    nlinarith
  have hlog2X : Real.log (2 * (X : ℝ)) ≤
      4 * (Nat.log 2 X : ℝ) * Real.log 2 := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hXpos.ne']
    have hJ : (1 : ℝ) ≤ Nat.log 2 X := by
      exact_mod_cast (Nat.le_log_of_pow_le (by decide : 1 < 2) (by simp; omega) :
        1 ≤ Nat.log 2 X)
    nlinarith [mul_le_mul_of_nonneg_right hJ hlog2.le]
  have hfin := hmain.trans (hweight.trans (mul_le_mul_of_nonneg_left hlog2X (by positivity)))
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  change F * (X : ℝ) ≤ (Nat.log 2 X : ℝ) * Q.card * (32 * Real.log 2)
  nlinarith only [hfin, mul_nonneg hF.le hXpos.le]

end LicensedRomanoff

#print axioms LicensedRomanoff.supply
