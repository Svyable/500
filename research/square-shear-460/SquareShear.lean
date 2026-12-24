/-
Copyright 2026 Sven Hardy Benson
Licensed under the Apache License, Version 2.0.
-/
module
public import Mathlib
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Finset
open scoped BigOperators

namespace Svyable.SquareShear

/-- Separate the quotient excess from the symmetric part at a square endpoint. -/
theorem square_mod_shear (p u : ℕ) :
    (p + u)^2 % p = u^2 % p := by
  have e : (p + u)^2 = u^2 + (p + 2*u)*p := by ring
  rw [e, Nat.add_mul_mod_self_right]

theorem square_div_shear (p u : ℕ) (hp : 0 < p) :
    (p + u)^2 / p = p + 2*u + u^2 / p := by
  have e : (p + u)^2 = u^2 + (p + 2*u)*p := by ring
  rw [e, Nat.add_mul_div_right _ _ hp, add_comm]

def shear (m j u : ℝ) : ℝ := u^2 + j*u - j*m

/-- The offset is exactly the real polynomial at the integer remainder index. -/
theorem remainder_eq_shear (p u : ℕ) :
    (((p+u)^2 % p : ℕ) : ℝ) =
      shear (((p+u : ℕ) : ℝ)) (((u^2 / p : ℕ) : ℝ)) (u : ℝ) := by
  rw [square_mod_shear]
  have h : (p : ℝ) * (((u^2 / p : ℕ)) : ℝ) +
      (((u^2 % p : ℕ)) : ℝ) = (u : ℝ)^2 := by
    exact_mod_cast Nat.div_add_mod (u^2) p
  unfold shear
  push_cast
  nlinarith

/-- In the nonnegative part of a fixed positive shear layer, moving one
unit to the right creates a gap of at least twice the geometric scale. -/
theorem shear_gap {m j u v : ℝ} (_hm : 0 ≤ m) (hj : 0 ≤ j) (hu : 0 ≤ u)
    (hd : 0 ≤ shear m j u) (huv : u+1 ≤ v) :
    2 * Real.sqrt (j*m) ≤ shear m j v - shear m j u := by
  unfold shear at hd ⊢
  have hroot : Real.sqrt (j*m) ≤ u+j/2 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [sq_nonneg j]⟩
  have hprod : 0 ≤ (v-u-1)*(v+u+j) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- One first surviving point, then an exact harmonic tariff for separated
positive offsets. This does not assume independent positions. -/
theorem layer_charge (k : ℕ) (d : ℕ → ℝ) (L s : ℝ)
    (hL : 0 < L) (hs : 0 < s) (h0 : L ≤ d 0)
    (hstep : ∀ i < k, s ≤ d (i+1) - d i) :
    ∑ i ∈ range (k+1), 1/d i ≤
      1/L + ∑ i ∈ range k, 1/(s*(i+1 : ℕ)) := by
  have hrank : ∀ i ≤ k, L + (i : ℝ)*s ≤ d i := by
    intro i
    induction i with
    | zero =>
      intro _
      simpa using h0
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := hstep i (by omega)
      push_cast
      linarith
  have hterm : ∀ i ∈ range k, 1/d (i+1) ≤ 1/(s*(i+1 : ℕ)) := by
    intro i hi
    have h1 := hrank (i+1) (by simpa using Nat.succ_le_of_lt (mem_range.mp hi))
    apply one_div_le_one_div_of_le (by positivity)
    push_cast at h1 ⊢
    nlinarith
  have hsum := sum_le_sum hterm
  have hfirst := one_div_le_one_div_of_le hL h0
  rw [sum_range_succ']
  linarith

/-- The fixed-layer consumer, with the rank steps and the row's first
offset explicit. -/
theorem shear_layer_charge (k : ℕ) (u : ℕ → ℝ) (m j L : ℝ)
    (hm : 0 < m) (hj : 0 < j) (hL : 0 < L)
    (hu : ∀ i ≤ k, 0 ≤ u i)
    (hd : ∀ i ≤ k, 0 ≤ shear m j (u i))
    (hstep : ∀ i < k, u i + 1 ≤ u (i+1))
    (h0 : L ≤ shear m j (u 0)) :
    ∑ i ∈ range (k+1), 1/shear m j (u i) ≤
      1/L + ∑ i ∈ range k, 1/((2*Real.sqrt (j*m))*(i+1 : ℕ)) := by
  apply layer_charge k (fun i => shear m j (u i)) L (2*Real.sqrt (j*m))
    hL (by positivity) h0
  intro i hi
  exact shear_gap hm.le hj.le (hu i hi.le) (hd i hi.le) (hstep i hi)

/-- The small-prime wheel really excludes all non-anchor offsets through y;
the condition is explicit rather than inferred from sparsity. -/
theorem wheel_forces_offset_gt {m y a : ℕ}
    (hdiv : ∀ p : ℕ, p.Prime → p ≤ y → p ∣ m)
    (ha : 1 < a)
    (hrough : ∀ p : ℕ, p.Prime → p ≤ a → ¬ p ∣ m^2-a) :
    y < a := by
  by_contra h
  have hp : a.minFac.Prime := Nat.minFac_prime (by omega)
  have hpa : a.minFac ≤ a := Nat.minFac_le (by omega)
  have hpm : a.minFac ∣ m := hdiv _ hp (by omega)
  have hpn : a.minFac ∣ m^2 := by
    rw [pow_two]
    exact dvd_mul_of_dvd_left hpm m
  exact hrough _ hp hpa (Nat.dvd_sub hpn (Nat.minFac_dvd a))

/-- Explicit quotient control: 121 - 7*17 = 2, with shear index 2. -/
theorem quotient_control :
    (7+4 : ℕ)^2 / 7 = 17 ∧ (7+4 : ℕ)^2 % 7 = 2 ∧
      shear 11 2 4 = 2 := by
  norm_num [shear]

/-- The zero-shear layer is not separated by a positive j-scale. -/
theorem zero_shear (m u : ℝ) : shear m 0 u = u^2 := by
  simp [shear]

#print axioms square_mod_shear
#print axioms square_div_shear
#print axioms remainder_eq_shear
#print axioms shear_gap
#print axioms layer_charge
#print axioms shear_layer_charge
#print axioms wheel_forces_offset_gt
#print axioms quotient_control
#print axioms zero_shear

end Svyable.SquareShear
