/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The scalar spine behind the asymmetric tariff for all palettes. -/
namespace Trifference.ThreeBlock

/-- A minimizing opposite degree is determined by the triangular product
threshold. This is a global integer comparison, not a differentiable
approximation or finite search. -/
theorem optimal_degree {q d t : ℕ} (hd : 0<d) (ht : 0<t)
    (lo : d*(d-1)≤q+1) (hi : q+1≤d*(d+1)) :
    (d:ℚ)+((q:ℚ)+1)/(d:ℚ) ≤ (t:ℚ)+((q:ℚ)+1)/(t:ℚ) := by
  have dp : (0:ℚ)<d := by exact_mod_cast hd
  have tp : (0:ℚ)<t := by exact_mod_cast ht
  have relation : (t:ℚ)+((q:ℚ)+1)/(t:ℚ) - ((d:ℚ)+((q:ℚ)+1)/(d:ℚ)) =
      ((t:ℚ)-(d:ℚ))*((d:ℚ)*(t:ℚ)-((q:ℚ)+1))/((d:ℚ)*(t:ℚ)) := by
    field_simp
    ring
  have sign : 0 ≤ ((t:ℚ)-(d:ℚ))*((d:ℚ)*(t:ℚ)-((q:ℚ)+1)) := by
    rcases lt_trichotomy t d with h|h|h
    · have a : t≤d-1 := by omega
      have b : d*t≤q+1 := (Nat.mul_le_mul_left d a).trans lo
      have c : (t:ℚ)≤d := by exact_mod_cast h.le
      have e : (d:ℚ)*(t:ℚ)≤q+1 := by exact_mod_cast b
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr c) (sub_nonpos.mpr e)
    · simp [h]
    · have a : d+1≤t := by omega
      have b : q+1≤d*t := hi.trans (Nat.mul_le_mul_left d a)
      have c : (d:ℚ)≤t := by exact_mod_cast h.le
      have e : (q:ℚ)+1≤(d:ℚ)*(t:ℚ) := by exact_mod_cast b
      exact mul_nonneg (sub_nonneg.mpr c) (sub_nonneg.mpr e)
  have z := div_nonneg sign (mul_nonneg dp.le tp.le)
  linarith

/-- The best row-surplus coefficient: replace the discrete maximization
by the same triangular-degree threshold. -/
theorem optimal_surplus {q d t : ℕ} (hd : 0<d) (ht : 0<t)
    (lo : d*(d-1)≤q+1) (hi : q+1≤d*(d+1)) :
    ((q:ℚ)+1-(t:ℚ))*(1-1/(t:ℚ)) ≤
      ((q:ℚ)+1-(d:ℚ))*(1-1/(d:ℚ)) := by
  have p := optimal_degree hd ht lo hi
  have eq (u : ℚ) (hu : 0<u) :
      ((q:ℚ)+1-u)*(1-1/u) = (q:ℚ)+2-(u+((q:ℚ)+1)/u) := by
    field_simp
    ring
  rw [eq _ (by exact_mod_cast ht),eq _ (by exact_mod_cast hd)]
  linarith

#print axioms optimal_degree
#print axioms optimal_surplus
end Trifference.ThreeBlock
