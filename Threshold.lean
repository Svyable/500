/-
Copyright 2026 Sven Hardy Benson.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Packing
public import Clones
public import Gap

@[expose] public section

/-!
# The exact clique packing formula starts at exponential scale

The upper threshold is t² · 27^t. The lower threshold is at least the
diagonal Ramsey number, and is at least 2^⌊(t−3)/2⌋ for t ≥ 5.
-/

open Finset SimpleGraph

namespace Erdos1015

theorem books_cost_le {t : ℕ} (ht : 3 ≤ t) :
    bookBound t + (classicalRamsey t t - classicalRamsey t (t - 1)) * bookCost t ≤
      t^2 * 27^t := by
  let d := 2 ^ (t+t)
  let c := (3*t-2).choose (t-1)
  have hd : 0 < d := Nat.pow_pos (by decide)
  have hcount : classicalRamsey t t - classicalRamsey t (t - 1) ≤ d :=
    (Nat.sub_le ..).trans (ramsey_le t t)
  have hcost : bookCost t ≤ (t + t^2) * d := by
    unfold bookCost wingCount
    rw [add_mul, pow_two, mul_assoc]
    exact Nat.add_le_add_right ((Nat.sub_le t 1).trans (Nat.le_mul_of_pos_right t hd)) _
  have hpoly : 2 * (t^2 + 1) + (t + t^2) ≤ 4 * t^2 := by nlinarith
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
  calc
    _ ≤ 4 * (bookBound t + d * ((t + t^2) * d)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul hcount hcost) _)
    _ = 2 * (t^2+1) * (4 * (d * c)) + (t + t^2) * (4 * (d * d)) := by
      unfold bookBound wingCount c d
      ring
    _ ≤ 2 * (t^2+1) * 27^t + (t + t^2) * 27^t :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (choose_weight ht))
        (Nat.mul_le_mul_left _ (power_slack ht))
    _ ≤ 4 * (t^2 * 27^t) := by
      rw [← add_mul, ← mul_assoc]
      exact Nat.mul_le_mul_right _ hpoly

/-- No graph, Ramsey or asymptotic hypotheses are required. -/
theorem erdos_1015_single_exp {t n : ℕ} (ht : 3 ≤ t) (hn : t^2 * 27^t ≤ n) :
    f t n = erdos_1015.answer t n := by
  apply erdos_1015_books ht _ ((books_cost_le ht).trans hn)
  calc
    _ ≤ classicalRamsey t (t-1) := Nat.sub_le ..
    _ ≤ 2 ^ (t + (t-1)) := ramsey_le _ _
    _ ≤ 2 ^ (t+t) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 4 ^ t := by rw [← two_mul, pow_mul, show (2 : ℕ)^2 = 4 by decide]
    _ ≤ 27 ^ t := Nat.pow_le_pow_left (by decide) _
    _ ≤ t^2 * 27^t := Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ n := hn

theorem onset_upper {t : ℕ} (ht : 3 ≤ t) : onset t ≤ t^2 * 27^t :=
  Nat.sInf_le (s := {n | ∀ m ≥ n, f t m = erdos_1015.answer t m})
    (fun _ h => erdos_1015_single_exp ht h)

/-- The last obstruction is at least as late as the one obtained by
cloning a vertex of a diagonal critical graph. -/
theorem onset_sandwich {t : ℕ} (ht : 3 ≤ t) :
    classicalRamsey t t +
      2 * ((classicalRamsey t t - (classicalRamsey t (t-1) + t)) / (t-2)) ≤ onset t ∧
      onset t ≤ t^2 * 27^t := by
  refine ⟨onset_twins ht ?_, onset_upper ht⟩
  have hg := ramsey_gap ht
  have hd := Nat.mul_div_le (classicalRamsey t t - (classicalRamsey t (t-1) + t)) (t-2)
  omega

/-- The least threshold is bracketed uniformly for every t ≥ 5. -/
theorem onset_exponential {t : ℕ} (ht : 5 ≤ t) :
    max (classicalRamsey t t) (2^((t-3)/2)) ≤ onset t ∧ onset t ≤ t^2 * 27^t :=
  ⟨max_le ((Nat.le_add_right _ _).trans (onset_sandwich (by omega : 3 ≤ t)).1)
    (onset_exponential_lower ht), onset_upper (by omega)⟩

open Filter in
theorem erdos_1015_via_books :
    ∀ t ≥ 3, ∀ᶠ n in atTop, f t n = erdos_1015.answer t n :=
  fun t ht => eventually_atTop.mpr ⟨t^2 * 27^t, fun _ hn => erdos_1015_single_exp ht hn⟩

end Erdos1015

#print axioms Erdos1015.books_cost_le
#print axioms Erdos1015.erdos_1015_single_exp
#print axioms Erdos1015.onset_upper
#print axioms Erdos1015.onset_sandwich
#print axioms Erdos1015.onset_exponential
#print axioms Erdos1015.erdos_1015_via_books
