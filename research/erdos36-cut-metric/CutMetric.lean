/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: MIT
Cut-metric constraints for Erdős 36 (minimum overlap).
-/
import Mathlib

open Finset
namespace Svyable.Erdos36

/-- Cross-colour indicator, written without a probability approximation. -/
def disagree (a b : Bool) : ℕ := if a = b then 0 else 1

def directed (a b : Bool) : ℕ := if a = true ∧ b = false then 1 else 0

theorem disagree_eq_two_directions (a b : Bool) :
    disagree a b = directed a b + directed b a := by
  cases a <;> cases b <;> decide

def fiveCut (a b c d e : Bool) : ℕ :=
  disagree a b + disagree a c + disagree a d + disagree a e +
  disagree b c + disagree b d + disagree b e +
  disagree c d + disagree c e + disagree d e

/-- Exact balanced-cut cap on five marks. Every cut of K5 crosses at most
six of its ten unordered pairs. Equality is attainable. -/
theorem five_cut_bound (a b c d e : Bool) : fiveCut a b c d e ≤ 6 := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem five_cut_sharp : fiveCut true true false false false = 6 := by decide

/-- A windowed lag count, preserving the exact boundary location. -/
def shiftCut (x : ℕ → Bool) (L t d : ℕ) : ℕ :=
  ∑ i ∈ range L, disagree (x (i+t)) (x (i+t+d))

def shiftDirected (x : ℕ → Bool) (L t d : ℕ) : ℕ :=
  ∑ i ∈ range L, directed (x (i+t)) (x (i+t+d))

def shiftReverse (x : ℕ → Bool) (L t d : ℕ) : ℕ :=
  ∑ i ∈ range L, directed (x (i+t+d)) (x (i+t))

/-- On a genuine binary partition a cut-count is exactly the sum of both
directed overlap counts. Neither orientation is silently discarded. -/
theorem shiftCut_eq_two_directions (x : ℕ → Bool) (L t d : ℕ) :
    shiftCut x L t d = shiftDirected x L t d + shiftReverse x L t d := by
  unfold shiftCut shiftDirected shiftReverse
  simp_rw [disagree_eq_two_directions]
  rw [Finset.sum_add_distrib]

/-- A five-mark inequality for every shift and every finite interval.
The shifted summation windows are retained, so there is no hidden
cyclic-boundary premise. This is a necessary realizability constraint
for an overlap profile. -/
theorem five_shift_cut (x : ℕ → Bool) (L s : ℕ) :
    shiftCut x L 0 s + shiftCut x L 0 (s+s) +
    shiftCut x L 0 (s+s+s) + shiftCut x L 0 (s+s+s+s) +
    shiftCut x L s s + shiftCut x L s (s+s) +
    shiftCut x L s (s+s+s) + shiftCut x L (s+s) s +
    shiftCut x L (s+s) (s+s) + shiftCut x L (s+s+s) s ≤ 6*L := by
  calc
    _ = ∑ i ∈ range L, fiveCut (x i) (x (i+s)) (x (i+s+s))
        (x (i+s+s+s)) (x (i+s+s+s+s)) := by
      simp only [shiftCut, fiveCut, Nat.add_zero, Finset.sum_add_distrib, Nat.add_assoc]
    _ ≤ ∑ _i ∈ range L, (6:ℕ) := Finset.sum_le_sum fun i _ =>
      five_cut_bound (x i) (x (i+s)) (x (i+s+s)) (x (i+s+s+s)) (x (i+s+s+s+s))
    _ = _ := by simp [Nat.mul_comm]

/-- A fractional five-point metric passing triangle and perimeter tests.
It is translation-invariant on the cyclic group of order five. -/
def fractionalLag (i j : Fin 5) : ℚ := if i = j then 0 else 5/8

theorem fractional_triangle (i j k : Fin 5) :
    fractionalLag i k ≤ fractionalLag i j + fractionalLag j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [fractionalLag]

theorem fractional_perimeter (i j k : Fin 5) :
    fractionalLag i j + fractionalLag j k + fractionalLag i k ≤ 2 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [fractionalLag]

/-- The correlation matrix of the fake lag metric is positive
semidefinite: it is a positive multiple of the centred simplex Gram
matrix. Explicit square decomposition, no numerical eigenvalue test. -/
theorem fractional_gram_nonneg (x : Fin 5 → ℚ) :
    0 ≤ ∑ i : Fin 5, ∑ j : Fin 5, x i * x j * (1-2*fractionalLag i j) := by
  have he : (∑ i : Fin 5, ∑ j : Fin 5, x i * x j * (1-2*fractionalLag i j)) =
      (1/4:ℚ)*((x 0-x 1)^2+(x 0-x 2)^2+(x 0-x 3)^2+(x 0-x 4)^2+
        (x 1-x 2)^2+(x 1-x 3)^2+(x 1-x 4)^2+
        (x 2-x 3)^2+(x 2-x 4)^2+(x 3-x 4)^2) := by
    norm_num [Fin.sum_univ_succ, fractionalLag]
    <;> ring
  rw [he]
  positivity

/-- But this same metric violates the K5 cut bound: triangle closure and
positive semidefinite correlation alone do not certify realizability. -/
theorem fractional_five_cut_fails :
    6 < fractionalLag 0 1 + fractionalLag 0 2 + fractionalLag 0 3 +
      fractionalLag 0 4 + fractionalLag 1 2 + fractionalLag 1 3 +
      fractionalLag 1 4 + fractionalLag 2 3 + fractionalLag 2 4 +
      fractionalLag 3 4 := by norm_num [fractionalLag]

end Svyable.Erdos36
#print axioms Svyable.Erdos36.disagree_eq_two_directions
#print axioms Svyable.Erdos36.five_cut_bound
#print axioms Svyable.Erdos36.five_cut_sharp
#print axioms Svyable.Erdos36.shiftCut_eq_two_directions
#print axioms Svyable.Erdos36.five_shift_cut
#print axioms Svyable.Erdos36.fractional_triangle
#print axioms Svyable.Erdos36.fractional_perimeter
#print axioms Svyable.Erdos36.fractional_gram_nonneg
#print axioms Svyable.Erdos36.fractional_five_cut_fails
