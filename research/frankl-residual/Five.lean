/- Copyright 2026 Frontier contributors. Apache-2.0.
Polynomial criterion for the five-rotation trace construction in FiveCycle.py.
The combinatorial enumeration of coefficients is checked separately in Python. -/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace UnionClosed.Five
def total (q : ℕ) := 1 + 10*q + 10*q^3 + 5*q^4
def first (q : ℕ) := 1 + 9*q + 7*q^3 + 2*q^4
def twiceLast (q : ℕ) := 2 + 19*q + 17*q^3 + 6*q^4

def improves (q : ℕ) : Prop :=
  2 * first q < total q ∧ 3 * twiceLast q < 4 * total q

theorem exact_threshold (q : ℕ) : improves q ↔ 6 ≤ q := by
  constructor
  · intro h
    by_contra! e
    have cases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;>
      revert h <;> unfold improves <;> decide
  · intro h
    obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le h
    unfold improves first total twiceLast
    constructor <;> nlinarith only [Nat.zero_le x, Nat.zero_le (x^2), Nat.zero_le (x^3),
      Nat.zero_le (x^4)]

theorem exact_repetitions (r : ℕ) : improves (2^r) ↔ 3 ≤ r := by
  rw [exact_threshold]
  constructor
  · intro h
    by_contra! e
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show r ≤ 2 by omega)
    omega
  · intro h
    exact le_trans (by decide : 6 ≤ 2^3) (Nat.pow_le_pow_right (by decide) h)

theorem still_above_half (q : ℕ) : total q < twiceLast q := by
  unfold total twiceLast
  omega

theorem at_three : total 8 = 25681 ∧ first 8 = 11849 ∧ twiceLast 8 = 2*16717 := by decide
end UnionClosed.Five
