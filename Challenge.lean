/-
Copyright 2026 The Formal Conjectures Authors (least-prime carrier and utility).
Copyright 2026 Sven Hardy Benson (formalization).
SPDX-License-Identifier: Apache-2.0
Source statement: FormalConjectures/ErdosProblems/457.lean, 81b9ece3370fcb843744d41c74fa69ae8a125ac4.
-/
module
public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic

/-!
# Erdős 457: coefficient-one upper bound

For a natural number n, q(n,k) is the least prime not dividing the product of
n+i for 1 ≤ i ≤ floor(k), with the usual natural floor. The theorem is the
existing FC solved upper-bound variant: q(n, log n) ≤ (1+o(1))(log n)^2.
It is NOT the open stronger coefficient-reduction variant or Erdős 1181.
-/

@[expose] public section

open Filter Real
open scoped Topology

/-- Exact FC utility from FormalConjecturesForMathlib/Data/Nat/Prime/Infinite.lean. -/
lemma Nat.exists_prime_not_dvd {n : ℕ} (hn : n ≠ 0) : ∃ p, p.Prime ∧ ¬p ∣ n := by
  let ⟨p, hnp, hp⟩ := (n + 1).exists_infinite_primes
  exact ⟨p, hp, not_dvd_of_pos_of_lt (by lia) (by lia)⟩

namespace Erdos457

/-- Exact FC carrier: the least prime not dividing the interval product. -/
noncomputable abbrev q (n : ℕ) (k : ℝ) : ℕ :=
    Nat.find (Nat.exists_prime_not_dvd (n := ∏ i ∈ Finset.Icc 1 ⌊k⌋₊, (n + i))
      (Finset.prod_ne_zero_iff.2 fun a ha => by aesop))

/-- The known coefficient-one eventual upper bound as stated in Formal Conjectures. -/
theorem erdos_457.variants.upper : ∃ error : ℕ → ℝ,
    error =o[Filter.atTop] (fun _ ↦ (1 : ℝ)) ∧ ∀ᶠ n in Filter.atTop,
      (q n (Real.log n) : ℝ) ≤ (1 + error n) * Real.log n ^ 2 := by
  sorry

end Erdos457
