/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.GCD.Basic

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Zaremba's problem via binary exponents and descent from multiples

For a denominator q the minimax function minimizes the largest Euclidean digit
over all reduced fractions in [0,1) with that denominator. For q ≥ 2 the
initial zero has no effect and the last quotient is at least two.

The first five definitions follow Formal Conjectures proposal #3838 at
30bf2ffa95ff14aa150db63902fc1d44bf479515. The radical statement is
Nikita Shulga's Theorem 1.2 (doi:10.1112/blms.13087).

The unrestricted uniform and sharp assertions occur only in equivalences.
The simultaneous lift allows arbitrary growth in Q. The uniform criterion
requires both the multiplier and the digit bound to be uniform.
-/

namespace ZarembaConjecture

/-- The finite list of partial quotients in the simple continued fraction expansion of a
nonnegative rational `a / d` with positive denominator. -/
def partialQuotients : ℕ → ℕ → List ℕ
  | _, 0 => []
  | a, d + 1 => a / (d + 1) :: partialQuotients (d + 1) (a % (d + 1))
termination_by _ d => d
decreasing_by exact Nat.mod_lt _ (Nat.succ_pos _)

/-- The maximum partial quotient of `a / d`, taking the value `0` when `d = 0`. -/
def maxPartialQuotient (a d : ℕ) : ℕ := (partialQuotients a d).toFinset.sup id

/-- The residues `a < d` that are coprime to `d`. -/
def coprimeResidues (d : ℕ) : Finset ℕ := {a ∈ Finset.range d | d.Coprime a}

/-- Minimize the largest digit over coprime residues. For denominators at least two
these residues are positive. At one the only candidate is zero. At zero the set
is empty and the default value is zero. -/
def minmaxPartialQuotient (d : ℕ) : ℕ :=
  ((coprimeResidues d).image fun a ↦ maxPartialQuotient a d).min.untopD 0

/-- The supremum over all denominators, allowing infinity. -/
noncomputable def maxminmaxPartialQuotient : ℕ∞ :=
  ⨆ d, (minmaxPartialQuotient d : ℕ∞)

/-- Worst optimal digit bound on a set of denominators. -/
noncomputable def spectrum (S : ℕ → Prop) : ℕ∞ :=
  ⨆ q, ⨆ (_ : S q), (minmaxPartialQuotient q : ℕ∞)

end ZarembaConjecture

namespace ProofAtlas500.Zaremba

/-- Seeds with low binary columns chosen independently from 1, 2, 3, 5 and 6.
The column 5 requires the corresponding bits of both other exponents to vanish. -/
def Covered (q : ℕ) : Prop :=
  ∃ s j a b d : ℕ,
    (s = 1 ∨ (∃ c : ℕ, 1 ≤ c ∧ c ≤ 68 ∧ s = 7^c) ∨
      (∃ c : ℕ, 1 ≤ c ∧ c ≤ 56 ∧ s = 11^c)) ∧
    a < 2^j ∧ b < 2^j ∧ d < 2^j ∧
    (∀ i < j, d / 2^i % 2 = 1 → a / 2^i % 2 = 0 ∧ b / 2^i % 2 = 0) ∧
    q = 2^a * 3^b * 5^d * s^(2^j)

end ProofAtlas500.Zaremba

namespace ProofAtlas500.Publication
open ZarembaConjecture ProofAtlas500.Zaremba

/-- Shulga’s radical bound, with the two power families excluded. -/
theorem radical (q : ℕ) (hq : 2 ≤ q)
    (h₂ : ∀ n : ℕ, q ≠ 2^n) (h₃ : ∀ n : ℕ, q ≠ 3^n) :
    minmaxPartialQuotient q ≤ (∏ p ∈ q.primeFactors, p) - 1 :=
  by sorry

/-- The product bound only needs to hold separately for each column of bits. -/
theorem binary (q k : ℕ) (hq : 2 ≤ q) (hk : 3 ≤ k)
    (hc : ∀ i : ℕ, (∏ p ∈ q.primeFactors, p ^ (q.factorization p / 2^i % 2)) ≤ k+1) :
    minmaxPartialQuotient q ≤ k :=
  by sorry

/-- The best uniform bound on the specified family is exactly five. -/
theorem sharp_family : spectrum Covered = 5 :=
  by sorry

/-- The global sharp assertion reduces to the complementary denominators. -/
theorem remaining :
    maxminmaxPartialQuotient = 5 ↔
      ∀ q : ℕ, 2 ≤ q → ¬ Covered q → minmaxPartialQuotient q ≤ 5 :=
  by sorry

/-- Arbitrarily large reduced lifts simultaneously realize both residues with digits at most two. -/
theorem local_pairs (m N q a : ℕ) (hm : 0 < m) (hc : a.Coprime q) :
    ∃ Q A : ℕ, N ≤ Q ∧ Q % m = q % m ∧ A % m = a % m ∧ 1 ≤ A ∧ A < Q ∧
      A.Coprime Q ∧ ∀ d ∈ partialQuotients Q A, d ≤ 2 :=
  by sorry

/-- Every denominator has arbitrarily large multiples with digit bound two. -/
theorem large_multiples (q N : ℕ) (hq : 2 ≤ q) :
    ∃ t : ℕ, N ≤ t ∧ minmaxPartialQuotient (t*q) ≤ 2 :=
  by sorry

/-- A bound for a multiple transfers back with explicit loss in the multiplier. -/
theorem descent (q t k : ℕ) (hq : 2 ≤ q) (ht : 0 < t)
    (h : minmaxPartialQuotient (t*q) ≤ k) :
    minmaxPartialQuotient q ≤ t*(k+2)-1 :=
  by sorry

/-- Uniform Zaremba is equivalent to bounded multipliers and digits on proper multiples. -/
theorem uniform_iff :
    maxminmaxPartialQuotient < ⊤ ↔ ∃ C k : ℕ, ∀ q : ℕ, 2 ≤ q →
      ∃ t : ℕ, 2 ≤ t ∧ t ≤ C ∧ minmaxPartialQuotient (t*q) ≤ k :=
  by sorry

end ProofAtlas500.Publication
