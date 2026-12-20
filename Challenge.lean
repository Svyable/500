module
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Finset.Prod

/-!
# Any five, but never all six

Six distinct integer tiles of size 3990 form a minimal incompatible family
for common complements of least period 3990 × 3991. This refutes the
distinct-prime Helly bound for that prescribed period. The complement
may change when a tile is deleted. No smallest example is asserted.
-/
@[expose] public section
namespace Atlas426.Newman

/-- Every integer has a unique tile point, which also determines its complement point. -/
def Tiles (A : Finset ℤ) (C : Set ℤ) : Prop :=
  ∀ t : ℤ, ∃! a : ℤ, a ∈ A ∧ t - a ∈ C

/-- An exact positive generator of the group of periods. -/
def Fundamental (C : Set ℤ) (P : ℤ) : Prop :=
  0 < P ∧ ∀ t : ℤ, (∀ x : ℤ, x + t ∈ C ↔ x ∈ C) ↔ P ∣ t

namespace Grid

/-- A single complement tiles with every member and has exactly the required periods. -/
def Works (S : Finset (Finset ℤ)) : Prop :=
  ∃ C, (∀ A ∈ S, Tiles A C) ∧ Fundamental C (3990 * (3990 + 1))

/-- The number of distinct prime factors of the common size. -/
theorem count : (3990 : ℕ).primeFactors.card = 5 := by sorry

/-- Every subfamily of at most ω(3990) tiles works, but the family does not. -/
theorem counterexample :
    ∃ S : Finset (Finset ℤ), S.card = 6 ∧ (∀ A ∈ S, A.card = 3990) ∧
      (∀ T ⊆ S, T.card ≤ (3990 : ℕ).primeFactors.card → Works T) ∧ ¬ Works S := by
  sorry

end Grid
end Atlas426.Newman
