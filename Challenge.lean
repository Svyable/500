module
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.EquivFin

/-!
# A six-tile obstruction and all its common periodic complements

At tile size 3990, the six explicit tiles share a lattice complement.
Every proper subfamily admits a common complement of least period
P = 3990 × 3991. The full family excludes this least period.
We classify every common complement with P as an ordinary period.
The two graph descriptions may overlap. No optimality is asserted.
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

/-- Row indices for the two prime labels. -/
abbrev Row := Fin 2
/-- Column indices for the three prime labels. -/
abbrev Col := Fin 3
/-- An index for one of the six tiles. -/
abbrev Cell := Row × Col

/-- The row primes 2 and 3. -/
def row (i : Row) : ℤ := if i = 0 then 2 else 3
/-- The column primes 5, 7 and 19. -/
def col (j : Col) : ℤ := if j = 0 then 5 else if j = 1 then 7 else 19
/-- The row offset is zero on multiples of the row prime. Otherwise it is 1 modulo 13 and 0 modulo 3990 and 307. -/
def a (i : Row) (x : ℤ) := if row i ∣ x then (0 : ℤ) else 9799440
/-- The column offset is zero on multiples of the column prime. Otherwise it is 1 modulo 307 and 0 modulo 3990 and 13. -/
def b (j : Col) (x : ℤ) := if col j ∣ x then (0 : ℤ) else 6120660
/-- Tile point with residue x modulo 3990. -/
def pt (e : Cell) (x : ℤ) := 3991*x + a e.1 x + b e.2 x
/-- The integer tile for a single grid cell, with indices from 0 through 3989. -/
def tile (e : Cell) := (Finset.range 3990).image fun x : ℕ => pt e x

/-- A graph modulo 3990 depending only on the input modulo q, with all
outputs in one residue class modulo r. Representatives can be arbitrary. -/
def Graph (C : Set ℤ) (q r : ℤ) : Prop :=
  ∃ f : ℤ → ℤ, (∀ x y, q ∣ x-y → 3990 ∣ f x - f y) ∧
    (∀ x y, r ∣ f x - f y) ∧ ∀ z, z ∈ C ↔ 3990 ∣ z - f z

/-- Compatibility at least period 3990 times 3991. -/
def Works (S : Finset (Finset ℤ)) : Prop :=
  ∃ C, (∀ A ∈ S, Tiles A C) ∧ Fundamental C (3990 * (3990 + 1))

/-- There are five distinct prime factors. -/
theorem count : (3990 : ℕ).primeFactors.card = 5 := by sorry

/-- Classification of all simultaneous complements with the specified period,
without requiring that it be their least period. -/
theorem classify (C : Set ℤ) :
    ((∀ t : ℤ, 15924090 ∣ t → ∀ x, x+t ∈ C ↔ x ∈ C) ∧
      ∀ e, Tiles (tile e) C) ↔ Graph C 13 6 ∨ Graph C 307 665 := by sorry

/-- Every subfamily of at most ω(3990) tiles works, but the family does not. -/
theorem lattice_counterexample :
    ∃ S : Finset (Finset ℤ), S = Finset.univ.image tile ∧ S.card = 6 ∧ (∀ A ∈ S, A.card = 3990 ∧ Tiles A {z | (3990 : ℤ) ∣ z}) ∧
      (∀ T ⊆ S, T.card ≤ (3990 : ℕ).primeFactors.card → Works T) ∧ ¬ Works S := by sorry

/-- A family violating the distinct-prime bound. -/
theorem counterexample :
    ∃ S : Finset (Finset ℤ), S.card = 6 ∧ (∀ A ∈ S, A.card = 3990) ∧
      (∀ T ⊆ S, T.card ≤ (3990 : ℕ).primeFactors.card → Works T) ∧ ¬ Works S := by sorry

end Grid
end Atlas426.Newman

namespace SixTiles

/-- A common complement of prescribed least period, using the addition bijection. -/
def Compatible (S : Finset (Finset ℤ)) (P : ℤ) : Prop :=
  ∃ C : Set ℤ, (∀ A ∈ S, Function.Bijective (fun p : ↥A × C => (p.1 : ℤ) + (p.2 : ℤ))) ∧
    0 < P ∧ ∀ t : ℤ, (∀ x : ℤ, x+t ∈ C ↔ x ∈ C) ↔ P ∣ t

/-- Six integer tiles share a lattice complement. Every proper subfamily
admits the prescribed least period, but the full family excludes it. -/
theorem obstruction :
    ∃ (m : ℕ) (S : Finset (Finset ℤ)), m = 3990 ∧ S.card = 6 ∧
      m.primeFactors.card < S.card ∧
      (∀ A ∈ S, A.card = m ∧ Function.Bijective
        (fun p : ↥A × {z : ℤ // (m : ℤ) ∣ z} => (p.1 : ℤ) + (p.2 : ℤ))) ∧
      (∀ T ⊂ S, Compatible T ((m : ℤ) * (m+1))) ∧
      ¬ Compatible S ((m : ℤ) * (m+1)) := by sorry

end SixTiles
