import Rectangle

/-! Atlas 258. Four-row test for a proposed order-2676 Hadamard matrix.
A true entry represents -1. The rows need not be normalized in advance. -/
namespace Atlas.Hadamard
open Rect

abbrev Row := Nat → Bool
def bit (p : Bool) : Nat := if p then 1 else 0
def dist (I : IDs) (a b : Row) := total I fun i => bit (a i != b i)
def oddCols (I : IDs) (a b c d : Row) :=
  total I fun i => bit ((a i != b i) != (c i != d i))
def lone (I : IDs) (a b c d : Row) :=
  total I fun i => bit ((a i != b i) && (a i != c i) && (a i != d i))

theorem four_rows (I : IDs) (a b c d : Row) :
    oddCols I a b c d + dist I a b + dist I a c + dist I a d =
    dist I b c + dist I b d + dist I c d + 4 * lone I a b c d := by
  have local_id (w x y z : Bool) :
      bit ((w != x) != (y != z)) + bit (w != x) + bit (w != y) + bit (w != z) =
      bit (x != y) + bit (x != z) + bit (y != z) +
      4 * bit ((w != x) && (w != y) && (w != z)) := by
    cases w <;> cases x <;> cases y <;> cases z <;> decide
  induction I with
  | nil => rfl
  | cons i I ih =>
    have := local_id (a i) (b i) (c i) (d i)
    simp only [oddCols, dist, lone, total, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- Equal pair distances force the product-row sum to be 4 modulo 8.
In particular an exact four-way balance assumption would discard every solution. -/
theorem obstruction2676 (I : IDs) (a b c d : Row) (size : I.length = 2676)
    (ab : dist I a b = 1338) (ac : dist I a c = 1338) (ad : dist I a d = 1338)
    (bc : dist I b c = 1338) (bd : dist I b d = 1338) (cd : dist I c d = 1338) :
    oddCols I a b c d = 4 * lone I a b c d ∧
    ((I.length : Int) - 2 * (oddCols I a b c d : Int)) % 8 = 4 ∧
    oddCols I a b c d ≠ 1338 := by
  have := four_rows I a b c d
  omega

#print axioms four_rows
#print axioms obstruction2676
end Atlas.Hadamard
