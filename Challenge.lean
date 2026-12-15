module

public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Combinatorics.Derangements.Finite

/-! Independent statement for the online Rota game. Columns are indexed by slots.
A row permutation maps a slot to a basis vector. The terminal determinant
uses those vectors as columns. Only this specification contains placeholders. -/
@[expose] public section

open Finset Equiv Matrix Function
open scoped Classical
namespace ThreeMarks
abbrev Board (I : Type) := I → Perm I
end ThreeMarks
open ThreeMarks

namespace Branching
/-- Product of the successive branching factors ⌈t/k⌉, starting with t = 1. -/
def quota (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n / k + 1) * quota k n

section
variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]
/-- The adversary sees the row placements so far. It may choose the next
row index, the next invertible basis and its forbidden permutations afresh. -/
def Resilient : ℕ → Finset I → (I → Matrix I I K) → Board I → Prop
  | 0, s, B, p => s = univ ∧ ∀ j, (Matrix.of fun x i => B i (p i j) x).det ≠ 0
  | n+1, s, B, p =>
    ∀ l ∉ s, ∀ A : Matrix I I K, A.det ≠ 0 →
    ∀ bad : Finset (Perm I), bad.card < quota (s.card + 1) (Fintype.card I) →
    ∃ r ∉ bad, Resilient n (insert l s) (update B l A) (update p l r)

end

def secondBound (m : ℕ) := (2*m^2 + 2*m - 2) * (m-1).factorial ^ 2

section
variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => Option (ZMod p)
variable {K : Type*} [Field K] [CharP K p]

/-- At least this many distinct second moves support the full adaptive game. -/
theorem resilient_winners {m : ℕ} (hm : 3 ≤ m) (shape : p+1 = 2*m)
    {a b : D} (ab : a ≠ b) (A B : Matrix D D K) (ha : A.det ≠ 0)
    (hb : B.det ≠ 0) (ρ : Perm D) :
    secondBound m ≤ (univ.filter fun r : Perm D => Resilient (p-1) {b,a}
      (update (update (fun _ => 1) a A) b B)
      (update (update (fun _ => 1) a ρ) b r)).card := by sorry

end

section
local notation "D" => Option (ZMod 3)
variable (K : Type*) [Field K] [CharP K 3]
/-- The upper bound of nine is attained on this input with all later vetoes. -/
theorem repeated_four_exact {a b : D} (ab : a ≠ b) :
    (univ.filter fun r : Perm D => Resilient 2 {b,a}
      (update (update (fun _ => 1) a (1 : Matrix D D K)) b 1)
      (update (update (fun _ => 1) a (1 : Perm D)) b r)).card = 9 := by sorry
end

section
local notation "D" => Option (ZMod 3)
local notation "F" => ZMod 3
/-- The largest uniform number of winning second placements in rank four
over the prime field is nine, even with the later adaptive vetoes. -/
theorem ternary_optimal (k : ℕ) :
    (∀ a b : D, a ≠ b → ∀ A B : Matrix D D F, A.det ≠ 0 → B.det ≠ 0 →
      ∀ ρ : Perm D, k ≤ (univ.filter fun r : Perm D => Resilient 2 {b,a}
        (update (update (fun _ => 1) a A) b B)
        (update (update (fun _ => 1) a ρ) b r)).card) ↔ k ≤ 9 := by sorry
end
end Branching
