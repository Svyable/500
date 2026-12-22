module
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section
namespace Trifference.ThreeBlock
open Finset
variable {W A B C : Type*}
def Apart (a : W → A) (x y z : W) : Prop :=
  a x ≠ a y ∧ a x ≠ a z ∧ a y ≠ a z

def Separates (s : Finset W) (a : W → A) (b : W → B) (c : W → C) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ≠ y → x ≠ z → y ≠ z →
    Apart a x y z ∨ Apart b x y z ∨ Apart c x y z

def Faithful (s : Finset W) (a : W → A) (b : W → B) (c : W → C) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, a x = a y → b x = b y → c x = c y → x = y
variable {s : Finset W} {a : W → A} {b : W → B}
theorem long_side [Fintype A] [Fintype B] {ink : W → Fin 4}
    (h : Separates s a b ink) (f : Faithful s a b ink)
    (ha : 2 ≤ Fintype.card A) (hb : 2 ≤ Fintype.card B) :
    3*Fintype.card A < 2*Fintype.card B → 2*s.card < 3*Fintype.card A + 2*Fintype.card B := by
  sorry
namespace Wide
theorem exact_wide (k t : ℕ) (ht : 0 < t) :
    IsGreatest {n : ℕ | ∃
      (a : Fin n → Fin (k+1) × Fin 4)
      (b : Fin n → (Fin (k+1) × Fin 6) ⊕ Fin t)
      (c : Fin n → Fin 4), Separates univ a b c ∧ Faithful univ a b c}
      (12*(k+1) + t - 1) := by
  sorry
end Wide
end Trifference.ThreeBlock
