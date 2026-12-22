module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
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

namespace Profile
abbrev Hue := Fin 4
abbrev Mark := Hue → Fin 3
abbrev Tag := Mark × Mark × Hue
def left (e : Tag) := e.1
def right (e : Tag) := e.2.1
def hue (e : Tag) := e.2.2

def Legal (p q : Mark) (i : Hue) : Prop :=
  p i ≠ 0 ∧ q i ≠ 0 ∧
  (∀ j, p j ≠ 0 → q j ≠ 0 → j = i) ∧
  (p i = 2 → q i = 1 ∧ ∀ j, q j ≠ 0 → j = i) ∧
  (q i = 2 → p i = 1 ∧ ∀ j, p j ≠ 0 → j = i)

instance (p q : Mark) (i : Hue) : Decidable (Legal p q i) := by
  unfold Legal
  infer_instance

def load (x : Tag → ℕ) (side : Tag → Mark) (p : Mark) (i : Hue) :=
  ∑ e : Tag, if side e = p ∧ hue e = i then x e else 0

def need (x : Tag → ℕ) (side : Tag → Mark) (p : Mark) :=
  univ.sup fun i : Hue =>
    if p i = 2 then min 1 (load x side p i) else load x side p i

def Fits (m n : ℕ) (x : Tag → ℕ) : Prop :=
  (∀ e, x e ≠ 0 → Legal (left e) (right e) (hue e)) ∧
  (∑ p, need x left p) ≤ m ∧ (∑ p, need x right p) ≤ n

instance (m n : ℕ) (x : Tag → ℕ) : Decidable (Fits m n x) := by
  unfold Fits
  infer_instance

def score (m n : ℕ) (x : Tag → Fin (m*n+1)) : ℕ :=
  if Fits m n (fun e => (x e).val) then ∑ e, (x e).val else 0

def value (m n : ℕ) := univ.sup (score m n)

def answer (m n : ℕ) : ℕ :=
  if m = 0 ∨ n = 0 then 0
  else if m = 1 ∧ n = 1 then 4
  else if m = 1 ∨ n = 1 then m+n+1
  else max (m+n) (value m n)

def Code (m n k : ℕ) : Prop := ∃ (a : Fin k → Fin m) (b : Fin k → Fin n)
  (c : Fin k → Hue), Separates univ a b c ∧ Faithful univ a b c

theorem exact_four_all (m n : ℕ) : IsGreatest {k | Code m n k} (answer m n) := by
  sorry
end Profile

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
