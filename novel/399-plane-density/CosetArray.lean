import AllDimensions

/-!
Fixed-length sharp completion for three and four parallel planes.
A common array of eleven coordinates handles both cases.
-/
namespace TernaryDensity.Compact
open Plane
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 512
abbrev F := Fin 3
abbrev Label := Fin 4
abbrev Col := Fin 11

/-- Coordinate shifts on the four labels. The first label always has zero shift. -/
def g (a : Label) (i : Col) : F :=
  let t : F × F × F :=
    match i.val with
    | 0 => (2,1,0)
    | 1 => (0,0,0)
    | 2 => (1,1,2)
    | 3 => (2,1,1)
    | 4 => (1,2,0)
    | 5 => (2,1,0)
    | 6 => (1,2,1)
    | 7 => (1,0,2)
    | 8 => (1,1,1)
    | 9 => (1,2,0)
    | _ => (2,2,1)
  match a.val with
  | 0 => 0
  | 1 => t.1
  | 2 => t.2.1
  | _ => t.2.2

def u (p : Point) (i : Col) : F :=
  match i.val with
  | 0 | 10 => 0
  | 1 | 2 | 3 => p.2
  | 4 | 5 => p.1
  | 6 => p.1+p.2
  | _ => p.1-p.2

theorem linear : ∀ (x y : Point) (i : Col), u (diff x y) i = u x i - u y i := by
  apply (show (∀ a b c d i, u (diff (a,b) (c,d)) i = u (a,b) i - u (c,d) i) →
    ∀ x y i, u (diff x y) i = u x i - u y i from
      fun h x y => h x.1 x.2 y.1 y.2)
  decide

theorem tag : ∀ a b c : Label, a ≠ b → a ≠ c → b ≠ c →
    ∃ i : Col, (i=0 ∨ i=10) ∧ (i.val<10 ∨ a.val=3 ∨ b.val=3 ∨ c.val=3) ∧
      g a i ≠ g b i ∧ g a i ≠ g c i ∧ g b i ≠ g c i := by decide

def PairTest (a b : Label) (p q r t : F) : Prop :=
  ∃ i : Col, i.val < 10 ∧ g a i ≠ word g u a (p,q) i ∧
    g a i ≠ word g u b (r,t) i ∧ word g u a (p,q) i ≠ word g u b (r,t) i

instance (a b : Label) (p q r t : F) : Decidable (PairTest a b p q r t) := by
  unfold PairTest
  infer_instance

/-- Translate the first point to zero. The only potential mixed failures
have one common y, both labels in {0,1}, and three distinct x values. -/
theorem table : ∀ a b p q r t,
    (p,q) ≠ ((0,0) : Point) →
    (a=b → (r,t) ≠ ((0,0) : Point) ∧ (p,q) ≠ (r,t)) →
    (a.val < 2 → b.val < 2 → a ≠ b → q = 0 → t = 0 → r = 0 ∨ p = r) →
    PairTest a b p q r t := by decide +kernel

theorem fails : ¬∃ i, word g u 0 (0,0) i ≠ word g u 0 (1,0) i ∧
    word g u 0 (0,0) i ≠ word g u 1 (2,0) i ∧ word g u 0 (1,0) i ≠ word g u 1 (2,0) i := by
  decide
end TernaryDensity.Compact
