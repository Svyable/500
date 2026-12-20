module

public import Init

@[expose] public section
namespace Rigidity
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096


abbrev B := Fin 5
abbrev A := Fin 3
abbrev Matrix := B → B → Nat

/-- g voters on each unordered pair, in any proportions in the two directions. -/
def Balanced (w : Matrix) (g : Nat) : Prop :=
  ∀ i j, i ≠ j → w i j + w j i = g

/-- The six ordered counts on the triangle. -/
structure Triangle where
  ab : Nat
  ac : Nat
  ba : Nat
  bc : Nat
  ca : Nat
  cb : Nat

def first (t : Triangle) (i : A) : Nat :=
  if i = 0 then t.ab+t.ac else if i = 1 then t.ba+t.bc else t.ca+t.cb

def total (t : Triangle) := first t 0 + first t 1 + first t 2

def degree (t : Triangle) (i : A) : Nat :=
  first t i + (if i = 0 then t.ba+t.ca else if i = 1 then t.ab+t.cb else t.ac+t.bc)

/-- Support of a single selected triangle vertex after its worst triangle
outsider spoils the larger of the two incoming counts. -/
def safe (t : Triangle) (i : A) : Nat :=
  first t i + (if i = 0 then min t.ba t.ca else if i = 1 then min t.ab t.cb else min t.ac t.bc)

/-- All committee shapes, indexed by their number of triangle members.
The threshold q is measured in nineteenth-votes, i.e. 19 times the vote count.
There are no ballots crossing the two blocks. A singleton, pair or triple on
the five-side touches respectively 4, 7 or 9 unordered pairs. An outside
vertex can spoil just the votes it sends to selected vertices. -/
def Attain (t : Triangle) (w : Matrix) (g q : Nat) : Prop :=
  (∃ x y z : B, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    ∀ c, c ≠ x → c ≠ y → c ≠ z →
      q + 19*(w c x + w c y + w c z) ≤ 19*(9*g)) ∨
  (∃ (i : A) (x y : B), x ≠ y ∧
    q ≤ 19*(safe t i + 7*g) ∧
    ∀ c, c ≠ x → c ≠ y →
      q + 19*(w c x + w c y) ≤ 19*(degree t i + 7*g)) ∨
  (∃ (i : A) (x : B),
    q + 19*first t i ≤ 19*(total t + 4*g) ∧
    ∀ c, c ≠ x → q + 19*w c x ≤ 19*(total t + 4*g)) ∨
  q ≤ 19*total t

def target (t : Triangle) (g : Nat) := 10*(total t + 10*g)

def Cycle (t : Triangle) (g : Nat) : Prop :=
  t = ⟨3*g,0,0,3*g,3*g,0⟩ ∨ t = ⟨0,3*g,3*g,0,0,3*g⟩

theorem pair_bound {w : Matrix} {g : Nat} (hw : Balanced w g) :
    ∃ x y : B, x ≠ y ∧ ∀ c, c ≠ x → c ≠ y → 2*(w c x + w c y) ≤ 3*g := by sorry

theorem equality {w : Matrix} {g : Nat} (hw : Balanced w g) (t : Triangle) :
    ¬ Attain t w g (target t g + 1) ↔ Cycle t g := by sorry

theorem guarantee {w : Matrix} {g : Nat} (hw : Balanced w g) (t : Triangle) :
    Attain t w g (target t g) := by sorry

end Rigidity
