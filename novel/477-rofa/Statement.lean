import Init
namespace Rofa

/-- Edge (i,d) joins depth d to d+1 on leg i. -/
abbrev Edge (k n : Nat) := Fin k × Fin n
/-- The hub is none. Each remaining vertex is indexed by its incoming edge. -/
abbrev Vertex (k n : Nat) := Option (Edge k n)

def parent {k n} (e : Edge k n) : Vertex k n :=
  if e.2.val = 0 then none else some (e.1,⟨e.2.val-1,by omega⟩)

def difference {k n} (L : Vertex k n → Nat) (e : Edge k n) : Nat :=
  let x := L (parent e)
  let y := L (some e)
  (x-y)+(y-x)

/-- Both maps are bijective onto the indicated intervals. -/
def Solves {k n} (v : Vertex k n) (L : Vertex k n → Nat) : Prop :=
  L v = 0 ∧
  (∀ u, L u ≤ k*n) ∧
  (∀ u w, L u = L w → u = w) ∧
  (∀ x, x ≤ k*n → ∃ u, L u = x) ∧
  (∀ e, 0 < difference L e ∧ difference L e ≤ k*n) ∧
  (∀ e f, difference L e = difference L f → e = f) ∧
  (∀ x, 0 < x → x ≤ k*n → ∃ e, difference L e = x)

def Conjecture := ∀ k n : Nat, 0 < k → 0 < n →
  ∀ v : Vertex k n, ∃ L : Vertex k n → Nat, Solves v L
