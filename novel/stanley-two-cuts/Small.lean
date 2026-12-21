import Init
set_option maxHeartbeats 3000000

namespace Small

/-- Preorder sizes of the subtrees at the eight non-root vertices.
A subtree of order s occupies s consecutive preorder positions. -/
def left := [1,1,2,1,4,3,1,1]
def right := [1,3,2,1,4,1,1,1]

def ins (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b::l => if a ≤ b then a::b::l else b::ins a l

def one (t : List Nat) := t.foldr ins []

def two (t : List Nat) : List Nat :=
  one ((List.range t.length).flatMap fun p =>
    (List.range p).filterMap fun q =>
      let a := t[p]!
      let b := t[q]!
      let parts := if p < q+b then [a,b-a,9-b] else [a,b,9-a-b]
      if 1 ∈ parts then none else
        some (10 * parts.min?.getD 0 + parts.max?.getD 0))

def inside (t : List Nat) (a b : Nat) : Bool :=
  (List.range t.length).any fun p =>
    (List.range p).any fun q =>
      t[p]! == a && t[q]! == b && p < q+b

theorem collision :
    one left = one right ∧ two left = two right ∧
    inside left 3 4 = true ∧ inside right 3 4 = false := by decide +kernel

end Small
#print axioms Small.collision
