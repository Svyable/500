import Init
namespace Clock
abbrev E := Nat × Nat
def edge (a b : Nat) : E := (min a b, max a b)
def wt (e : E) := e.2 - e.1
-- Deliberate relaxation: no connectivity test, and the edge may be unchanged.
inductive Tail (q : Nat) : Nat → List E → Prop where
| start {es : List E} : es.length = q → (∀ e ∈ es, e.1 ≤ e.2 ∧ e.2 ≤ q) →
    2*(es.map wt).sum = q*(q+1) → Tail q q es
| step {n es rest} {a b : E} : Tail q n es →
    ((0,n+1)::es).Perm (a::rest) → b.1 ≤ b.2 → b.2 ≤ n+1 → wt a = wt b →
    Tail q (n+1) (b::rest)

def chain : List Nat → List E
| x::y::xs => edge x y :: chain (y::xs)
| _ => []

def Bound : Prop := ∀ (q m : Nat) (es : List E) (path leaves : List Nat) (root : Nat),
  Tail q m es → (path ++ leaves).Perm (List.range (m+1)) →
  es.Perm (chain path ++ leaves.map (edge root)) →
  m*(m+1) ≤ (6*leaves.length+12)*m + 2*q*q
end Clock

namespace Clock
-- Every final segment of length m-r within the last half.
def Late : Prop := ∀ (q r m : Nat) (es : List E) (path leaves : List Nat) (root : Nat),
  q ≤ r → r ≤ m → m ≤ 2*r+1 → Tail q m es →
  (path ++ leaves).Perm (List.range (m+1)) →
  es.Perm (chain path ++ leaves.map (edge root)) →
  m ≤ r + 3*leaves.length + 6
end Clock
