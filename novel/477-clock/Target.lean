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

namespace Clock
def Near (m s : Nat) (es : List E) : Prop :=
  ∃ (p : List Nat) (common drop extra : List E),
    p.Perm (List.range (m+1)) ∧ (chain p).Perm (common ++ drop) ∧
    es.Perm (common ++ extra) ∧ drop.length ≤ 2*s

-- Each block is a prefix ending immediately before a reflection or at the finish.
-- Suffix of s growth steps can erase at most 2*s path edges on the old vertices.
inductive Blocks : Nat → Nat → Nat → Prop where
| base {m s es} : Tail 0 m es → Near m s es → Blocks 0 m s
| more {c q m s es} : q ≤ m → Tail q m es → Near m s es →
    Blocks c q (s + (m-q)) → Blocks (c+1) m s

def Limit : Prop := ∀ c m s, Blocks c m s → m+s+1 ≤ 13*7^c*(s+1)
end Clock

namespace Clock
def flip (m : Nat) (e : E) : E := (m-e.2,m-e.1)
-- Edge lists may be reordered. Allow even disconnected intermediate states.
inductive History : Nat → Nat → List E → Prop where
| start : History 0 0 []
| step {c n es rest out} {a b : E} : History c n es →
    ((0,n+1)::es).Perm (a::rest) → b.1 ≤ b.2 → b.2 ≤ n+1 → wt a = wt b →
    (b::rest).Perm out → History c (n+1) out
| reflect {c n es} : History c n es → History (c+1) n (es.map (flip n))

def Actual : Prop := ∀ c m p es, History c m es → List.Perm p (List.range (m+1)) →
  es.Perm (chain p) → Blocks c m 0 ∧ m+1 ≤ 13*7^c
end Clock

namespace Clock
def Quadratic : Prop := ∀ c m p es, History c m es → List.Perm p (List.range (m+1)) →
  es.Perm (chain p) → m ≤ (c+1)*(8*(c+1)+2)
end Clock

namespace Clock
-- A vertex occurs at most D times in the endpoint list.
def DegreeCap (D : Nat) (es : List E) :=
  ∀ i, ((es.map Prod.fst).count i) + ((es.map Prod.snd).count i) ≤ D
def General : Prop := ∀ c m es D K, History c m es → DegreeCap D es →
  2*(m*K) ≤ D*((c+1)*(2*m+K*(K+1)))
end Clock
namespace Clock
def DegreeLimit : Prop := ∀ c m es D, History c m es → 0 < D → DegreeCap D es →
  m ≤ D*(c+1)*(2*(D*(c+1))+1)
end Clock
