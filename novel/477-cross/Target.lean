import ClockBase
namespace Cross
open Clock List
def offset (a : Nat) (e : E) : E := (a+e.1,a+e.2)
def place (q a : Nat) (e : E) : E := (a-e.1,q+a+e.2)
def expand (q a : Nat) (es xs : List E) := xs.map (place q a) ++ es.map (offset a)

-- An edge order that starts at L0 and adds a fresh vertex every time.
def sprout : List Nat → List Nat → List E → Bool
| _, _, [] => true
| l, r, (i,j)::xs =>
    (l.contains i != r.contains j) && sprout (i::l) (j::r) xs
def valid (a b : Nat) (xs : List E) : Bool :=
  xs.length == a+b && xs.all (fun e => decide (e.1 ≤ a ∧ 0 < e.2 ∧ e.2 ≤ b)) &&
  sprout [0] [] xs

inductive Trace : Nat → Nat → List E → Prop where
| start : Trace 0 0 []
| step {a b i j : Nat} {xs rest ys : List E} {u v : E} :
    Trace a b xs → (i = a+1 ∧ j = b ∨ i = a ∧ j = b+1) →
    ((i,j)::xs).Perm (u::rest) → (v::rest).Perm ys →
    u.1 + u.2 = v.1 + v.2 → valid i j ys → Trace i j ys

def Lift : Prop := ∀ a b xs, Trace a b xs → ∀ c q es, History c q es →
    ∃ d, History d (q+a+b) (expand q a es xs)

-- Vertices in spine order followed by each arm in outward order.
def paths (q : Nat) (rev : Bool) : List (List Nat) :=
  let r := fun j => q+6+j
  if rev then [[6,r 5,0], [6,r 1,5,r 2,4,r 4], [r 5,3,r 6,2,r 3], [0,r 7,1]]
  else [[6,r 3,0], [6,r 1,5,r 5,3,r 4], [r 3,4,r 2], [0,r 7,1,r 6,2]]

def Join : Prop := ∀ rev : Bool, ∃ xs, Trace 6 7 xs ∧
  ∀ c q es, History c q es →
    let out := expand q 6 es xs
    (xs.map (place q 6)).Perm ((paths q rev).flatMap chain) ∧
    (∃ d, History d (q+13) out) ∧ (out.map wt).Perm (range' 1 (q+13))
end Cross

namespace Cross
-- Each arm starts at one of 0, y, A. Tags carry the start vertex
-- on the first step and then use the preceding vertex.
inductive Source where | zero | middle | last | prev
abbrev Rule := Bool × Source
def arm : Nat → Bool → Source → List Rule
| 0,_,_ => []
| n+1,r,s => (r,s)::arm n (!r) .prev
def rules (c : Nat) (rev : Bool) :=
  arm c true .zero ++ arm (if rev then 4 else 2) false .middle ++
  arm (if rev then 2 else 4) true .last

def fromRank (A y p : Nat) : Source → Nat
| .zero => 0
| .middle => y
| .last => A
| .prev => p

-- Free left and right indices and unused edge sums, each spent once.
def Assign (A y : Nat) : List Rule → Nat → List Nat → List Nat → List Nat → Prop
| [],_,_,_,_ => True
| (r,s)::rs,p,l,h,w => ∃ x ∈ (if r then h else l),
    x + fromRank A y p s ∈ w ∧
    Assign A y rs x (if r then l else l.erase x) (if r then h.erase x else h)
      (w.erase (x + fromRank A y p s))

def Possible (c : Nat) (rev : Bool) :=
  let A := 4+c/2
  let B := 4+(c+1)/2
  ∃ y ∈ List.range' 1 B, Assign A y (rules c rev) 0
    (List.range' 1 (A-1)) ((List.range' 1 B).erase y)
    (((List.range' 1 (A+B)).erase y).erase (A+y))

def Threshold : Prop := ∀ c : Nat, c ≤ 5 → ∀ rev, Possible c rev ↔ c = 5
end Cross
