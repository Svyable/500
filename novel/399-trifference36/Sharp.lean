-- Six holes suffice to break completion even with a third full plane.
namespace DenseSharp
set_option maxHeartbeats 0
def word (c i : Nat) : List Nat :=
  let a := i % 3
  let b := i / 3
  let p := (a+b)%3
  let m := (a+2*b)%3
  [a,b,p,(p+c%2)%3,m,(m+c)%3,(m+2*c)%3,a,(a+c/2)%3,(a+2*(c/2))%3,c]

def plane (c : Nat) := (List.range 9).map (word c)
def full := plane 0 ++ plane 1 ++ plane 2
def retained := [1,2,4,5,7,8].map (word 0) ++ [0,1,3,4,6,7].map (word 1) ++ plane 2

def separates : List Nat → List Nat → List Nat → Bool
  | a::x, b::y, c::z => (a != b && b != c && a != c) || separates x y z
  | _, _, _ => false

def pairs (x : List Nat) : List (List Nat) → Bool
  | [] => true
  | y::ys => ys.all (separates x y) && pairs x ys

def check : List (List Nat) → Bool
  | [] => true
  | x::xs => pairs x xs && check xs

theorem shape : full.length = 27 ∧ full.Nodup ∧
    full.all (fun w => w.length == 11 && w.all (· < 3)) = true ∧
    retained.length = 21 ∧ retained.Nodup ∧
    retained.all (fun w => full.contains w) = true := by decide

theorem sharp : check (plane 0) = true ∧ check retained = true ∧
    check full = false ∧ separates (word 0 0) (word 0 4) (word 1 4) = false := by decide
#print axioms shape
#print axioms sharp
end DenseSharp

namespace DenseSharp

-- The same five-hole bound is sharp for four parallel planes.
def offsets : List (List Nat) :=
  [[0,0,0,0,0,0,0,0,0,0,0],
   [0,1,2,0,1,1,2,2,2,0,2],
   [0,2,1,0,2,1,0,0,0,1,1],
   [0,2,1,0,1,0,0,1,0,2,1]]

def row (i : Nat) : List Nat :=
  let a := i % 3
  let b := i / 3
  let p := (a+b)%3
  let m := (a+2*b)%3
  [a,a,a,b,b,p,p,m,m,0,0]

def point (c i : Nat) := List.zipWith (fun x y : Nat => (x+y)%3) (row i) (offsets.getD c [])
def block (c : Nat) := (List.range 9).map (point c)
def four := block 0 ++ block 1 ++ block 2 ++ block 3
def thirty := block 0 ++ block 1 ++ [0,1,2,3,4,5].map (point 2) ++ [0,1,2,6,7,8].map (point 3)

theorem fourShape : four.length = 36 ∧ four.Nodup ∧
    four.all (fun w => w.length == 11 && w.all (· < 3)) = true ∧
    thirty.length = 30 ∧ thirty.Nodup ∧
    thirty.all (fun w => four.contains w) = true := by decide

theorem fourSharp : check thirty = true ∧ check four = false := by decide
#print axioms fourShape
#print axioms fourSharp
end DenseSharp
