import Init

namespace Trifference.ThreeBlock.Matrix
set_option autoImplicit false

def tot (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => tot f n + f n

def every (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && every f n

def pop (d x : Nat) := tot (fun i => (x >>> i) % 2) d

def mass (d : Nat) (L : List Nat) := (L.map (pop d)).sum

def key : List Nat → Nat
  | [] => 0
  | x::l => x + 32 * key l

def req (z i : Nat) := (z >>> (5*i)) % 32

def win (z x i : Nat) := if x &&& req z i = req z i then 1 else 0

def tour (d z : Nat) :=
  every (fun i => every (fun j => (req z i).testBit j || (req z j).testBit i) d) d

def value (d : Nat) (L : List Nat) (w : Nat → Nat → Nat) :=
  (L.map fun x => tot (fun i => if x.testBit i then w x i else 0) d).sum

def price (z : Nat) := (z >>> 26) % 256

def fee (d z x i : Nat) := (z >>> (34 + 8*(i+d*x))) % 256

def best (d z t i : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => max (if x &&& t = 2^i then fee d z x i else 0) (best d z t i xs)

def free (t : Nat) (L : List Nat) := (L.filter fun x => x &&& t == 0).length

def dual (d z : Nat) (L : List Nat) :=
  every (fun t => decide (tot (fun i => best d z t i L) d + free t L ≤ price z)) (2^d)

def limit (d m : Nat) := if d = 4 then 8 else if m = 17 then 5 else 0

def check (d z : Nat) (L : List Nat) :=
  if z < 33554432 then
    tour d z && decide (10 ≤ value d L (win z))
  else
    dual d z L && decide ((d = 4 ∧ mass d L = 16 ∨ d = 5 ∧ (mass d L = 17 ∨ mass d L = 18)) ∧
      9 * price z ≤ value d L (fee d z) + limit d (mass d L))

def walk (d : Nat) (cert : Nat → Nat) : Nat → Nat → Nat → List Nat → Bool
  | 0, _, k, L => if k = 0 then check d (cert (key L)) L else true
  | n+1, hi, k, L =>
    if k > (n+1)*d then true else
    every (fun x => walk d cert n (x+1) (k - pop d x) (x::L)) hi

def covers (d : Nat) (cert : Nat → Nat) :=
  walk d cert (10-d) (2^d) (if d ≤ 3 then d+13 else d+12) []

end Trifference.ThreeBlock.Matrix
