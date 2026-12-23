import Target
open Pivot
def possible (b : Nat) : Bool :=
  [false,true].any (fun t => rank 5 (b+1) (mark 3 2 t) == 6)
example : possible 3 = true := by decide
example : possible 8 = true := by decide
