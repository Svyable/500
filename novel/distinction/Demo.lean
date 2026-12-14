import Search
namespace Difference.Demo

def equi (n r : Nat) (x y : Fin n) : Nat := if x = y then 0 else r
def line (x y : Fin 4) := 2 * ((x.val - y.val) + (y.val - x.val))

-- Run the executable inverse. These checks are separate from the proofs.
#guard (rows (List.finRange 2) (equi 2 1) 0).isEmpty
#guard (rows (List.finRange 3) (equi 3 4) 0).length == 1
#guard (rows (List.finRange 4) line 0).length == 2
#guard !(ambiguous (List.finRange 4) line 0)
#guard (rows (List.finRange 4) (equi 4 4) 0).length == 15
#guard ambiguous (List.finRange 4) (equi 4 4) 0

end Difference.Demo
#guard Difference.rigid (List.finRange 4) Difference.Demo.line 0
