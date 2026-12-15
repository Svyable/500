/-! A concrete obstruction to a support-only proof at 16 doubled groups.
This is a binary heavy-support multiset, NOT a ternary trifferent code. -/
namespace Atlas399.SupportWitness

def singles : List Nat := [22,25,37,42,86,89,101,106]
def doubles : List Nat := [259,529,518,76,296,208,672,448,139,389,609,178,834,652,308,792]
def rows : List Nat := singles ++ doubles ++ doubles
def bit (a i : Nat) : Bool := (a / 2 ^ i) % 2 == 1
def weight (a : Nat) : Nat := ((List.range 10).filter (bit a)).length

theorem witness_distinct : (singles ++ doubles).Nodup := by decide
theorem witness_sizes : singles.length = 8 ∧ doubles.length = 16 ∧ rows.length = 40 := by decide
theorem witness_weights :
    (rows.filter fun a => weight a == 3).length = 20 ∧
    (rows.filter fun a => weight a == 4).length = 20 := by decide
theorem witness_moments :
    ((List.range 10).all fun i => (rows.filter fun a => bit a i).length == 14) = true ∧
    ((List.range 10).all fun i => (List.range 10).all fun j =>
      i == j || (rows.filter fun a => bit a i && bit a j).length == 4) = true := by decide

def singleton (a b c : Nat) : Bool :=
  (List.range 10).any fun i =>
    let x := bit a i
    let y := bit b i
    let z := bit c i
    (x && !y && !z) || (!x && y && !z) || (!x && !y && z)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem witness_thin :
    ((List.range 40).all fun i => (List.range 40).all fun j =>
      (List.range 40).all fun k => !(i < j && j < k) ||
        singleton (rows.getD i 0) (rows.getD j 0) (rows.getD k 0)) = true := by decide

#print axioms witness_distinct
#print axioms witness_sizes
#print axioms witness_weights
#print axioms witness_moments
#print axioms witness_thin
end Atlas399.SupportWitness
