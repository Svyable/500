import Switch
set_option autoImplicit false
namespace Difference.Switch
open Point
variable {I : Type} [DecidableEq I] {K : List I}

def weight (K : List I) : Point I → Point I → Nat
  | A, A | B, B | Z, Z | A, B | B, A => 0
  | A, Z | Z, A | B, Z | Z, B => K.length
  | A, l i | A, r i | B, l i | B, r i
  | l i, A | r i, A | l i, B | r i, B => K.length + K.count i
  | Z, l i | Z, r i | l i, Z | r i, Z => 3 * K.count i
  | l i, l j | r i, r j => if i = j then 0 else 3 * (K.count i + K.count j)
  | l i, r j | r i, l j => if i = j then 2 * K.count i else 3 * (K.count i + K.count j)

set_option maxHeartbeats 1200000 in
theorem block_formula (K : List I) (x y : Point I) : dist (blocks K) R x y = weight K x y := by
  induction K with
  | nil => cases x <;> cases y <;> simp [dist,deficit,loss,count,blocks,weight]
  | cons i t ih =>
    change dist ([l i,r i] ++ blocks t) R x y = _
    rw [dist_append,ih]
    clear ih
    cases x <;> cases y <;>
      simp [dist,deficit,loss,count,past,R,arrow,weight,List.count_cons] <;> grind

def table (n : Nat) : Point I → Point I → Nat
  | A,A | B,B | Z,Z => 0
  | A,B | B,A => 5
  | A,Z | Z,A => n+2
  | B,Z | Z,B => n+5
  | A,l _ | A,r _ | l _,A | r _,A => n+4
  | B,l _ | B,r _ | l _,B | r _,B => n+3
  | Z,l _ | Z,r _ | l _,Z | r _,Z => 6
  | l i,l j | r i,r j => if i = j then 0 else 6
  | l i,r j | r i,l j => if i = j then 4 else 8

set_option maxHeartbeats 800000 in
theorem table_formula (all : Covers K) (nd : K.Nodup) (x y : Point I) :
    dist (inventory K) R x y = table K.length x y := by
  rw [inventory, dist_append, block_formula]
  have once (i : I) : K.count i = 1 := by rw [nd.count, ite_eq_left (all i)]
  cases x <;> cases y <;> simp [base,dist,deficit,loss,count,past,R,arrow,weight,table,once] <;> grind

end Difference.Switch
