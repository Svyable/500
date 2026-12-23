import Solution
open Clock
def zig := [0,12,1,11,2,10,3,9,4,8,5,7,6]
example : zig.Perm (List.range 13) := by decide
example : ((chain zig).map wt).Perm (List.range' 1 12) := by decide
example : ¬ Tail 0 12 (chain zig) := by
  intro h
  have t := obstruction 0 12 _ zig [] 0 h (by decide) (by simp)
  exact (by decide : ¬ (12*(12+1) ≤ (6*(([] : List Nat).length)+12)*12 + 2*0*0)) t
