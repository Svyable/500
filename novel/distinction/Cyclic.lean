import Init
set_option autoImplicit false
namespace Distinction.Cyclic

-- Units of 1/N. Coordinate zero is initially missing. After t shifts
-- the k occupied coordinates are all coordinates except t mod (k+1).
def weight (N j : Nat) := N-j
def value (k N t : Nat) :=
  ((List.range k).map (fun i => weight N ((t+(i+1))%(k+1)))).sum

private theorem slide (f : Nat → Nat) (k : Nat) :
    (List.range k |>.map (fun i => f (i+1))).sum + f 0 =
    ((List.range k).map f).sum + f k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.map_append,List.map_append,List.sum_append,List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega

theorem shift_balance (k N t : Nat) (ht : t < k) :
    value k N (t+1) + weight N (t+1) = value k N t + weight N t := by
  let f := fun i => weight N ((t+(i+1))%(k+1))
  have e := slide f k
  have a : f 0 = weight N (t+1) := by
    unfold f
    rw [Nat.mod_eq_of_lt (by omega : t+(0+1)<k+1)]
  have b : f k = weight N t := by
    unfold f
    rw [Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have c : (fun i => f (i+1)) = (fun i => weight N ((t+1+(i+1))%(k+1))) := by
    funext i
    unfold f
    rw [show t+(i+1+1) = t+1+(i+1) by omega]
  rw [a,b,c] at e
  exact e

theorem static_attained (k N t : Nat) (fit : N ≤ k) (before : t < N) :
    value k N (t+1) = value k N t + 1 := by
  have e := shift_balance k N t (by omega)
  unfold weight at e
  omega

theorem exact_ramp (k N t : Nat) (fit : N ≤ k) (before : t ≤ N) :
    value k N t = value k N 0 + t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [static_attained k N t fit before,ih (by omega)]
    omega
end Distinction.Cyclic
