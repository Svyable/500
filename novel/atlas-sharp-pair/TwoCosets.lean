import Std

namespace TwoCosets

/-- a and b count disjoint groups of points assigned to two cosets.
    m bounds the number of nonidentity elements in the subgroup union.
    Distinct ordered pairs within either group use distinct such elements. -/
theorem capacity (n a b m : Int)
    (outside : 7*(m+1) ≤ 3*(n*n+n+1))
    (unique : a*(a-1) + b*(b-1) ≤ m) :
    7*((a+b-1)*(a+b-1)) + 7 ≤ 6*(n*n+n+1) := by
  have sq : 0 ≤ (a-b)*(a-b) := by
    by_cases h : b ≤ a
    · exact Int.mul_nonneg (by omega) (by omega)
    · have p := Int.mul_nonneg (show 0 ≤ b-a by omega) (show 0 ≤ b-a by omega)
      simp only [Int.mul_sub, Int.sub_mul] at p ⊢
      omega
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, Int.mul_one, Int.one_mul] at sq unique ⊢
  simp only [Int.mul_comm] at sq unique ⊢
  omega

theorem noCover (n a b m : Int) (hn : 6 ≤ n)
    (outside : 7*(m+1) ≤ 3*(n*n+n+1))
    (unique : a*(a-1) + b*(b-1) ≤ m) : a+b ≠ n+1 := by
  intro h
  have z := capacity n a b m outside unique
  rw [show a+b-1 = n by omega] at z
  have sq := Int.mul_nonneg (show 0 ≤ n-6 by omega) (show 0 ≤ n by omega)
  rw [Int.sub_mul] at sq
  omega

/-- The split at order four survives all the way to an actual difference set. -/
def sample : List Nat := [3,6,12,7,14]
def differences := sample.flatMap fun i => sample.map fun j => (i+21-j)%21

theorem orderFour :
    sample.length = 5 ∧ sample.Nodup ∧
    (List.range 20).all (fun i => differences.count (i+1) == 1) = true ∧
    sample.all (fun i => i%3 == 0 || i%7 == 0) = true ∧
    [1,2,8,16].all (fun k => sample.all fun i => sample.contains ((k*i)%21)) = true ∧
    (8+16)%21 = (1+2)%21 := by decide

#print axioms capacity
#print axioms noCover
#print axioms orderFour
end TwoCosets
