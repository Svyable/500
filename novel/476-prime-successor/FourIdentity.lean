import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.Lemmas

/-! The polynomial step of the written rank-four proof in FourSharp.md. -/
namespace Branching.Four
variable {K : Type*} [Field K] [CharP K 3]

def constraint (x y z : K) := x*y+x*z+y*z-x*y*z

/-- Determinant of the normalized matrix after subtracting its first row
from each other row and expanding along the first column. -/
def determinant (a b c d e f g h i : K) :=
  (a-1)*((e-1)*(i-1)-(f-1)*(h-1)) - (b-1)*((d-1)*(i-1)-(f-1)*(g-1))
  + (c-1)*((d-1)*(h-1)-(e-1)*(g-1))

set_option maxHeartbeats 1500000 in
/-- The moving-placement polynomial equals −1 under the star relations.
This concerns a scalar polynomial. The score expansion is a separate step. -/
theorem star_polynomial (a b c d e f g h i : K)
    (hc : c = -1-a-b) (hf : f = -1-d-e) (hg : g = -1-a-d)
    (hh : h = -1-b-e) (hi : i = 1+a+b+d+e)
    (r : a*((e-1)*(i-1)-(f-1)*(h-1)) + determinant a b c d e f g h i = 0)
    (u : constraint a b c = 0) (v : constraint d e f = 0) (w : constraint g h i = 0) :
    a*f*h+a*f+a*h+b*d+b*f*g+b*g+c*d*h+c*d+c*g = -1 := by
  have eq : a*f*h+a*f+a*h+b*d+b*f*g+b*g+c*d*h+c*d+c*g + 1 +
      constraint a b c + constraint d e f + constraint g h i +
      (a*((e-1)*(i-1)-(f-1)*(h-1)) + determinant a b c d e f g h i) =
      -3*(a^2+2*a*b+2*a*d+7*a*e+4*a+b^2-4*b*d+b*e+d^2+d*e+e^2+3*e) := by
    rw [hc,hf,hg,hh,hi]
    unfold constraint determinant
    ring
  have three : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  rw [u,v,w,r,three] at eq
  exact eq_neg_of_add_eq_zero_left (by simpa using eq)

end Branching.Four
#print axioms Branching.Four.star_polynomial
