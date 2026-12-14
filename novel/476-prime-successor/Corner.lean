import Quadratic

/-! Scalar elimination in the concentrated case. The input equations
are the normalized aligned triple, displaced triple and reversed pair.
The deduction of the inputs from small support is in CORNERS.md. -/
namespace PrimeRota.Corner
variable {K : Type*} [Field K]

def aligned (d b y : K) :=
  -3*b*d^2 + 3*b*d*y - b*d - 2*b*y - 3*d^2 + 3*d*y + 2*d + y

def displaced (d b y : K) :=
  -3*b*d^3 + 3*b*d^2*y - 2*b*d^2 - b*d*y + b*d - 3*d^3 + 3*d^2*y + 3*d^2 - 2*d + y

def reversed (d b y : K) :=
  -2*b*d^3 + 2*b*d^2*y - 2*b*d*y + b*y - 2*d^3 + 2*d^2*y + 2*d^2 - d

theorem eliminate (d b y : K) (f : aligned d b y = 0) (r : reversed d b y = 0) :
    d = -1 ∨ b*y = d := by
  have z : (d+1)*(b*y-d) = 0 := by
    unfold aligned at f
    unfold reversed at r
    linear_combination (-2*d^2)*f + (3*d+1)*r
  rcases mul_eq_zero.mp z with h|h
  · left; linear_combination h
  right; exact sub_eq_zero.mp h

theorem exceptional (two : (2:K) ≠ 0) (b y : K)
    (f : aligned (-1) b y = 0) (g : displaced (-1) b y = 0) :
    (b = 1 ∧ y = -1) ∨ (2*b = 1 ∧ 3*y = -4) := by
  unfold aligned at f
  unfold displaced at g
  have t : b*y+y+2 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero two two)
    linear_combination g
  have u : 2*b-3*y-5 = 0 := by linear_combination -f - 5*t
  have v : (y+1)*(3*y+4) = 0 := by linear_combination 2*t - y*u
  rcases mul_eq_zero.mp v with h|h
  · left
    constructor
    · apply mul_left_cancel₀ two
      linear_combination u + 3*h
    linear_combination h
  right
  constructor
  · linear_combination u + h
  linear_combination h

/-- Off-diagonal entry of the proposed factorization when d = -1.
The counters have already been cast to the coefficient field. -/
theorem overlap (r s t : K) (hr : r = 6) (hs : s = 6)
    (dot : -6 + 3*r - 2*s + t = 0) : t = 0 := by
  linear_combination dot - 3*hr + 2*hs

end PrimeRota.Corner
#print axioms PrimeRota.Corner.eliminate
#print axioms PrimeRota.Corner.exceptional
#print axioms PrimeRota.Corner.overlap
