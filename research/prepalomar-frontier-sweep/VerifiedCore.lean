import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Cast.Order

namespace FrontierSweep

def sign (b : Fin 8) (i : Fin 3) : ℤ :=
  if b.val.testBit i.val then 1 else -1

def atom (f g h : Fin 8) (x y z : Fin 3) : ℤ :=
  sign f x * sign g y * sign h z

def letters : List (Fin 3) := [0,1,2]

def mixed (f g h : Fin 8) : ℤ :=
  (letters.map fun x => (letters.map fun y => if x ≠ y then
    atom f g h x x y + atom f g h x y x else 0).sum).sum

def repeated (f g h : Fin 8) : ℤ :=
  (letters.map fun x => (letters.map fun y => if x ≠ y then
    atom f g h x y y else 0).sum).sum

def distinct (f g h : Fin 8) : ℤ :=
  (letters.map fun x => (letters.map fun y => (letters.map fun z =>
    if x ≠ y ∧ x ≠ z ∧ y ≠ z then atom f g h x y z else 0).sum).sum).sum

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem walsh_dual :
    ∀ f g h : Fin 8, -12 ≤ -mixed f g h + 2*repeated f g h + 2*distinct f g h ∧
      -mixed f g h + 2*repeated f g h + 2*distinct f g h ≤ 12 := by
  decide +kernel

/-- The four nonnegative coefficients are scaled by 8*a. -/
theorem mass_scaled (a : ℚ) (ha : 1 ≤ a) :
    ∃ c0 c1 c2 c3 : ℚ, 0 ≤ c0 ∧ 0 ≤ c1 ∧ 0 ≤ c2 ∧ 0 ≤ c3 ∧
      c0+c1+c2+c3 = 8*a*(2*a-1) ∧
      3*c0+3*c1-3*c2-c3 = 24 ∧
      3*c0-c1-c2-c3 = 24*a ∧
      3*c0+3*c1+c2-c3 = 24*a^2 ∧
      3*c0-c1+c2+3*c3 = 24*a^2 := by
  refine ⟨4*a*(1+a), 3*(a-1)^2, 6*(a^2-1), 3*(a-1)^2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith [sq_nonneg (a-1)]
  · nlinarith [sq_nonneg (a-1)]
  · nlinarith [sq_nonneg (a-1)]
  all_goals ring

/-- A positive quadratic on an interval using endpoints and either concavity
or nonnegative derivative at the left endpoint. -/
theorem quadratic_positive (a b c l u x : ℚ)
    (hl : l ≤ x) (hu : x ≤ u)
    (h0 : 0 < a*l^2+b*l+c) (h1 : 0 < a*u^2+b*u+c)
    (hshape : a ≤ 0 ∨ (0 ≤ a ∧ 0 ≤ 2*a*l+b)) :
    0 < a*x^2+b*x+c := by
  rcases hshape with hc | ⟨ha,hb⟩
  · by_cases he : l = u
    · have ex : x = l := by linarith
      simpa [ex] using h0
    · have hgap : 0 < u-l := by
        have : l ≠ u := he
        rcases lt_or_gt_of_ne this with h | h <;> linarith
      have hp := mul_nonneg (mul_nonneg (mul_nonneg (neg_nonneg.mpr hc)
        (sub_nonneg.mpr hl)) (sub_nonneg.mpr hu)) (le_of_lt hgap)
      have hpos : 0 < (u-x)*(a*l^2+b*l+c)+(x-l)*(a*u^2+b*u+c) := by
        by_cases e : x = l
        · rw [e,sub_self,zero_mul,add_zero]
          exact mul_pos hgap h0
        · have xp : 0 < x-l := by
            rcases lt_or_gt_of_ne e with h | h <;> linarith
          exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu) h0.le) (mul_pos xp h1)
      have eq : (u-l)*(a*x^2+b*x+c) =
        (u-x)*(a*l^2+b*l+c)+(x-l)*(a*u^2+b*u+c)+(-a)*(x-l)*(u-x)*(u-l) := by ring
      have ht : 0 < (u-l)*(a*x^2+b*x+c) := by rw [eq]; exact add_pos_of_pos_of_nonneg hpos hp
      exact pos_of_mul_pos_right ht hgap.le
  · have h := mul_nonneg (sub_nonneg.mpr hl) hb
    have h' := mul_nonneg ha (sq_nonneg (x-l))
    have eq : a*x^2+b*x+c = (a*l^2+b*l+c)+(x-l)*(2*a*l+b)+a*(x-l)^2 := by ring
    rw [eq]
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg h0 h) h'

end FrontierSweep
#print axioms FrontierSweep.walsh_dual
#print axioms FrontierSweep.mass_scaled
#print axioms FrontierSweep.quadratic_positive
