module

public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace WirsingCubic

theorem hankel_two_minors_dvd_cube {x y z w a b : ℤ}
    (hx : x ≠ 0) (h : IsCoprime a b) (r : b*y = a*x)
    (s : x*z = y^2) (t : x*w = y*z) : b^3 ∣ x := by
  apply (h.symm.pow (m := 3) (n := 3)).dvd_of_dvd_mul_left
  refine ⟨w, mul_left_cancel₀ (pow_ne_zero 2 hx) ?_⟩
  calc
    x^2 * (a^3*x) = (a*x)^3 := by ring
    _ = b^3 * (y*y^2) := by rw [← r]; ring
    _ = x^2 * (b^3*w) := by rw [← s]; linear_combination -b^3*x*t

theorem hankel_two_minors_eq_pm_cube {x y z w a b : ℤ}
    (hx : x ≠ 0) (hb : b ≠ 0) (h : IsCoprime a b) (r : b*y = a*x)
    (s : x*z = y^2) (t : x*w = y*z)
    (prim : ∀ m : ℤ, m ∣ x → m ∣ y → m ∣ z → m ∣ w → IsUnit m) :
    x = b^3 ∨ x = -(b^3) := by
  obtain ⟨m, hm⟩ := hankel_two_minors_dvd_cube hx h r s t
  have hy : y = a*b^2*m := by apply mul_left_cancel₀ hb; rw [r, hm]; ring
  have hz : z = a^2*b*m := by apply mul_left_cancel₀ hx; rw [s, hy, hm]; ring
  have hw : w = a^3*m := by apply mul_left_cancel₀ hx; rw [t, hy, hz, hm]; ring
  have hu := prim m ⟨b^3, by rw [hm]; ring⟩ ⟨a*b^2, by rw [hy]; ring⟩
    ⟨a^2*b, by rw [hz]; ring⟩ ⟨a^3, by rw [hw]; ring⟩
  rcases Int.isUnit_iff.mp hu with h1 | h1 <;> simp [hm, h1]

end WirsingCubic
