import Init
set_option autoImplicit false
namespace Distinction

-- 2. Exact rational algebra. p stands for a positive normalization,
-- h for H². No claim that the real number pi is rational.
def index (i lam p : Rat) := i * lam / (3*p)
def vacuum (lam h : Rat) := lam / (3*h)

theorem index_iff (i lam p h : Rat) (hl : 0 < lam) (hp : 0 < p) (hh : 0 < h) :
    index i lam p = vacuum lam h ↔ i*h = p := by
  have a := Rat.mul_inv_cancel (3*p) (Rat.ne_of_gt (Rat.mul_pos (by decide) hp))
  have b := Rat.mul_inv_cancel (3*h) (Rat.ne_of_gt (Rat.mul_pos (by decide) hh))
  have c := Rat.mul_inv_cancel lam (Rat.ne_of_gt hl)
  simp only [index, vacuum, Rat.div_def]
  constructor <;> intro e <;> grind

theorem zero_vacuum :
    index 7 0 2 = vacuum 0 1 ∧ (7:Rat)*1 ≠ 2 := by decide +kernel

-- 8. Exact two-time comparison. Neither changing factor alone fixes the trend.
theorem growth_iff (i j a b p : Rat) (hp : 0 < p) :
    index i a p < index j b p ↔ i*a < j*b := by
  have pos : (0:Rat) < 3*p := Rat.mul_pos (by decide) hp
  have a1 := Rat.mul_inv_cancel (3*p) (Rat.ne_of_gt pos)
  simp only [index, Rat.div_def]
  constructor
  · intro e
    have t := Rat.mul_lt_mul_of_pos_right e pos
    rwa [Rat.mul_assoc, Rat.mul_assoc (j*b), Rat.mul_comm _ (3*p), a1,
      Rat.mul_one, Rat.mul_one] at t
  · intro e
    have inv : (0:Rat) < (3*p)⁻¹ := Rat.inv_pos.mpr pos
    exact Rat.mul_lt_mul_of_pos_right e inv

theorem independent_trends :
    index 1 4 2 > index 2 1 2 ∧ index 1 4 2 = index 2 2 2 ∧
    index 1 4 2 < index 2 3 2 := by decide +kernel

-- 7. Dimensionless radial expansion factors in a flat FLRW sign model.
def radial (v : Rat) := (v+1,v-1)
def trapped (e : Rat × Rat) := e.1 < 0 ∧ e.2 < 0
def antiTrapped (e : Rat × Rat) := 0 < e.1 ∧ 0 < e.2

theorem radial_test (v : Rat) :
    (trapped (radial v) ↔ v < -1) ∧ (antiTrapped (radial v) ↔ 1 < v) := by
  simp only [trapped, antiTrapped, radial]
  grind

theorem compactness_ambiguous (v : Rat) (h : 1 < v) :
    (-v)*(-v) = v*v ∧ trapped (radial (-v)) ∧ antiTrapped (radial v) := by
  rw [(radial_test _).1, (radial_test _).2]
  grind

theorem marginal :
    radial 1 = (2,0) ∧ radial (-1) = (0,-2) ∧ ¬ trapped (radial 1) := by simp only [trapped,radial]; grind
end Distinction

namespace Distinction
-- Even the entire index history leaves a factorization ambiguity.
theorem histories (i l : Nat → Rat) (p : Rat) :
    ∀ t, index (2*i t) (l t/2) p = index (i t) (l t) p := by
  intro t
  have e := Rat.mul_inv_cancel 2 (by decide)
  simp only [index, Rat.div_def]
  grind

-- 6. In the spherical ansatz f = 1 - 2m/r - Λr²/3, equal Λ and
-- zero shell sources do not choose the mass integration constant.
def lapse (m lam r : Rat) := 1 - 2*m/r - lam*r*r/3

theorem mass_identified (m n lam r : Rat) (hr : 0 < r) :
    lapse m lam r = lapse n lam r ↔ m = n := by
  have a := Rat.mul_inv_cancel r (Rat.ne_of_gt hr)
  simp only [lapse, Rat.div_def]
  constructor <;> intro e <;> grind

theorem vacuum_parameter :
    lapse 0 0 2 = 1 ∧ lapse 1 0 2 = 0 := by decide +kernel
end Distinction
