import Inverse
set_option autoImplicit false
namespace Distinction.Sum

def fraction (p lam r s : Rat) :=
  index (p*r*r) lam p + index (p*s*s) lam p

theorem invariant (m lam r s p : Rat) (hr : 0 < r) (hs : 0 < s) (diff : r ≠ s)
    (hp : 0 < p) (roots : lapse m lam r = 0 ∧ lapse m lam s = 0) :
    let c := fraction p lam r s
    4*m*m*lam = 3*(1-c)*(1-c)*(2-c) := by
  obtain ⟨a,b⟩ := (two_radii _ _ _ _ hr hs diff).mp roots
  have e := paired_index m lam r s p hr hs diff hp roots
  change fraction p lam r s + lam*r*s/3 = 1 at e
  generalize fraction p lam r s = c at *
  have inv := Rat.mul_inv_cancel 3 (by decide)
  rw [Rat.div_def] at e
  unfold quad at a
  have u : lam*r*s = 3*(1-c) := by grind
  have v : lam*((r+s)*(r+s)) = 3*(2-c) := by grind
  have w : 2*m = (1-c)*(r+s) := by grind
  calc
    _ = (2*m)*(2*m)*lam := by grind
    _ = (1-c)*(1-c)*(lam*((r+s)*(r+s))) := by rw [w]; grind
    _ = _ := by rw [v]; grind

theorem scale_ambiguity :
    lapse (3/7) (3/7) 1 = 0 ∧ lapse (3/7) (3/7) 2 = 0 ∧
    lapse (6/7) (3/28) 2 = 0 ∧ lapse (6/7) (3/28) 4 = 0 ∧
    fraction 1 (3/7) 1 2 = fraction 1 (3/28) 2 4 ∧
    (3/7 : Rat) ≠ 6/7 ∧ (3/7 : Rat) ≠ 3/28 := by decide +kernel
end Distinction.Sum
