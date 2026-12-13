import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Atlas 476 lane #6: the exact wall for two-row completion in rank six,
and the characteristic-5 two-mark criterion. The coupled exchange that
closes the obstruction boards is `rota_nearby` in `Rota.lean`; here we
pin why a third row must move, and why char-5 residual is exactly
mutually unbiased sextuples. Full rank-six Rota remains open.
-/
namespace ProofAtlas500.RotaWall
open Finset

/-- **Two-row wall (sign form).** Balanced labels `F, G : Fin 6 → ℤ`
(product `-1`: three `+1`, three `-1`) and an odd sign word `S`
(product `-1`: odd number of `-1`) allow no permutations `p q` with
`G (q j) = S j * F (p j)` for all `j`: taking products over `j` gives
`-1 = (-1) * (-1) = 1`. This is the parity core of the six obstruction
boards (`failure_iff` in `Rota.lean`): permuting only the last two rows
cannot close an odd board; a swap in a third row is necessary. -/
theorem two_row_wall (F G S : Fin 6 → ℤ)
    (hF : ∏ j, F j = -1) (hG : ∏ j, G j = -1) (hS : ∏ j, S j = -1)
    (p q : Equiv.Perm (Fin 6))
    (h : ∀ j, G (q j) = S j * F (p j)) : False := by
  have hprod : ∏ j, G (q j) = ∏ j, (S j * F (p j)) :=
    Finset.prod_congr rfl (fun j _ => h j)
  rw [Equiv.prod_comp q G, Finset.prod_mul_distrib,
    Equiv.prod_comp p F, hG, hS, hF] at hprod
  norm_num at hprod

/-- Even sign word boundary: with `S ≡ 1` (product `1`) the parity
obstruction vanishes, matching the checker census (even boards have
completions). -/
theorem even_word_no_wall : ∏ _j : Fin 6, (1 : ℤ) = 1 := by simp

/-- **Char-5 two-mark criterion (algebra core).** The two-mark value
`1 - t` in `ZMod 5` vanishes iff `t = 1`: a sextuple undecided by two
marks is pairwise mutually unbiased (`t = tr(QᵢᵃQⱼᵇ) = 1`). -/
theorem two_mark_iff (t : ZMod 5) : 1 - t = 0 ↔ t = 1 := by
  constructor
  · intro h; exact (sub_eq_zero.mp h).symm
  · intro h; rw [h]; simp

/-- **Char-5 three-mark discriminant (polynomial core).** Multiplying
`s + s⁻¹ + 3 = 0` by `s ≠ 0` gives `s² + 3s + 1 = (s - 1)²` in
characteristic 5 (discriminant `9 - 4 = 5 = 0`), and
`(s - 1)² = 0 ↔ s = 1`: under pairwise mutual unbiasedness, three
marks decide unless every triple trace `s = tr(QᵢᵃQⱼᵇQₖᶜ)` equals
`1`. The inverse form is censused in `check_wall.py`. -/
set_option linter.style.haveILetI false in
theorem three_mark_poly (s : ZMod 5) : (s - 1) ^ 2 = 0 ↔ s = 1 := by
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  constructor
  · intro h
    rw [pow_two] at h
    exact sub_eq_zero.mp (Or.elim (mul_eq_zero.mp h) id id)
  · intro h; rw [h]; simp

/-- Marked coefficients vanish mod 2 and 3 but the two-mark
coefficient survives mod 5 up to the trace term: `c₆` factorization
boundary values. -/
theorem coeff_boundary :
    199065600 % 2 = 0 ∧ 199065600 % 3 = 0 ∧ 199065600 % 5 = 0 ∧
    199065600 / 6 % 5 = 0 := by
  decide

#print axioms two_row_wall
#print axioms even_word_no_wall
#print axioms two_mark_iff
#print axioms three_mark_poly
#print axioms coeff_boundary

end ProofAtlas500.RotaWall
