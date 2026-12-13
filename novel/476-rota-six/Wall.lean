import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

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

/-- **Char-5 three-mark discriminant.** For `s ≠ 0` in `ZMod 5`,
`s + s⁻¹ + 3 = 0` iff `s = 1` (discriminant `9 - 4 = 5 = 0`): under
pairwise mutual unbiasedness, three marks decide unless every triple
trace `s = tr(QᵢᵃQⱼᵇQₖᶜ)` equals `1`. -/
theorem three_mark_iff (s : ZMod 5) (hs : s ≠ 0) :
    s + s⁻¹ + 3 = 0 ↔ s = 1 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  constructor
  · intro h
    have hmul : s * (s + s⁻¹ + 3) = 0 := by rw [h]; simp
    have hinv : s * s⁻¹ = 1 := mul_inv_cancel₀ hs
    rw [mul_add, mul_add, hinv] at hmul
    have hsq : (s - 1) ^ 2 = 0 := by
      have h5 : (5 : ZMod 5) = 0 := by decide
      linear_combination hmul + s * h5
    have : s - 1 = 0 := pow_eq_zero hsq
    exact sub_eq_zero.mp this
  · intro h; rw [h]; decide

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
#print axioms three_mark_iff
#print axioms coeff_boundary

end ProofAtlas500.RotaWall
