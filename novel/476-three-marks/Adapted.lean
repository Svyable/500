import Flag
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace LastPair
open ThreeMarks Matrix Equiv Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- In characteristic two the original test vanishes even on the
cyclic layout where the parity-restricted test succeeds. -/
theorem separation (h2 : (2:K) = 0) (B : D → M K) (h : Flag B) :
    let W := forms (start B shift) 4 5
    full W 1 = 0 ∧ half W 1 ≠ 0 := by
  refine ⟨?_, cycle _ (flag_support B h)⟩
  rw [← twice _ (alt_forms _ 4 5 (by decide)), h2, zero_mul]

/-- Choose any four of the six bases. In the same coordinates e, they
may be ordered independently to be lower triangular with nonzero diagonal.
The last two bases have no alignment requirement. -/
theorem adapted_basis (b : D → Basis D K V) (e : V ≃ₗ[K] (D → K))
    (r : Perm D) (a : Board D)
    (h : Flag (fun i => Matrix.of fun l x => e (b (r i) (a i l)) x)) :
    ∃ p : Board D, ∃ c : D → Basis D K V, ∀ j i, c j i = b i (p i j) := by
  let B : D → M K := fun i => Matrix.of fun l x => e (b (r i) (a i l)) x
  have hb (i : D) : (B i).det ≠ 0 := by
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← linearIndependent_row_iff_isUnit]
    exact ((b (r i)).linearIndependent.comp (a i) (a i).injective).map' e.toLinearMap
      (LinearMap.ker_eq_bot.mpr e.injective)
  obtain ⟨u,_,hu⟩ := complete (start B shift) 4 5 (by decide)
    (cycle _ (flag_support B h)) (B 4) (hb 4)
  obtain ⟨v,hv⟩ := hu (B 5) (hb 5)
  let q := Function.update (Function.update shift 4 u) 5 v
  let p : Board D := fun i => (q (r.symm i)).trans (a (r.symm i))
  have li (j : D) : LinearIndependent K (fun i => b i (p i j)) := by
    have eq : (Matrix.of fun x i => e (b (r i) (p (r i) j)) x) =
        ((start B shift j).updateCol 4 (B 4 (u j))).updateCol 5 (B 5 (v j)) := by
      ext x i
      by_cases h5 : i = 5
      · simp [p,q,h5,B]
      by_cases h4 : i = 4
      · simp [p,q,h4,B]
      simp [start,ThreeMarks.col,p,q,h4,h5,B]
    have d := hv j
    rw [← eq] at d
    have z := Matrix.linearIndependent_cols_of_det_ne_zero d
    change LinearIndependent K (fun i => e (b (r i) (p (r i) j))) at z
    have g := (z.comp r.symm r.symm.injective).map' e.symm.toLinearMap
      (LinearMap.ker_eq_bot.mpr e.symm.injective)
    simpa only [Function.comp_def, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      apply_symm_apply] using g
  have size : Fintype.card D = finrank K V := (finrank_eq_card_basis (b 0)).symm
  refine ⟨p, fun j => Basis.mk (li j) ((li j).span_eq_top_of_card_eq_finrank size).ge, ?_⟩
  intro j i
  exact Basis.mk_apply _ _ _

end LastPair
#print axioms LastPair.separation
#print axioms LastPair.adapted_basis
