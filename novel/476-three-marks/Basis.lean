import Reduction
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace ThreeMarks
open Module Matrix
variable {K V : Type*} [Field K] [CharP K 5] [AddCommGroup V] [Module K V]

/-- Six labelled bases in characteristic five can be rearranged into
six transversal bases. No pairwise disjointness assumption is needed. -/
theorem rota_basis (b : D → Basis D K V) :
    ∃ p : Board D, ∃ c : D → Basis D K V, ∀ j i, c j i = b i (p i j) := by
  let e := (b 0).equivFun
  let B : D → M K := fun i => Matrix.of fun r x => e (b i r) x
  have hb (i : D) : (B i).det ≠ 0 := by
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← linearIndependent_row_iff_isUnit]
    exact (b i).linearIndependent.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  obtain ⟨p,hp⟩ := rota B hb
  have li (j : D) : LinearIndependent K (fun i => b i (p i j)) := by
    have h := Matrix.linearIndependent_cols_of_det_ne_zero (hp j)
    change LinearIndependent K (fun i => e (b i (p i j))) at h
    have g := h.map' e.symm.toLinearMap (LinearMap.ker_eq_bot.mpr e.symm.injective)
    simpa only [Function.comp_def, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using g
  have size : Fintype.card D = finrank K V := (finrank_eq_card_basis (b 0)).symm
  refine ⟨p, fun j => Basis.mk (li j) ((li j).span_eq_top_of_card_eq_finrank size).ge, ?_⟩
  intro j i
  exact Basis.mk_apply _ _ _

end ThreeMarks
#print axioms ThreeMarks.rota_basis
