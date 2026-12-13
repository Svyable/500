import Projectors
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace PrimeRota
open ThreeMarks Module Matrix
variable {p : ℕ} [hp : Fact p.Prime]
variable {K V : Type*} [Field K] [CharP K p] [AddCommGroup V] [Module K V]
local notation "D" => Option (ZMod p)

theorem indexed (h : 2 < p) (b : D → Basis D K V) :
    ∃ σ : Board D, ∃ c : D → Basis D K V, ∀ j i, c j i = b i (σ i j) := by
  let e := (b none).equivFun
  let B : D → Matrix D D K := fun i => Matrix.of fun r x => e (b i r) x
  have hb (i : D) : (B i).det ≠ 0 := by
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← linearIndependent_row_iff_isUnit]
    exact (b i).linearIndependent.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  obtain ⟨σ,good⟩ := matrix_rota B h hb
  have li (j : D) : LinearIndependent K (fun i => b i (σ i j)) := by
    have h := Matrix.linearIndependent_cols_of_det_ne_zero (good j)
    change LinearIndependent K (fun i => e (b i (σ i j))) at h
    have g := h.map' e.symm.toLinearMap (LinearMap.ker_eq_bot.mpr e.symm.injective)
    simpa only [Function.comp_def, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using g
  have size : Fintype.card D = finrank K V := (finrank_eq_card_basis (b none)).symm
  refine ⟨σ, fun j => Basis.mk (li j) ((li j).span_eq_top_of_card_eq_finrank size).ge, ?_⟩
  intro j i
  exact Basis.mk_apply _ _ _

/-- Rota's basis conjecture for arbitrary vector spaces of dimension p+1
over fields of odd characteristic p. Each row is a labelled basis. -/
theorem rota (h : 2 < p) (b : Fin (p+1) → Basis (Fin (p+1)) K V) :
    ∃ σ : Fin (p+1) → Equiv.Perm (Fin (p+1)),
    ∃ c : Fin (p+1) → Basis (Fin (p+1)) K V, ∀ j i, c j i = b i (σ i j) := by
  let e : D ≃ Fin (p+1) := Fintype.equivOfCardEq (by simp [ZMod.card])
  let rows := fun i : D => (b (e i)).reindex e.symm
  obtain ⟨σ,c,eq⟩ := indexed h rows
  refine ⟨fun i => (e.symm.trans (σ (e.symm i))).trans e, fun j => (c (e.symm j)).reindex e, ?_⟩
  intro j i
  simp [Basis.reindex_apply,eq,rows]

end PrimeRota
#print axioms PrimeRota.rota
