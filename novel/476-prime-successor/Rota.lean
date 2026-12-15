import Projectors
import Three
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
theorem odd_rota (h : 2 < p) (b : Fin (p+1) → Basis (Fin (p+1)) K V) :
    ∃ σ : Fin (p+1) → Equiv.Perm (Fin (p+1)),
    ∃ c : Fin (p+1) → Basis (Fin (p+1)) K V, ∀ j i, c j i = b i (σ i j) := by
  let e : D ≃ Fin (p+1) := Fintype.equivOfCardEq (by simp [ZMod.card])
  let rows := fun i : D => (b (e i)).reindex e.symm
  obtain ⟨σ,c,eq⟩ := indexed h rows
  refine ⟨fun i => (e.symm.trans (σ (e.symm i))).trans e, fun j => (c (e.symm j)).reindex e, ?_⟩
  intro j i
  simp [Basis.reindex_apply,eq,rows]

/-- Every prime, with the rank-three case supplied independently. -/
theorem rota (b : Fin (p+1) → Basis (Fin (p+1)) K V) :
    ∃ σ : Fin (p+1) → Equiv.Perm (Fin (p+1)),
    ∃ c : Fin (p+1) → Basis (Fin (p+1)) K V, ∀ j i, c j i = b i (σ i j) := by
  rcases hp.out.two_le.eq_or_lt with e | h
  · subst p
    obtain ⟨σ,li⟩ := Three.rank_three b
    have size : Fintype.card (Fin 3) = finrank K V := (finrank_eq_card_basis (b 0)).symm
    refine ⟨σ, fun j => Basis.mk (li j) ((li j).span_eq_top_of_card_eq_finrank size).ge, ?_⟩
    intro j i
    exact Basis.mk_apply _ _ _
  · exact odd_rota h b

omit hp in
/-- The vector-space formulation in Formal Conjectures, specialized to
dimension p + 1 and characteristic p. No finite-field assumption. -/
theorem prime_add_one (prime : p.Prime) (hV : Module.finrank K V = p + 1)
    (B : Fin (p + 1) → Fin (p + 1) → V) (hB : ∀ i, LinearIndependent K (B i)) :
    ∃ σ : Fin (p + 1) → Equiv.Perm (Fin (p + 1)),
      ∀ j, LinearIndependent K fun i ↦ B i (σ i j) := by
  let _ : Fact p.Prime := ⟨prime⟩
  have card : Fintype.card (Fin (p+1)) = finrank K V := by rw [hV,Fintype.card_fin]
  let b := fun i => basisOfLinearIndependentOfCardEqFinrank (hB i) card
  obtain ⟨σ,c,e⟩ := rota b
  refine ⟨σ,fun j => ?_⟩
  have eq : (fun i => B i (σ i j)) = ⇑(c j) := by
    funext i
    simp only [e,b,coe_basisOfLinearIndependentOfCardEqFinrank]
  rw [eq]
  exact (c j).linearIndependent

end PrimeRota
#print axioms PrimeRota.rota
#print axioms PrimeRota.prime_add_one
