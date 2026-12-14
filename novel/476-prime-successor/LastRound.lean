import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The exact endgame of irrevocable Rota: universal solvability and zero veto budget. -/

namespace RotaLast
open Matrix Finset Equiv
variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]

/-- Each slot contributes one determinant functional, encoded as a row of `L`. -/
def Safe (L A : Matrix I I K) (σ : Perm I) : Prop :=
  ∀ j, (L * Aᵀ) j (σ j) ≠ 0

theorem safe_of_invertible (L A : Matrix I I K) (hL : L.det ≠ 0) (hA : A.det ≠ 0) :
    ∃ σ, Safe L A σ := by
  classical
  by_contra h
  have hd : (L * Aᵀ).det ≠ 0 := by rw [det_mul, det_transpose]; exact mul_ne_zero hL hA
  apply hd
  rw [det_apply]
  apply sum_eq_zero
  intro σ _
  have q : ¬ Safe L A σ.symm := fun t => h ⟨_, t⟩
  simp only [Safe, not_forall, not_not] at q
  obtain ⟨i, hi⟩ := q
  have he : (L * Aᵀ) (σ (σ.symm i)) (σ.symm i) = 0 := by simpa using hi
  have hp : (∏ j, (L * Aᵀ) (σ j) j) = 0 := prod_eq_zero (mem_univ _) he
  rw [hp, smul_zero]

theorem singular_loses (L : Matrix I I K) (hL : L.det = 0) :
    ∃ A : Matrix I I K, A.det ≠ 0 ∧ ∀ σ, ¬ Safe L A σ := by
  classical
  have hni : ¬ Function.Injective L.mulVec := by
    rw [mulVec_injective_iff_isUnit, isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    simp [hL]
  obtain ⟨u, v, huv, hne⟩ := Function.not_injective_iff.mp hni
  have he : u - v ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨j, hj⟩ : ∃ j, (u - v) j ≠ 0 := by
    by_contra hn
    apply he
    funext i
    simpa using not_exists.mp hn i
  let A := (1 : Matrix I I K).updateRow j (u - v)
  refine ⟨A, ?_, ?_⟩
  · have hv : (fun k ↦ ∑ i, (u - v) i • (1 : Matrix I I K) i k) = u - v := by
      funext k
      simpa [vecMul, dotProduct, smul_eq_mul] using congrFun (vecMul_one (u - v)) k
    change ((1 : Matrix I I K).updateRow j (u - v)).det ≠ 0
    have hd := det_updateRow_sum (1 : Matrix I I K) j (u - v)
    have hv' : (∑ i, (u - v) i • (1 : Matrix I I K) i) = u - v := by
      funext k
      simpa only [Finset.sum_apply, Pi.smul_apply] using congrFun hv k
    rw [hv', det_one, smul_eq_mul, mul_one] at hd
    rwa [hd]
  · intro σ hσ
    apply hσ (σ.symm j)
    rw [σ.apply_symm_apply j]
    have hz : L.mulVec (u - v) = 0 := by rw [mulVec_sub, huv, sub_self]
    rw [Matrix.mul_apply]
    simpa [A, mulVec, dotProduct] using congrFun hz (σ.symm j)

/-- Full last-round readiness is equivalent to a single determinant being nonzero. -/
theorem ready_iff (L : Matrix I I K) :
    (∀ A : Matrix I I K, A.det ≠ 0 → ∃ σ, Safe L A σ) ↔ L.det ≠ 0 := by
  constructor
  · intro h hz
    obtain ⟨A, ha, hn⟩ := singular_loses L hz
    obtain ⟨σ, hs⟩ := h A ha
    exact hn σ hs
  · intro h A ha
    exact safe_of_invertible L A h ha

/-- An adaptive last arrival can force a unique safe placement, even in a winning state. -/
theorem forces_unique (L : Matrix I I K) (hL : L.det ≠ 0) :
    ∃ A : Matrix I I K, A.det ≠ 0 ∧ ∀ σ, Safe L A σ ↔ σ = 1 := by
  classical
  let A := (L⁻¹)ᵀ
  have e : L * Aᵀ = 1 := by
    simp only [A, transpose_transpose]
    exact mul_nonsing_inv L (isUnit_iff_ne_zero.mpr hL)
  refine ⟨A, ?_, ?_⟩
  · have hd := congrArg Matrix.det e
    simp only [A, transpose_transpose, det_mul, det_one] at hd
    change ((L⁻¹)ᵀ).det ≠ 0
    rw [det_transpose]
    intro hz
    simp [hz] at hd
  · intro σ
    simp only [Safe, e]
    constructor
    · intro h
      ext j
      by_contra hj
      exact h j (one_apply_ne (Ne.symm hj))
    · rintro rfl j
      change (1 : Matrix I I K) j j ≠ 0
      simp

/-- Any frozen board loses against an adversary with a single last-round veto. -/
theorem final_veto_kills (L : Matrix I I K) :
    ∃ (A : Matrix I I K) (ban : Perm I), A.det ≠ 0 ∧
      ∀ σ, σ ≠ ban → ¬ Safe L A σ := by
  by_cases hL : L.det = 0
  · obtain ⟨A, ha, hn⟩ := singular_loses L hL
    exact ⟨A, 1, ha, fun σ _ => hn σ⟩
  · obtain ⟨A, ha, h⟩ := forces_unique L hL
    exact ⟨A, 1, ha, fun σ hs hw => hs ((h σ).mp hw)⟩

/-- Column-determinant functional of a partially frozen board at hole `hole`. -/
def slot (C : Matrix I I K) (hole : I) : (I → K) →ₗ[K] K where
  toFun v := (C.updateCol hole v).det
  map_add' := det_updateCol_add C hole
  map_smul' := det_updateCol_smul C hole

/-- The determinant matrix of the one-hole-per-column board, with coefficients obtained
by evaluating each column determinant on the coordinate vectors. -/
def evaluation (C : I → Matrix I I K) (hole : I) : Matrix I I K :=
  Matrix.of fun j i => slot (C j) hole (Pi.single i 1)

lemma evaluation_mul (C : I → Matrix I I K) (hole : I) (A : Matrix I I K) (j i : I) :
    (evaluation C hole * Aᵀ) j i = ((C j).updateCol hole (A i)).det := by
  classical
  have he : A i = ∑ x : I, A i x • (Pi.single x 1 : I → K) := by
    funext t
    simp [Pi.single_apply, mul_ite]
  have h := congrArg (slot (C j) hole) he
  rw [map_sum] at h
  simp only [map_smul] at h
  rw [Matrix.mul_apply]
  simpa only [smul_eq_mul, slot, LinearMap.coe_mk, AddHom.coe_mk, evaluation,
    of_apply, transpose_apply, mul_comm] using h.symm

/-- The exact readiness criterion for ordinary column determinants of a frozen board. -/
theorem board_ready_iff (C : I → Matrix I I K) (hole : I) :
    (∀ A : Matrix I I K, A.det ≠ 0 → ∃ σ : Perm I,
      ∀ j, ((C j).updateCol hole (A (σ j))).det ≠ 0) ↔
      (evaluation C hole).det ≠ 0 := by
  simpa only [Safe, evaluation_mul] using ready_iff (evaluation C hole)

/-- Explicit adversarial final-basis obstruction for the frozen Rota board. -/
theorem board_final_veto_kills (C : I → Matrix I I K) (hole : I) :
    ∃ (A : Matrix I I K) (ban : Perm I), A.det ≠ 0 ∧
      ∀ σ, σ ≠ ban → ¬ (∀ j, ((C j).updateCol hole (A (σ j))).det ≠ 0) := by
  simpa only [Safe, evaluation_mul] using final_veto_kills (evaluation C hole)

end RotaLast

#print axioms RotaLast.ready_iff
#print axioms RotaLast.forces_unique
#print axioms RotaLast.final_veto_kills

#print axioms RotaLast.board_ready_iff
#print axioms RotaLast.board_final_veto_kills
