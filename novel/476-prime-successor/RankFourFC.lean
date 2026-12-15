import CharThree
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! The sharp reply count in coordinates, with all moves written out. -/
namespace Branching
open Finset Equiv Matrix Function PrimeRota
open scoped Classical
local notation "J" => Option (ZMod 3)
local notation "I" => Fin 4

set_option maxHeartbeats 800000 in
/-- The first two bases are given and the first order is fixed. Each third basis
must receive its order before the fourth is known. Each column must be a basis. -/
theorem rank_four_fc (K : Type*) [Field K] [CharP K 3]
    (k : ℕ) :
    (∀ A B : Matrix (Fin 4) (Fin 4) K, A.det ≠ 0 → B.det ≠ 0 → ∀ ρ : Equiv.Perm (Fin 4),
      k ≤ (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦
        ∀ C : Matrix (Fin 4) (Fin 4) K, C.det ≠ 0 → ∃ τ : Equiv.Perm (Fin 4),
          ∀ D : Matrix (Fin 4) (Fin 4) K, D.det ≠ 0 → ∃ υ : Equiv.Perm (Fin 4),
            ∀ j, (Matrix.of ![A (ρ j), B (σ j), C (τ j), D (υ j)]).det ≠ 0).card) ↔ k ≤ 9 := by
  constructor
  · intro h
    have b := h 1 1 (by simp) (by simp) 1
    let W := univ.filter fun σ : Perm I ↦
      ∀ C : Matrix I I K, C.det ≠ 0 → ∃ τ : Perm I,
        ∀ D : Matrix I I K, D.det ≠ 0 → ∃ υ : Perm I,
          ∀ j, (Matrix.of ![(1 : Matrix I I K) j, (1 : Matrix I I K) (σ j),
            C (τ j), D (υ j)]).det ≠ 0
    have der (σ : ↥W) : σ.val ∈ derangements I := by
      intro j eq
      obtain ⟨_,ht⟩ := (mem_filter.mp σ.property).2 1 (by simp)
      obtain ⟨_,hu⟩ := ht 1 (by simp)
      apply hu j
      rw [eq]
      exact det_zero_of_row_eq (show (0 : I) ≠ 1 by decide) rfl
    let f : ↥W → derangements I := fun σ => ⟨σ.val,der σ⟩
    have inj : Injective f := fun _ _ eq =>
      Subtype.ext (congrArg (fun t : derangements I => t.val) eq)
    have bound := Fintype.card_le_of_injective f inj
    rw [Fintype.card_coe,card_derangements_eq_numDerangements,Fintype.card_fin] at bound
    exact b.trans (bound.trans (by decide))
  intro hk A B ha hb ρ
  let e : I ≃ J := Fintype.equivOfCardEq (by simp [ZMod.card])
  let M := fun H : Matrix I I K => H.submatrix e.symm e.symm
  have nd (H : Matrix I I K) (hh : H.det ≠ 0) : (M H).det ≠ 0 := by
    unfold M
    rwa [det_submatrix_equiv_self]
  have opt := (char_three_optimal K 9).mpr le_rfl
  have w := opt (e 0) (e 1) (by simp) (M A) (M B) (nd A ha) (nd B hb) (e.permCongr ρ)
  refine (hk.trans w).trans (card_le_card_of_injOn e.symm.permCongr ?_
    e.symm.permCongr.injective.injOn)
  intro σ hσ
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  intro C hc
  obtain ⟨τ, wτ⟩ := (mem_filter.mp hσ).2 (e 2) (by simp) (M C) (nd C hc)
  refine ⟨e.symm.permCongr τ, ?_⟩
  intro D hd
  obtain ⟨υ, wυ⟩ := wτ (e 3) (by simp) (M D) (nd D hd)
  refine ⟨e.symm.permCongr υ, ?_⟩
  intro j
  have h := wυ.2 (e j)
  rw [← det_submatrix_equiv_self e, ← det_transpose] at h
  apply ne_of_eq_of_ne _ h
  congr 1
  ext i l
  fin_cases i <;> simp [M, update]
end Branching
#print axioms Branching.rank_four_fc
