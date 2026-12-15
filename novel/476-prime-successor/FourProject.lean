import FourNine
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Field.ZMod

/-! In characteristic three, every linear projection fixing one preserves the
two-mark coverage implication. The projected classification excludes zero
entries for *every* such projection, which forces all original entries to be
either 1 or −1. -/
namespace Branching
open Finset Equiv
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K] [CharP K 3]
set_option maxHeartbeats 1000000

/-- The rank-four obstruction over the prime field persists over all extensions.
The statement only uses the row and column sums, two-mark coverage and triple
exchange. Excluding the star over extension fields needs additional input. -/
theorem nine_or_star_char_three
    (size : Fintype.card I = 4) (D : I → I → K)
    (row : ∀ x, ∑ i, D x i = 1) (col : ∀ i, ∑ x, D x i = 1) (S : Finset (Perm I))
    (cover : ∀ x i y j : I, x ≠ y → i ≠ j → D x j + D y i ≠ 0 →
      ∃ r ∈ S, r i = x ∧ r j = y)
    (exchange : ∀ r ∈ S, ∀ U : Finset I, 2 < U.card →
      ∃ t ∈ S, t ≠ r ∧ ∀ j ∉ U, t j = r j) :
    9 ≤ S.card ∨ ∃ x i : I, ∀ y j, D y j = if y = x ∨ j = i then 1 else -1 := by
  by_cases big : 9 ≤ S.card
  · exact .inl big
  right
  let : Module (ZMod 3) K := Module.compHom K (ZMod.castHom (dvd_refl 3) K)
  have project (L : K →ₗ[ZMod 3] ZMod 3) (fix : L 1 = 1) :
      ∃ x i : I, ∀ y j, L (D y j) = if y = x ∨ j = i then 1 else -1 := by
    refine (nine_or_star size (fun y j => L (D y j)) ?_ ?_ S ?_ exchange).resolve_left big
    · intro x
      rw [← map_sum, row, fix]
    · intro i
      rw [← map_sum, col, fix]
    intro x i y j xy ij nz
    apply cover x i y j xy ij
    intro h
    exact nz (by rw [← map_add, h, map_zero])
  have separates (v : K) (h : (1 : K) ∉ Submodule.span (ZMod 3) ({v} : Set K)) :
      ∃ L : K →ₗ[ZMod 3] ZMod 3, L 1 = 1 ∧ L v = 0 := by
    let P := Submodule.span (ZMod 3) ({v} : Set K)
    obtain ⟨L, hl, fix⟩ := LinearMap.exists_extend_of_notMem
      (K := ZMod 3) (V := K) (V' := ZMod 3) (p := P) (v := (1 : K)) (0 : ↥P →ₗ[ZMod 3] ZMod 3) h (1 : ZMod 3)
    have hv : v ∈ P := Submodule.subset_span (Set.mem_singleton v)
    exact ⟨L, fix, DFunLike.congr_fun hl ⟨v, hv⟩⟩
  have signs (y j : I) : D y j = 1 ∨ D y j = -1 := by
    have mem : (1 : K) ∈ Submodule.span (ZMod 3) ({D y j} : Set K) := by
      by_contra h
      obtain ⟨L, fix, zero⟩ := separates _ h
      obtain ⟨x, i, star⟩ := project L fix
      have eq := star y j
      rw [zero] at eq
      split at eq <;> revert eq <;> decide
    obtain ⟨a, eq⟩ := Submodule.mem_span_singleton.mp mem
    have cases : ∀ b : ZMod 3, b = 0 ∨ b = 1 ∨ b = -1 := by decide
    rcases cases a with e | e | e
    · rw [e, zero_smul] at eq
      exact False.elim (zero_ne_one eq)
    · rw [e, one_smul] at eq
      exact .inl eq
    · rw [e, neg_smul, one_smul] at eq
      exact .inr (neg_injective (by rw [eq, neg_neg]))
  obtain ⟨L, fix, _⟩ := separates 0 (by simp)
  obtain ⟨x, i, star⟩ := project L fix
  refine ⟨x, i, ?_⟩
  intro y j
  have eq := star y j
  rcases signs y j with e | e
  · rw [e, fix] at eq
    rw [e]
    split <;> rename_i h
    · rfl
    · rw [ite_eq_right h] at eq
      exact False.elim ((by decide : (1 : ZMod 3) ≠ -1) eq)
  · rw [e, map_neg, fix] at eq
    rw [e]
    split <;> rename_i h
    · rw [ite_eq_left h] at eq
      exact False.elim ((by decide : (-1 : ZMod 3) ≠ 1) eq)
    · rfl

open Matrix
local notation "J" => Option (ZMod 3)

/-- Over every characteristic-three field the only remaining transition
pattern for fewer than nine nonzero normalized scores is a star. -/
theorem scores_nine_or_star {a b : J} (ab : a ≠ b) (B : Matrix J J K) (nb : B.det ≠ 0) :
    9 ≤ (scored a b B).card ∨
      ∃ x i : J, ∀ y j, B y j * B⁻¹ j y = if y = x ∨ j = i then 1 else -1 := by
  have size : Fintype.card J = 4 := by simp [ZMod.card]
  have e := transitions nb
  exact nine_or_star_char_three size (fun x i => B x i * B⁻¹ i x) e.1 e.2
    (scored a b B) (cover (by decide) ab nb (mul_nonsing_inv B (isUnit_iff_ne_zero.mpr nb)))
    (triples ab B)

end Branching
#print axioms Branching.nine_or_star_char_three
#print axioms Branching.scores_nine_or_star
