module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Matrix.Basic

@[expose] public section

open scoped BigOperators

namespace RotaTwo
def Placement {n : ℕ} {K : Type*} [Zero K] (M : Matrix (Fin n) (Fin n) K)
    (σ : Equiv.Perm (Fin n)) : Prop := ∀ i, M i (σ i) ≠ 0

theorem upper_unique {n : ℕ} {K : Type*} [Zero K] (M : Matrix (Fin n) (Fin n) K)
    (htri : ∀ i j, j < i → M i j = 0) (hdiag : ∀ i, M i i ≠ 0) :
    ∃! σ, Placement M σ := by
  classical
  refine ⟨Equiv.refl _, hdiag, ?_⟩
  intro σ hs
  ext i
  have hle (j : Fin n) : j ≤ σ j := by
    exact le_of_not_gt fun h => hs j (htri j (σ j) h)
  refine le_antisymm ?_ (hle i)
  by_contra! hi
  have hh : (∑ j : Fin n, j.val) < ∑ j : Fin n, (σ j).val :=
    Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ _, hi⟩
  have hsum := Equiv.sum_comp σ (fun j : Fin n => j.val)
  omega

end RotaTwo

#print axioms RotaTwo.upper_unique

namespace RotaTwo
open Matrix

theorem lower_perm_unique {n : ℕ} {K : Type*} [Semiring K]
    (T : Matrix (Fin n) (Fin n) K) (p : Equiv.Perm (Fin n))
    (htri : ∀ i j, i < j → T i j = 0) (hdiag : ∀ i, T i i ≠ 0) :
    ∃! σ, Placement (T * p.permMatrix K) σ := by
  rw [PEquiv.mul_toMatrix_toPEquiv]
  refine ⟨p, ?_, ?_⟩
  · intro i
    simpa [submatrix_apply] using hdiag i
  · intro σ hσ
    let τ := σ.trans p.symm
    have hl (j : Fin n) : τ j ≤ j := by
      apply le_of_not_gt
      intro h
      exact hσ j (htri j (τ j) h)
    ext i
    suffices τ i = i by
      simpa [τ] using congrArg (fun x : Fin n => (p x).val) this
    apply le_antisymm (hl i)
    by_contra! hi
    have hh : (∑ j : Fin n, (τ j).val) < ∑ j : Fin n, j.val :=
      Finset.sum_lt_sum (fun j _ => hl j) ⟨i, Finset.mem_univ _, hi⟩
    have hsum := Equiv.sum_comp τ (fun j : Fin n => j.val)
    omega

theorem from_plu {n : ℕ} {K : Type*} [Field K]
    (A B L U : Matrix (Fin n) (Fin n) K) (p : Equiv.Perm (Fin n))
    (hA : IsUnit A) (hB : IsUnit B)
    (hL : ∀ i j, i < j → L i j = 0) (hLd : ∀ i, L i i = 1)
    (hU : U.IsUpperTriangular)
    (h : p.permMatrix K * (A⁻¹ * B) = L * U) :
    ∃ C, IsUnit C ∧ (∃! σ, Placement (C * A) σ) ∧ (∃! σ, Placement (C * B) σ) := by
  have hP : IsUnit (p.permMatrix K) := by
    change IsUnit (Matrix.permMatrixHom (R := K) p⁻¹)
    exact (Group.isUnit p⁻¹).map _
  have hLtri : L.IsLowerTriangular := fun i j hij => hL i j hij
  have hLu : IsUnit L := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isLowerTriangular L hLtri]
    simp [hLd]
  have hA' := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hL' := (Matrix.isUnit_iff_isUnit_det L).mp hLu
  have hUu : IsUnit U := by
    have hh : IsUnit (L * U) := h ▸ (hP.mul ((Matrix.isUnit_nonsing_inv_iff.mpr hA).mul hB))
    have x := (Matrix.isUnit_iff_isUnit_det (L * U)).mp hh
    rw [Matrix.det_mul] at x
    exact (Matrix.isUnit_iff_isUnit_det U).mpr (isUnit_of_mul_isUnit_right x)
  let C := L⁻¹ * (p.permMatrix K * A⁻¹)
  have hCA : C * A = L⁻¹ * p.permMatrix K := by
    simp only [C, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA', Matrix.mul_one]
  have hCB : C * B = U := by
    simp only [C, Matrix.mul_assoc]
    rw [h, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hL', Matrix.one_mul]
  refine ⟨C, (Matrix.isUnit_nonsing_inv_iff.mpr hLu).mul
    (hP.mul (Matrix.isUnit_nonsing_inv_iff.mpr hA)), ?_, ?_⟩
  · rw [hCA]
    have hLow : L⁻¹.IsLowerTriangular := by
      obtain ⟨I⟩ := hLu.nonempty_invertible
      let _ : Invertible L := I
      have b : L.BlockTriangular (fun i : Fin n => (show (Fin n)ᵒᵈ from i)) :=
        fun i j hij => hL i j hij
      exact fun i j hij => Matrix.blockTriangular_inv_of_blockTriangular b hij
    have hdet := ((Matrix.isUnit_iff_isUnit_det L⁻¹).mp
      (Matrix.isUnit_nonsing_inv_iff.mpr hLu)).ne_zero
    rw [Matrix.det_of_isLowerTriangular L⁻¹ hLow] at hdet
    exact lower_perm_unique _ p hLow (fun i => Finset.prod_ne_zero_iff.mp hdet i (Finset.mem_univ _))
  · rw [hCB]
    have hdet := ((Matrix.isUnit_iff_isUnit_det U).mp hUu).ne_zero
    rw [Matrix.det_of_isUpperTriangular hU] at hdet
    exact upper_unique _ hU (fun i => Finset.prod_ne_zero_iff.mp hdet i (Finset.mem_univ _))

end RotaTwo

#print axioms RotaTwo.from_plu

namespace RotaTwo
open Matrix

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def test (x y : ZMod 5) (board : Fin 3) (col : Fin 2) : ZMod 5 :=
  if board = 2 ∧ col = 1 then x
  else y - (((2 * board.val + col.val : ℕ) : ZMod 5) * x)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem two_rows_miss_one_board :
    ∀ a b c d : ZMod 5, (a ≠ 0 ∨ b ≠ 0) → (c ≠ 0 ∨ d ≠ 0) →
      ∃ k : Fin 3, ∀ j : Fin 2, test a b k j ≠ 0 ∧ test c d k j ≠ 0 := by
  decide

def threeBoards (k : Fin 3) : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
  fun i j => if k = 2 ∧ j = 1 then if i = 0 then 1 else 0
    else if i = 0 then -((2 * k.val + j.val : ℕ) : ZMod 5) else 1

theorem threeBoards_units (k : Fin 3) : IsUnit (threeBoards k) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
  fin_cases k <;> decide

set_option linter.unusedTactic false in
theorem test_mul (C : Matrix (Fin 2) (Fin 2) (ZMod 5)) (i : Fin 2)
    (k : Fin 3) (j : Fin 2) :
    (C * threeBoards k) i j = test (C i 0) (C i 1) k j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  unfold threeBoards test
  split <;> simp_all
  all_goals ring

theorem three_boards_not_simultaneously_unique :
    ∀ C : Matrix (Fin 2) (Fin 2) (ZMod 5), IsUnit C →
      ∃ k : Fin 3, ¬ ∃! σ, Placement (C * threeBoards k) σ := by
  intro C h
  have hdet := ((Matrix.isUnit_iff_isUnit_det C).mp h).ne_zero
  rw [Matrix.det_fin_two] at hdet
  have h1 : C 0 0 ≠ 0 ∨ C 0 1 ≠ 0 := by
    by_contra! z
    exact hdet (by simp [z.1,z.2])
  have h2 : C 1 0 ≠ 0 ∨ C 1 1 ≠ 0 := by
    by_contra! z
    exact hdet (by simp [z.1,z.2])
  obtain ⟨k, hk⟩ := two_rows_miss_one_board _ _ _ _ h1 h2
  have hall (i j : Fin 2) : (C * threeBoards k) i j ≠ 0 := by
    rw [test_mul]
    fin_cases i
    · exact (hk j).1
    · exact (hk j).2
  refine ⟨k, ?_⟩
  rintro ⟨σ, _, hm⟩
  have he := hm (Equiv.refl _) (fun i => hall i i)
  have hw := hm (Equiv.swap (0 : Fin 2) 1) (fun i => hall i _)
  have z := congrArg (fun p : Equiv.Perm (Fin 2) => p 0) (he.trans hw.symm)
  simp at z

end RotaTwo

#print axioms RotaTwo.threeBoards_units
#print axioms RotaTwo.three_boards_not_simultaneously_unique

namespace RotaTwo
open Matrix

theorem placement_perm_iff {n : ℕ} {K : Type*} [Semiring K]
    (M : Matrix (Fin n) (Fin n) K) (p σ : Equiv.Perm (Fin n)) :
    Placement (M * p.permMatrix K) σ ↔ Placement M (σ.trans p.symm) := by
  rw [PEquiv.mul_toMatrix_toPEquiv]
  rfl

/-- Fully supported placement witnesses need not have a common cell. -/
theorem unique_pair_no_shared_cell_of_derangement {n : ℕ} {K : Type*} [Semiring K]
    (A C : Matrix (Fin n) (Fin n) K) (p : Equiv.Perm (Fin n))
    (hfree : ∀ i, p i ≠ i) (ha : ∃! σ, Placement (C * A) σ)
    {σ τ : Equiv.Perm (Fin n)}
    (hs : Placement (C * A) σ)
    (ht : Placement (C * (A * p.permMatrix K)) τ) :
    ∀ i, τ i ≠ σ i := by
  rw [← Matrix.mul_assoc] at ht
  have e := (placement_perm_iff (C*A) p τ).mp ht
  obtain ⟨u, _, uniq⟩ := ha
  have he : τ.trans p.symm = σ := (uniq _ e).trans (uniq _ hs).symm
  have row (i : Fin n) : τ i = p (σ i) := by
    have x := congrArg (fun v : Equiv.Perm (Fin n) => p (v i)) he
    simpa using x
  intro i
  rw [row]
  exact hfree _

end RotaTwo

#print axioms RotaTwo.unique_pair_no_shared_cell_of_derangement

namespace RotaTwo
open Matrix

/-- Two invertible boards can be forceable but incompatible with any one shared cell veto. -/
theorem deranged_pair_can_be_pinned {n : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (p : Equiv.Perm (Fin n)) (hA : IsUnit A) :
    ∃ C, IsUnit C ∧ (∃! σ, Placement (C*A) σ) ∧
      (∃! τ, Placement (C*(A*p.permMatrix K)) τ) := by
  have ha := (Matrix.isUnit_iff_isUnit_det A).mp hA
  refine ⟨A⁻¹, Matrix.isUnit_nonsing_inv_iff.mpr hA, ?_, ?_⟩
  · rw [Matrix.nonsing_inv_mul _ ha]
    exact upper_unique _ (fun i j hij => Matrix.one_apply_ne (ne_of_gt hij))
      (fun i => by simp)
  · rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ha]
    simpa only [Matrix.one_mul] using lower_perm_unique (1 : Matrix (Fin n) (Fin n) K) p
      (fun i j hij => Matrix.one_apply_ne (ne_of_lt hij)) (fun i => by simp)

end RotaTwo

#print axioms RotaTwo.deranged_pair_can_be_pinned

namespace RotaTwo
open Matrix

theorem rankTwo_pivot {K : Type*} [Field K]
    (X : Matrix (Fin 2) (Fin 2) K) (hx : X 0 0 ≠ 0) :
    ∃ L U : Matrix (Fin 2) (Fin 2) K,
      (∀ i j, i < j → L i j = 0) ∧ (∀ i, L i i = 1) ∧ U.IsUpperTriangular ∧ X = L * U := by
  let v := X 1 0 / X 0 0
  let L : Matrix (Fin 2) (Fin 2) K := fun i j => if i = j then 1 else if i = 1 ∧ j = 0 then v else 0
  let U : Matrix (Fin 2) (Fin 2) K := fun i j => if i = 0 then X 0 j else if j = 0 then 0 else X 1 1 - v * X 0 1
  refine ⟨L, U, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [L]
  · intro i
    fin_cases i <;> rfl
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [U]
  · ext i j
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [L,U,v,hx]

theorem rankTwo_all_pairs {K : Type*} [Field K]
    (A B : Matrix (Fin 2) (Fin 2) K) (ha : IsUnit A) (hb : IsUnit B) :
    ∃ C, IsUnit C ∧ (∃! σ, Placement (C * A) σ) ∧ (∃! σ, Placement (C * B) σ) := by
  classical
  let X := A⁻¹ * B
  have hu : IsUnit X := (Matrix.isUnit_nonsing_inv_iff.mpr ha).mul hb
  have hor : X 0 0 ≠ 0 ∨ X 1 0 ≠ 0 := by
    have hd := ((Matrix.isUnit_iff_isUnit_det X).mp hu).ne_zero
    rw [Matrix.det_fin_two] at hd
    by_contra! z
    exact hd (by simp [z.1,z.2])
  let p : Equiv.Perm (Fin 2) := if X 0 0 = 0 then Equiv.swap 0 1 else 1
  let Y := p.permMatrix K * X
  have hy : Y 0 0 ≠ 0 := by
    dsimp [Y]
    rw [PEquiv.toMatrix_toPEquiv_mul]
    change X (p 0) 0 ≠ 0
    by_cases hz : X 0 0 = 0
    · simpa [p,hz] using hor.resolve_left (not_not_intro hz)
    · simp [p,hz]
  obtain ⟨L,U,hl,hd,ht,he⟩ := rankTwo_pivot Y hy
  exact from_plu A B L U p ha hb hl hd ht he

end RotaTwo
#print axioms RotaTwo.rankTwo_all_pairs

namespace RotaTwo
open Matrix

def UniversallyPinnableF5 (m : ℕ) : Prop :=
  ∀ A : Fin m → Matrix (Fin 2) (Fin 2) (ZMod 5), (∀ i, IsUnit (A i)) →
    ∃ C : Matrix (Fin 2) (Fin 2) (ZMod 5), IsUnit C ∧ ∀ i, ∃! σ, Placement (C * A i) σ

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem universally_pinnable_F5_iff (m : ℕ) : UniversallyPinnableF5 m ↔ m ≤ 2 := by
  constructor
  · intro h
    by_contra! hh
    let A (i : Fin m) := threeBoards (if hi : i.val < 3 then ⟨i.val, hi⟩ else 0)
    obtain ⟨C,hc,each⟩ := h A (fun _ => threeBoards_units _)
    obtain ⟨k,hk⟩ := three_boards_not_simultaneously_unique C hc
    apply hk
    let i : Fin m := ⟨k.val, k.isLt.trans_le (by omega)⟩
    have be : A i = threeBoards k := by
      simp [A,i,k.isLt]
    simpa only [be] using each i
  · intro hm A hA
    interval_cases m
    · exact ⟨1,isUnit_one,fun i => Fin.elim0 i⟩
    · obtain ⟨C,hc,h₁,_⟩ := rankTwo_all_pairs (A 0) (A 0) (hA 0) (hA 0)
      exact ⟨C,hc,fun i => by fin_cases i; exact h₁⟩
    · obtain ⟨C,hc,h₁,h₂⟩ := rankTwo_all_pairs (A 0) (A 1) (hA 0) (hA 1)
      exact ⟨C,hc,fun i => by fin_cases i; exacts [h₁,h₂]⟩

end RotaTwo
#print axioms RotaTwo.universally_pinnable_F5_iff
