/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Offset-independent coefficient certificates for affine avoidance

The top-degree coefficients of a product of affine linear forms do not depend on
their constant terms. A nonzero such coefficient inside a grid's degree box gives
a witness avoiding every factor, by the combinatorial Nullstellensatz. Factors
may repeat: a powered certificate is a product with repeated labels.

Credit Alon (1999) for the Nullstellensatz, Wang--Yang (Hexagon 2612.08926v1)
and Wu--Peng (Hexagon 2612.08500v1) for the affine-avoidance research context.
This is independently implemented; it does not prove their nonvanishing input.
-/
@[expose] public section

namespace AffineAvoidance

open MvPolynomial
open scoped BigOperators

variable {K σ : Type*} [Field K]

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Product of the unshifted factors (repetitions are retained). -/
noncomputable def plain (L : List (MvPolynomial σ K × K)) : MvPolynomial σ K :=
  (L.map Prod.fst).prod

/-- Product with the supplied additive offsets. -/
noncomputable def shifted (L : List (MvPolynomial σ K × K)) : MvPolynomial σ K :=
  (L.map fun z => z.1 + C z.2).prod

theorem plain_degree (L : List (MvPolynomial σ K × K))
    (h : ∀ z ∈ L, z.1.totalDegree ≤ 1) :
    (plain L).totalDegree ≤ L.length := by
  induction L with
  | nil => simp [plain]
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun z hz => h z (by simp [hz]))
    simp only [plain, List.map_cons, List.prod_cons, List.length_cons] at *
    exact (totalDegree_mul _ _).trans (by omega)

theorem shifted_degree (L : List (MvPolynomial σ K × K))
    (h : ∀ z ∈ L, z.1.totalDegree ≤ 1) :
    (shifted L).totalDegree ≤ L.length := by
  induction L with
  | nil => simp [shifted]
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun z hz => h z (by simp [hz]))
    have had : (a.1 + C a.2).totalDegree ≤ 1 := by
      exact (totalDegree_add _ _).trans (by simpa using ha)
    simp only [shifted, List.map_cons, List.prod_cons, List.length_cons] at *
    exact (totalDegree_mul _ _).trans (by omega)

/-- Removing the constant terms changes only degrees strictly below the number
of factors. The nonempty premise handles the zero-degree empty product. -/
theorem difference_degree (L : List (MvPolynomial σ K × K))
    (h : ∀ z ∈ L, z.1.totalDegree ≤ 1) (hne : L ≠ []) :
    (shifted L - plain L).totalDegree < L.length := by
  induction L with
  | nil => exact (hne rfl).elim
  | cons a l ih =>
    cases l with
    | nil =>
      simp [shifted, plain]
    | cons b t =>
      let l := b :: t
      have ha := h a (by simp)
      have hb : ∀ z ∈ l, z.1.totalDegree ≤ 1 := fun z hz => h z (by simp [l, hz])
      have hl : (shifted l - plain l).totalDegree < l.length := ih hb (by simp)
      have hp := plain_degree l hb
      have hshift : (a.1 + C a.2).totalDegree ≤ 1 :=
        (totalDegree_add _ _).trans (by simpa using ha)
      change ((a.1 + C a.2) * shifted l - a.1 * plain l).totalDegree < l.length + 1
      rw [show (a.1 + C a.2) * shifted l - a.1 * plain l =
          (a.1 + C a.2) * (shifted l - plain l) + C a.2 * plain l by ring]
      apply (totalDegree_add _ _).trans_lt
      apply max_lt_iff.mpr
      constructor
      · exact (totalDegree_mul _ _).trans_lt (by omega)
      · exact (totalDegree_mul _ _).trans_lt (by simp only [totalDegree_C]; omega)

/-- Every degree-`L.length` coefficient is independent of the affine offsets. -/
theorem top_coefficient (L : List (MvPolynomial σ K × K))
    (h : ∀ z ∈ L, z.1.totalDegree ≤ 1) (m : σ →₀ ℕ)
    (hm : m.degree = L.length) :
    (shifted L).coeff m = (plain L).coeff m := by
  by_cases he : L = []
  · simp [he, shifted, plain]
  have hz : (shifted L - plain L).coeff m = 0 := by
    apply coeff_eq_zero_of_totalDegree_lt
    rw [← Finsupp.degree_apply, hm]
    exact difference_degree L h he
  change (coeffAddMonoidHom m) (shifted L - plain L) = 0 at hz
  rw [map_sub, sub_eq_zero] at hz
  exact hz

/-- A concrete nonzero top coefficient supplies an actual common affine witness
on any sufficiently large coordinate grid. No witness is a premise. -/
theorem exists_avoid_of_coefficient [Finite σ]
    (L : List (MvPolynomial σ K × K))
    (h : ∀ z ∈ L, z.1.totalDegree ≤ 1) (m : σ →₀ ℕ)
    (hm : m.degree = L.length) (hc : (plain L).coeff m ≠ 0)
    (S : σ → Finset K) (hS : ∀ i, m i < (S i).card) :
    ∃ x : σ → K, (∀ i, x i ∈ S i) ∧
      ∀ z ∈ L, eval x z.1 + z.2 ≠ 0 := by
  have hn : (shifted L).coeff m ≠ 0 := by
    rw [top_coefficient L h m hm]
    exact hc
  have hd : (shifted L).totalDegree = m.degree := by
    apply le_antisymm
    · rw [hm]
      exact shifted_degree L h
    · rw [Finsupp.degree_apply]
      exact le_totalDegree (mem_support_iff.mpr hn)
  obtain ⟨x, hx, hev⟩ :=
    combinatorial_nullstellensatz_exists_eval_ne_zero (shifted L) m hn hd S hS
  refine ⟨x, hx, ?_⟩
  intro z hz hz0
  apply hev
  unfold shifted
  rw [map_list_prod, List.map_map]
  apply List.prod_eq_zero
  refine List.mem_map.mpr ⟨z, hz, ?_⟩
  simpa using hz0

section Matrix
variable {ι : Type*} [Fintype ι]

/-- The row linear form in native multivariate polynomials. -/
noncomputable def rowPoly (A : Matrix ι ι K) (i : ι) : MvPolynomial ι K :=
  ∑ j, C (A i j) * X j

theorem row_degree (A : Matrix ι ι K) (i : ι) :
    (rowPoly A i).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro j _
  exact (totalDegree_mul _ _).trans (by simp)

theorem eval_row (A : Matrix ι ι K) (i : ι) (x : ι → K) :
    eval x (rowPoly A i) = A.mulVec x i := by
  simp [rowPoly, Matrix.mulVec, dotProduct]

/-- Exact finite matrix consumer; the list may encode different positive
multiplicities. Every output row must occur, with its actual offset. -/
theorem matrix_affine_of_certificate [Fintype K] [DecidableEq K]
    (A : Matrix ι ι K) (a b : ι → K)
    (L : List (MvPolynomial ι K × K))
    (h : ∀ z ∈ L, z.1.totalDegree ≤ 1)
    (hrows : ∀ i, (rowPoly A i, b i) ∈ L)
    (m : ι →₀ ℕ) (hm : m.degree = L.length)
    (hc : (plain L).coeff m ≠ 0)
    (hbox : ∀ i, m i < Fintype.card K - 1) :
    ∃ x : ι → K, (∀ i, x i ≠ a i) ∧
      ∀ i, A.mulVec x i + b i ≠ 0 := by
  let S : ι → Finset K := fun i => Finset.univ.erase (a i)
  have hs : ∀ i, m i < (S i).card := by
    intro i
    simpa [S] using hbox i
  obtain ⟨x, hx, ha⟩ := exists_avoid_of_coefficient L h m hm hc S hs
  refine ⟨x, ?_, ?_⟩
  · intro i
    simpa [S] using hx i
  · intro i
    simpa only [eval_row] using ha (rowPoly A i, b i) (hrows i)

/-- Full-grid powered certificate version: each input exclusion and each
output exclusion must appear, and the degree box permits exponents up to q-1. -/
theorem matrix_full_grid_of_certificate [Fintype K] [DecidableEq K]
    (A : Matrix ι ι K) (a b : ι → K)
    (L : List (MvPolynomial ι K × K))
    (h : ∀ z ∈ L, z.1.totalDegree ≤ 1)
    (hin : ∀ i, (X i, -a i) ∈ L)
    (hout : ∀ i, (rowPoly A i, b i) ∈ L)
    (m : ι →₀ ℕ) (hm : m.degree = L.length)
    (hc : (plain L).coeff m ≠ 0)
    (hbox : ∀ i, m i < Fintype.card K) :
    ∃ x : ι → K, (∀ i, x i ≠ a i) ∧
      ∀ i, A.mulVec x i + b i ≠ 0 := by
  obtain ⟨x, _, ha⟩ := exists_avoid_of_coefficient L h m hm hc
    (fun _ => Finset.univ) (by simpa using hbox)
  refine ⟨x, ?_, ?_⟩
  · intro i he
    apply ha (X i, -a i) (hin i)
    simp [he]
  · intro i
    simpa only [eval_row] using ha (rowPoly A i, b i) (hout i)

/-- FC-style nowhere-zero pair, on an arbitrary finite row/column index. -/
def HasNowhereZeroPair (A : Matrix ι ι K) : Prop :=
  ∃ x : ι → K, (∀ i, x i ≠ 0) ∧ (∀ i, A.mulVec x i ≠ 0)

/-- Specialization to the exact FC F5 pair predicate, conditional only on the
explicit row-product coefficient certificate, not on a proposed witness. -/
theorem f5_pair_of_certificate {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 5))
    (L : List (MvPolynomial (Fin n) (ZMod 5) × ZMod 5))
    (h : ∀ z ∈ L, z.1.totalDegree ≤ 1)
    (hrows : ∀ i, (rowPoly A i, 0) ∈ L)
    (m : Fin n →₀ ℕ) (hm : m.degree = L.length)
    (hc : (plain L).coeff m ≠ 0) (hbox : ∀ i, m i < 4) :
    HasNowhereZeroPair A := by
  obtain ⟨x, hx, hy⟩ := matrix_affine_of_certificate A 0 0 L h hrows m hm hc
    (by simpa using hbox)
  exact ⟨x, hx, by simpa using hy⟩

variable [DecidableEq ι]

/-- Append one homogenizing coordinate. -/
def border (A : Matrix ι ι K) (c : ι → K) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) K :=
  Matrix.fromBlocks A (Matrix.of fun i _ => c i) 0 1

theorem border_det (A : Matrix ι ι K) (c : ι → K) :
    (border A c).det = A.det := by
  unfold border
  rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

omit [DecidableEq ι] in
theorem border_left (A : Matrix ι ι K) (c : ι → K) (z : ι ⊕ Unit → K) (i : ι) :
    (border A c).mulVec z (Sum.inl i) =
      A.mulVec (z ∘ Sum.inl) i + c i * z (Sum.inr ()) := by
  simp [border, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

omit [DecidableEq ι] in
theorem border_right (A : Matrix ι ι K) (c : ι → K) (z : ι ⊕ Unit → K) :
    (border A c).mulVec z (Sum.inr ()) = z (Sum.inr ()) := by
  simp [border, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- A single-variable homogeneous lift is equivalent to affine avoidance:
divide the homogeneous vector by its nonzero final coordinate. -/
omit [DecidableEq ι] in
theorem bordered_iff_affine (A : Matrix ι ι K) (c : ι → K) :
    HasNowhereZeroPair (border A c) ↔
      ∃ x : ι → K, (∀ i, x i ≠ 0) ∧ ∀ i, A.mulVec x i + c i ≠ 0 := by
  constructor
  · rintro ⟨z, hz, hy⟩
    let w := z (Sum.inr ())
    have hw : w ≠ 0 := hz _
    refine ⟨fun i => z (Sum.inl i) / w, fun i => div_ne_zero (hz _) hw, ?_⟩
    intro i hi
    apply hy (Sum.inl i)
    rw [border_left]
    have hh : (A.mulVec (fun i => z (Sum.inl i) / w) i + c i) * w =
        A.mulVec (z ∘ Sum.inl) i + c i * w := by
      rw [add_mul]
      congr 1
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Function.comp_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_assoc, div_mul_cancel₀ _ hw]
    rw [← hh, hi, zero_mul]
  · rintro ⟨x, hx, hy⟩
    let z : ι ⊕ Unit → K := Sum.elim x (fun _ => 1)
    refine ⟨z, ?_, ?_⟩
    · intro i
      cases i with
      | inl i => exact hx i
      | inr i => exact one_ne_zero
    · intro i
      cases i with
      | inl i => simpa [z, border_left, Function.comp_def] using hy i
      | inr i => cases i; simp [z, border_right]

end Matrix

section Controls
local notation "F" => ZMod 5
local notation "P" => MvPolynomial (Fin 2) F

noncomputable def twoForms (b c : F) : List (P × F) :=
  [(X 0 + X 1, b), (X 0 - X 1, c)]

theorem twoForms_plain (b c : F) :
    plain (twoForms b c) = (X 0 : P)^2 - X 1^2 := by
  simp only [plain, twoForms, List.map_cons, List.prod_cons, List.map_nil, List.prod_nil,
    mul_one]
  ring

theorem twoForms_unbalanced (b c : F) :
    (plain (twoForms b c)).coeff (Finsupp.single 0 2) = 1 := by
  rw [twoForms_plain]
  change (coeffAddMonoidHom (Finsupp.single 0 2)) ((X 0 : P)^2 - X 1^2) = 1
  rw [map_sub]
  change ((X 0 : P)^2).coeff (Finsupp.single 0 2) -
    ((X 1 : P)^2).coeff (Finsupp.single 0 2) = 1
  simp [coeff_X_pow, Finsupp.single_eq_single_iff]

/-- A balanced monomial can vanish despite a different nonzero certificate.
Requiring one fixed monomial would discard this legitimate affine client. -/
theorem twoForms_balanced_zero (b c : F) :
    (plain (twoForms b c)).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = 0 := by
  rw [twoForms_plain]
  change (coeffAddMonoidHom (Finsupp.single 0 1 + Finsupp.single 1 1))
    ((X 0 : P)^2 - X 1^2) = 0
  rw [map_sub]
  change ((X 0 : P)^2).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) -
    ((X 1 : P)^2).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = 0
  have h0 : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 : Fin 2 →₀ ℕ) ≠
      Finsupp.single 0 2 := by
    intro e
    have hh := congrArg (fun d : Fin 2 →₀ ℕ => d 1) e
    simp at hh
  have h1 : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 : Fin 2 →₀ ℕ) ≠
      Finsupp.single 1 2 := by
    intro e
    have hh := congrArg (fun d : Fin 2 →₀ ℕ => d 0) e
    simp at hh
  simp [coeff_X_pow, Ne.symm h0, Ne.symm h1]

/-- All 25 output offsets of this nonsingular two-row example are avoidable
with both input coordinates nonzero, from the unbalanced coefficient. -/
theorem twoForms_affine (b c : F) :
    ∃ x : Fin 2 → F, (∀ i, x i ≠ 0) ∧
      x 0 + x 1 + b ≠ 0 ∧ x 0 - x 1 + c ≠ 0 := by
  let L := twoForms b c
  let m : Fin 2 →₀ ℕ := Finsupp.single 0 2
  have hdegree : ∀ z ∈ L, z.1.totalDegree ≤ 1 := by
    intro z hz
    simp [L, twoForms] at hz
    rcases hz with rfl | rfl
    · exact (totalDegree_add _ _).trans (by simp)
    · have he : (X 0 : P) - X 1 = X 0 + C (-1) * X 1 := by simp; ring
      rw [he]
      apply (totalDegree_add _ _).trans
      apply max_le
      · simp
      · exact (totalDegree_mul _ _).trans (by simp)
  have hm : m.degree = L.length := by simp [m, L, twoForms, Finsupp.degree_single]
  have hc : (plain L).coeff m ≠ 0 := by
    dsimp [m, L]
    rw [twoForms_unbalanced]
    exact one_ne_zero
  have hs : ∀ i : Fin 2, m i < ((Finset.univ : Finset F).erase 0).card := by
    intro i
    have hc4 : ((Finset.univ : Finset F).erase 0).card = 4 := by decide
    rw [hc4]
    by_cases hi : i = 0
    · subst i; simp [m]
    · simp [m, hi]
  obtain ⟨x, hx, hL⟩ := exists_avoid_of_coefficient L hdegree m hm hc
    (fun _ => Finset.univ.erase 0) hs
  refine ⟨x, fun i => by simpa using hx i, ?_, ?_⟩
  · have h := hL (X 0 + X 1, b) (by simp [L, twoForms])
    change eval x (X 0 + X 1 : P) + b ≠ 0 at h
    rw [eval_add, eval_X, eval_X] at h
    exact h
  · have h := hL (X 0 - X 1, c) (by simp [L, twoForms])
    change eval x (X 0 - X 1 : P) + c ≠ 0 at h
    rw [map_sub, eval_X, eval_X] at h
    exact h

end Controls
end AffineAvoidance
