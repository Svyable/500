/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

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
namespace AffineAvoidance

open MvPolynomial
open scoped BigOperators

variable {K σ : Type*} [Field K]

/-- Product of the unshifted factors (repetitions are retained). -/
def plain (L : List (MvPolynomial σ K × K)) : MvPolynomial σ K :=
  (L.map Prod.fst).prod

/-- Product with the supplied additive offsets. -/
def shifted (L : List (MvPolynomial σ K × K)) : MvPolynomial σ K :=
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
      have ha := h a (by simp [l])
      have hb : ∀ z ∈ l, z.1.totalDegree ≤ 1 := fun z hz => h z (by simp [l, hz])
      have hl := ih hb (by simp)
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
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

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
  · intro i
    simpa [sub_eq_add_neg, sub_ne_zero] using ha (X i, -a i) (hin i)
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

/-- Append one homogenizing coordinate. -/
def border (A : Matrix ι ι K) (c : ι → K) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) K :=
  Matrix.fromBlocks A (fun i _ => c i) 0 1

theorem border_det (A : Matrix ι ι K) (c : ι → K) :
    (border A c).det = A.det := by
  simp [border]

theorem border_left (A : Matrix ι ι K) (c : ι → K) (z : ι ⊕ Unit → K) (i : ι) :
    (border A c).mulVec z (Sum.inl i) =
      A.mulVec (z ∘ Sum.inl) i + c i * z (Sum.inr ()) := by
  simp [border, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

theorem border_right (A : Matrix ι ι K) (c : ι → K) (z : ι ⊕ Unit → K) :
    (border A c).mulVec z (Sum.inr ()) = z (Sum.inr ()) := by
  simp [border, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- A single-variable homogeneous lift is equivalent to affine avoidance:
divide the homogeneous vector by its nonzero final coordinate. -/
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
      | inr i => cases i; simpa [z, border_right] using (one_ne_zero : (1 : K) ≠ 0)

end Matrix
end AffineAvoidance
