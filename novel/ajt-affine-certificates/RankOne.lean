/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

/-!
# Two-coordinate aggregate repair and affine rank-one avoidance

Two nonzero weighted coordinates with allowed-set cardinalities summing
strictly above the field order can independently repair any prescribed aggregate.
The remaining coordinates are freely chosen in their allowed sets. Applied to
a diagonal plus a rank-one update, two choices per coordinate are forbidden,
so fields of order at least five always suffice, even for singular matrices.

This is an independent elementary affine subfamily of the AJT setting; no claim
of the full conjecture. The four-element boundary is a failure at a specified
aggregate, not a counterexample to unrestricted affine avoidance.
-/

@[expose] public section

namespace RankOneAvoidance

open scoped BigOperators
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Two weighted lists of choices whose sizes sum above the field cardinality
can realize every desired sum. -/
theorem two_choices (S T : Finset K) (u v t : K)
    (hu : u ≠ 0) (hv : v ≠ 0) (h : Fintype.card K < S.card + T.card) :
    ∃ a ∈ S, ∃ b ∈ T, u * a + v * b = t := by
  classical
  by_contra! hn
  let U := S.image (fun a => u * a)
  let V := T.image (fun b => t - v * b)
  have hu' : U.card = S.card := Finset.card_image_of_injective _ (fun _ _ e =>
    mul_left_cancel₀ hu e)
  have hv' : V.card = T.card := by
    apply Finset.card_image_of_injective
    intro a b e
    apply mul_left_cancel₀ hv
    linear_combination -e
  have hd : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a, ha, ha'⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, hb'⟩ := Finset.mem_image.mp hy
    apply hn a ha b hb
    linear_combination ha' - hb'
  have hc := Finset.card_le_univ (U ∪ V)
  rw [Finset.card_union_of_disjoint hd, hu', hv'] at hc
  omega

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- All other coordinates are filled first. Two active coordinates then
correct the scalar aggregate without leaving the specified coordinate grid. -/
theorem grid_sum (S : ι → Finset K) (v : ι → K) (t : K)
    (hne : ∀ i, (S i).Nonempty) (a b : ι) (hab : a ≠ b)
    (ha : v a ≠ 0) (hb : v b ≠ 0)
    (hcap : Fintype.card K < (S a).card + (S b).card) :
    ∃ x : ι → K, (∀ i, x i ∈ S i) ∧ ∑ i, v i * x i = t := by
  classical
  choose x0 hx0 using hne
  let R := (Finset.univ.erase a).erase b
  let r := ∑ i ∈ R, v i * x0 i
  obtain ⟨y, hy, z, hz, heq⟩ := two_choices (S a) (S b) (v a) (v b)
    (t - r) ha hb hcap
  let x : ι → K := fun i => if i = a then y else if i = b then z else x0 i
  refine ⟨x, ?_, ?_⟩
  · intro i
    by_cases hia : i = a
    · subst i; simpa [x] using hy
    · by_cases hib : i = b
      · subst i; simpa [x, hab.symm] using hz
      · simpa [x, hia, hib] using hx0 i
  · have hsum : ∑ i ∈ R, v i * x i = r := by
      apply Finset.sum_congr rfl
      intro i hi
      have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hib : i ≠ b := (Finset.mem_erase.mp hi).1
      simp [x, hia, hib]
    calc
      (∑ i, v i * x i) =
          (∑ i ∈ R, v i * x i) + v b * x b + v a * x a := by
        rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ a)]
        rw [← Finset.sum_erase_add (Finset.univ.erase a) _
          (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
      _ = t := by
        rw [hsum]
        simp [x, hab.symm]
        linear_combination heq

omit [Field K] in
/-- Removing two specified values costs at most two choices. -/
theorem two_erase_card (a b : K) :
    Fintype.card K - 2 ≤ ((Finset.univ.erase a).erase b).card := by
  have h1 : (Finset.univ.erase a : Finset K).card = Fintype.card K - 1 := by simp
  by_cases hm : b ∈ (Finset.univ.erase a : Finset K)
  · rw [Finset.card_erase_of_mem hm, h1]
    omega
  · rw [Finset.erase_eq_of_notMem hm, h1]
    omega

/-- Diagonal plus rank-one model, with the aggregate specified in advance.
No nonsingularity assumption is made. -/
theorem rankOne_prescribed (d u v a b : ι → K) (t : K)
    (hq : 5 ≤ Fintype.card K) (hd : ∀ i, d i ≠ 0)
    (i j : ι) (hij : i ≠ j) (hi : v i ≠ 0) (hj : v j ≠ 0) :
    ∃ x : ι → K, (∑ k, v k * x k) = t ∧
      (∀ k, x k ≠ a k) ∧ ∀ k, d k * x k + u k * t + b k ≠ 0 := by
  let S : ι → Finset K := fun k =>
    (Finset.univ.erase (a k)).erase ((-u k * t - b k) / d k)
  have hS (k : ι) : Fintype.card K - 2 ≤ (S k).card :=
    two_erase_card _ _
  have hne (k : ι) : (S k).Nonempty := Finset.card_pos.mp (by
    have := hS k
    omega)
  have hcap : Fintype.card K < (S i).card + (S j).card := by
    have := hS i
    have := hS j
    omega
  obtain ⟨x, hx, hxt⟩ := grid_sum S v t hne i j hij hi hj hcap
  refine ⟨x, hxt, ?_, ?_⟩
  · intro k
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hx k)).2).1
  · intro k he
    apply (Finset.mem_erase.mp (hx k)).1
    apply (eq_div_iff (hd k)).2
    linear_combination he

/-- Actual native matrix version, retaining the prescribed aggregate. -/
theorem matrix_rankOne_prescribed (d u v a b : ι → K) (t : K)
    (hq : 5 ≤ Fintype.card K) (hd : ∀ i, d i ≠ 0)
    (i j : ι) (hij : i ≠ j) (hi : v i ≠ 0) (hj : v j ≠ 0) :
    ∃ x : ι → K, (∑ k, v k * x k) = t ∧
      (∀ k, x k ≠ a k) ∧
      ∀ k, (Matrix.diagonal d + Matrix.vecMulVec u v).mulVec x k + b k ≠ 0 := by
  obtain ⟨x, hxt, hxa, hxb⟩ := rankOne_prescribed d u v a b t hq hd i j hij hi hj
  refine ⟨x, hxt, hxa, ?_⟩
  intro k
  have he : (Matrix.diagonal d + Matrix.vecMulVec u v).mulVec x k =
      d k * x k + u k * t := by
    rw [Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, mul_assoc]
    rw [← Finset.mul_sum, hxt]
  rw [he]
  exact hxb k

/-- The cardinality-four boundary is genuinely insufficient for a prescribed
aggregate. The model may still avoid all affine exclusions at another aggregate. -/
theorem four_field_prescribed_failure (hq : Fintype.card K = 4) :
    ∃ c d : K, ¬ ∃ x : Fin 2 → K, x 0 + x 1 = 0 ∧
      x 0 ≠ 0 ∧ x 0 - 1 ≠ 0 ∧ x 1 ≠ -c ∧ x 1 + d ≠ 0 := by
  have hS : (((Finset.univ : Finset K).erase 0).erase 1).card = 2 := by
    rw [Finset.card_erase_of_mem (by simp), Finset.card_erase_of_mem (by simp),
      Finset.card_univ, hq]
  obtain ⟨c, d, _, heq⟩ := Finset.card_eq_two.mp hS
  refine ⟨c, d, ?_⟩
  rintro ⟨x, ht, h0, h1, hc, hd⟩
  have h1' : x 0 ≠ 1 := sub_ne_zero.mp h1
  have hx : x 0 ∈ ((Finset.univ : Finset K).erase 0).erase 1 := by
    simp [h0, h1']
  rw [heq] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with h | h
  · apply hc
    linear_combination ht - h
  · apply hd
    linear_combination ht - h

section SingularControl
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local notation "F" => ZMod 5

/-- This matrix is [[2,1],[3,4]] over F5, so its determinant vanishes. -/
def singularRankOne : Matrix (Fin 2) (Fin 2) F :=
  Matrix.diagonal (fun _ => 1) +
    Matrix.vecMulVec (fun i => if i = 0 then 1 else 3) (fun _ => 1)

theorem singularRankOne_det : singularRankOne.det = 0 := by
  rw [Matrix.det_fin_two]
  decide

/-- Every prescribed aggregate is feasible for every pair of input and
output offsets even in this singular rank-one instance. -/
theorem singularRankOne_client (a b : Fin 2 → F) (t : F) :
    ∃ x : Fin 2 → F, x 0 + x 1 = t ∧ (∀ k, x k ≠ a k) ∧
      ∀ k, singularRankOne.mulVec x k + b k ≠ 0 := by
  obtain ⟨x, hx, ha, hb⟩ := matrix_rankOne_prescribed
    (fun _ : Fin 2 => (1 : F)) (fun i => if i = 0 then 1 else 3) (fun _ => 1)
    a b t (by decide) (fun _ => one_ne_zero) 0 1 (by decide)
    one_ne_zero one_ne_zero
  refine ⟨x, ?_, ha, hb⟩
  simpa [Fin.sum_univ_two] using hx

end SingularControl
end RankOneAvoidance
