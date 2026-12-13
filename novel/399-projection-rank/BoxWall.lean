import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Binary-box wall for separated trifferent codes

The binary box of a word `x` is the set of points differing from `x` in
every coordinate.  Trifference is exactly the statement that no point lies
in three boxes.  This file records the exact counting identities and the
fractional tiling showing that box incidence plus the pair-overlap bound
coming from minimum distance cannot, by themselves, beat the base `3 / 2`.
An exponential saving must use integrality / higher-order structure beyond
those two linear constraints.
-/

namespace ProofAtlas500.Trifference.BoxWall

open Finset

abbrev Word (n : ℕ) := Fin n → Fin 3

variable {n : ℕ}

def Trifferent (C : Finset (Word n)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ y → x ≠ z → y ≠ z →
    ∃ i, x i ≠ y i ∧ x i ≠ z i ∧ y i ≠ z i

/-- No point lies in the binary boxes of three distinct codewords. -/
theorem box_no_triple {C : Finset (Word n)} (hC : Trifferent C)
    {x y z : Word n} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (w : Word n) :
    ¬ (∀ i, w i ≠ x i ∧ w i ≠ y i ∧ w i ≠ z i) := by
  intro hw
  obtain ⟨i, h1, h2, h3⟩ := hC x hx y hy z hz hxy hxz hyz
  have a := (hw i).1
  have b := (hw i).2.1
  have c := (hw i).2.2
  have v1 : (x i).val ≠ (y i).val := fun h => h1 (Fin.ext h)
  have v2 : (x i).val ≠ (z i).val := fun h => h2 (Fin.ext h)
  have v3 : (y i).val ≠ (z i).val := fun h => h3 (Fin.ext h)
  have v4 : (w i).val ≠ (x i).val := fun h => a (Fin.ext h)
  have v5 : (w i).val ≠ (y i).val := fun h => b (Fin.ext h)
  have v6 : (w i).val ≠ (z i).val := fun h => c (Fin.ext h)
  have := (x i).isLt
  have := (y i).isLt
  have := (z i).isLt
  have := (w i).isLt
  omega

/-- A binary box has exactly `2 ^ n` points. -/
theorem box_card (x : Word n) :
    (univ.filter fun y : Word n => ∀ i, y i ≠ x i).card = 2 ^ n := by
  have h : (univ.filter fun y : Word n => ∀ i, y i ≠ x i)
      = Fintype.piFinset (fun i => univ \ {x i}) := by
    ext y
    simp [Fintype.mem_piFinset]
  rw [h, Fintype.card_piFinset]
  have hcard : ∀ i : Fin n, (univ \ {x i} : Finset (Fin 3)).card = 2 := by
    intro i
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_singleton]
  rw [Finset.prod_congr rfl (fun i _ => hcard i), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- Two boxes at Hamming distance `d` meet in exactly `2 ^ (n - d)` points. -/
theorem box_inter_card (x z : Word n) :
    (univ.filter fun y : Word n => (∀ i, y i ≠ x i) ∧ ∀ i, y i ≠ z i).card
      = 2 ^ (n - (univ.filter fun i => x i ≠ z i).card) := by
  have h : (univ.filter fun y : Word n => (∀ i, y i ≠ x i) ∧ ∀ i, y i ≠ z i)
      = Fintype.piFinset (fun i => univ \ {x i, z i}) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, mem_sdiff,
      mem_insert, mem_singleton, not_or]
    constructor
    · rintro ⟨h1, h2⟩ i
      exact ⟨h1 i, h2 i⟩
    · intro h
      exact ⟨fun i => (h i).1, fun i => (h i).2⟩
  rw [h, Fintype.card_piFinset]
  have hcard : ∀ i : Fin n, (univ \ {x i, z i} : Finset (Fin 3)).card
      = if x i = z i then 2 else 1 := by
    intro i
    by_cases hi : x i = z i
    · simp [hi, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    · have h2 : ({x i, z i} : Finset (Fin 3)).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simp [hi]), Finset.card_singleton]
      simp [hi, Finset.card_sdiff_of_subset (Finset.subset_univ _), h2]
  rw [Finset.prod_congr rfl (fun i _ => hcard i)]
  have hprod : (∏ i : Fin n, (if x i = z i then 2 else 1))
      = ∏ _i ∈ univ.filter (fun i => x i = z i), 2 := by
    rw [Finset.prod_filter]
  rw [hprod, Finset.prod_const]
  congr 1
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin n))) (p := fun i => x i = z i)
  have hneg : (univ.filter fun i => ¬ x i = z i)
      = univ.filter fun i => x i ≠ z i := rfl
  rw [hneg] at hsplit
  simp only [Finset.card_univ, Fintype.card_fin] at hsplit
  omega

/-- Fractional tiling: weight `2 ^ (-n)` on every word gives box incidence
exactly `1` at every point, with total weight `(3 / 2) ^ n`. -/
theorem fractional_incidence (w : Word n) :
    ((univ.filter fun x : Word n => ∀ i, x i ≠ w i).card : ℚ) / 2 ^ n = 1 := by
  have h := box_card (n := n) w
  rw [h]
  field_simp
  push_cast
  ring

/-- Exact wall.  The box-counting identity `S + 2D = M * 2 ^ n`, the ambient
identity `Z + S + D = 3 ^ n`, nonnegativity, and the pair-overlap bound
`D ≤ M ^ 2 / 2 * 2 ^ (n - r)` (the bound minimum distance `> r` gives via
`box_inter_card`) are simultaneously satisfied at `M = (3 / 2) ^ n`,
whenever `4 ^ n ≤ 3 ^ n * 2 ^ (n - r)` — in particular for `r = 7n / 50`,
since `(4 / 3) ≤ 2 ^ (43 / 50)`.  Hence no argument using only those
constraints can force an exponential saving below `3 / 2`; the missing
input is integrality / triple-or-higher correlation structure. -/
theorem box_constraints_wall (r : ℕ)
    (h : (4 : ℚ) ^ n ≤ 3 ^ n * 2 ^ (n - r)) :
    ∃ M Z S D : ℚ,
      M = (3 / 2) ^ n ∧
      S + 2 * D = M * 2 ^ n ∧
      Z + S + D = 3 ^ n ∧
      0 ≤ Z ∧ 0 ≤ S ∧ 0 ≤ D ∧
      D ≤ M ^ 2 / 2 * 2 ^ (n - r) := by
  refine ⟨(3 / 2) ^ n, 3 ^ n / 2, 0, 3 ^ n / 2, rfl, ?_, ?_,
    by positivity, le_rfl, by positivity, ?_⟩
  · rw [div_pow]
    field_simp
    ring
  · ring
  · have hA : (0 : ℚ) < 3 ^ n := by positivity
    have key := mul_le_mul_of_nonneg_left h (le_of_lt hA)
    rw [div_pow]
    field_simp
    have h4 : ((2 : ℚ) ^ n) ^ 2 = 4 ^ n := by
      rw [sq, ← mul_pow]; norm_num
    nlinarith [h, h4, hA]

#print axioms box_no_triple
#print axioms box_card
#print axioms box_inter_card
#print axioms fractional_incidence
#print axioms box_constraints_wall

end ProofAtlas500.Trifference.BoxWall
