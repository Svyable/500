/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquarePacking.Square

/-!
# The `k × k` grid: `k ∈ totals (k²)`
-/

namespace Erdos106

open Finset

section Grid

variable (k : ℕ)

/-- The `k × k` grid of squares of side `1 / k`; index `i` sits in cell `(i / k, i % k)`. -/
noncomputable def gridSq (i : Fin (k ^ 2)) : Sq :=
  ⟨((((i.val / k : ℕ) : ℝ) + 1 / 2) / k, (((i.val % k : ℕ) : ℝ) + 1 / 2) / k), 1, 0, 1 / k,
    by norm_num, by positivity⟩

theorem gridSq_axis (i : Fin (k ^ 2)) : (gridSq k i).AxisParallel := by
  simp [gridSq, Sq.AxisParallel]

theorem gridSq_cell (hk : 1 ≤ k) (i : Fin (k ^ 2)) (p : ℝ × ℝ) (hp : p ∈ (gridSq k i).inner) :
    ((i.val / k : ℕ) : ℝ) < k * p.1 ∧ k * p.1 < ((i.val / k : ℕ) : ℝ) + 1 ∧
      ((i.val % k : ℕ) : ℝ) < k * p.2 ∧ k * p.2 < ((i.val % k : ℕ) : ℝ) + 1 := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  rw [Sq.mem_inner_iff (gridSq_axis k i)] at hp
  obtain ⟨h1, h2⟩ := hp
  rw [abs_lt] at h1 h2
  simp only [gridSq] at h1 h2
  have e1 : (k : ℝ) * ((((i.val / k : ℕ) : ℝ) + 1 / 2) / k) = ((i.val / k : ℕ) : ℝ) + 1 / 2 := by
    field_simp
  have e3 : (k : ℝ) * ((((i.val % k : ℕ) : ℝ) + 1 / 2) / k) = ((i.val % k : ℕ) : ℝ) + 1 / 2 := by
    field_simp
  have e2 : (k : ℝ) * (1 / k / 2) = 1 / 2 := by field_simp
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem gridSq_disjoint (hk : 1 ≤ k) : Pairwise fun i j =>
    Disjoint (gridSq k i).inner (gridSq k j).inner := by
  intro i j hne
  rw [Set.disjoint_left]
  intro p hpi hpj
  obtain ⟨a1, a2, a3, a4⟩ := gridSq_cell k hk i p hpi
  obtain ⟨b1, b2, b3, b4⟩ := gridSq_cell k hk j p hpj
  have hA := cell_eq a1 a2 b1 b2
  have hB := cell_eq a3 a4 b3 b4
  apply hne
  apply Fin.ext
  rw [← Nat.div_add_mod i.val k, ← Nat.div_add_mod j.val k, hA, hB]

theorem gridSq_inside (hk : 1 ≤ k) (i : Fin (k ^ 2)) : (gridSq k i).closed ⊆ unitSquare := by
  intro p hp
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hk2 : k ^ 2 = k * k := sq k
  have hi := i.isLt
  have hA : i.val / k < k := Nat.div_lt_of_lt_mul (by omega)
  have hB : i.val % k < k := Nat.mod_lt _ (by omega)
  have hA' : ((i.val / k : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast hA
  have hB' : ((i.val % k : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast hB
  rw [Sq.mem_closed_iff (gridSq_axis k i)] at hp
  obtain ⟨h1, h2⟩ := hp
  rw [abs_le] at h1 h2
  simp only [gridSq] at h1 h2
  have : (0 : ℝ) ≤ ((i.val / k : ℕ) : ℝ) := Nat.cast_nonneg _
  have : (0 : ℝ) ≤ ((i.val % k : ℕ) : ℝ) := Nat.cast_nonneg _
  have e1 : ((((i.val / k : ℕ) : ℝ) + 1 / 2) / k) - 1 / k / 2 = ((i.val / k : ℕ) : ℝ) / k := by
    field_simp; ring
  have e2 : ((((i.val / k : ℕ) : ℝ) + 1 / 2) / k) + 1 / k / 2 =
      (((i.val / k : ℕ) : ℝ) + 1) / k := by field_simp; ring
  have e3 : ((((i.val % k : ℕ) : ℝ) + 1 / 2) / k) - 1 / k / 2 = ((i.val % k : ℕ) : ℝ) / k := by
    field_simp; ring
  have e4 : ((((i.val % k : ℕ) : ℝ) + 1 / 2) / k) + 1 / k / 2 =
      (((i.val % k : ℕ) : ℝ) + 1) / k := by field_simp; ring
  have f1 : (((i.val / k : ℕ) : ℝ) + 1) / k ≤ 1 := by rw [div_le_one hkr]; linarith
  have f2 : (((i.val % k : ℕ) : ℝ) + 1) / k ≤ 1 := by rw [div_le_one hkr]; linarith
  have f3 : (0 : ℝ) ≤ ((i.val / k : ℕ) : ℝ) / k := by positivity
  have f4 : (0 : ℝ) ≤ ((i.val % k : ℕ) : ℝ) / k := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The `k × k` grid packing. -/
noncomputable def gridPacking (hk : 1 ≤ k) : Packing (k ^ 2) where
  sq := gridSq k
  inside := gridSq_inside k hk
  disjoint := gridSq_disjoint k hk

theorem gridPacking_total (hk : 1 ≤ k) : (gridPacking k hk).total = k := by
  have hk0 : (k : ℝ) ≠ 0 := by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    exact this.ne'
  simp only [Packing.total, gridPacking, gridSq, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  field_simp

theorem gridPacking_axis (hk : 1 ≤ k) : (gridPacking k hk).AxisParallel := gridSq_axis k

end Grid

/-- The grid gives `k ∈ totals (k²)`, so `f(k²) ≥ k`. -/
theorem k_mem_totals_sq {k : ℕ} (hk : 1 ≤ k) : (k : ℝ) ∈ totals (k ^ 2) :=
  ⟨gridPacking k hk, gridPacking_total k hk⟩

end Erdos106
