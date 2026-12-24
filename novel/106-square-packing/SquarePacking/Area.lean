/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquarePacking.Grid
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Algebra.Order.Chebyshev

/-!
# The area bound for rotated squares

Every square of a packing has area `d²` (a rotation has determinant one) and the open
squares are disjoint inside `[0,1]²`, so `∑ dᵢ² ≤ 1`; Cauchy–Schwarz gives
`(∑ dᵢ)² ≤ n`. Hence `f(k²) = k`, and the open case of Erdős #106 is exactly the
statement that no packing of `k² + 1` squares has total above `k`.
-/

namespace Erdos106

open MeasureTheory Finset

/-- The rotation `(a, b) ↦ (c a + s b, -s a + c b)`. -/
noncomputable def rot (c s : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  (c • LinearMap.fst ℝ ℝ ℝ + s • LinearMap.snd ℝ ℝ ℝ).prod
    ((-s) • LinearMap.fst ℝ ℝ ℝ + c • LinearMap.snd ℝ ℝ ℝ)

theorem rot_apply (c s : ℝ) (p : ℝ × ℝ) : rot c s p = (c * p.1 + s * p.2, -s * p.1 + c * p.2) := by
  simp [rot]

theorem det_rot (c s : ℝ) : LinearMap.det (rot c s) = c ^ 2 + s ^ 2 := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, rot_apply]
  ring

namespace Sq

theorem inner_eq (q : Sq) : q.inner = (fun p => p - q.o) ⁻¹'
    (rot q.c q.s ⁻¹' (Set.Ioo (-(q.d / 2)) (q.d / 2) ×ˢ Set.Ioo (-(q.d / 2)) (q.d / 2))) := by
  ext p
  simp only [inner, Set.mem_ofPred_eq, Set.mem_preimage, rot_apply, Set.mem_prod, Set.mem_Ioo,
    abs_lt, u, v, Prod.fst_sub, Prod.snd_sub]

theorem volume_inner (q : Sq) : volume q.inner = ENNReal.ofReal (q.d ^ 2) := by
  rw [inner_eq, show (fun p : ℝ × ℝ => p - q.o) = (· + -q.o) by ext <;> simp [sub_eq_add_neg],
    Measure.volume_eq_prod, measure_preimage_add_right,
    Measure.addHaar_preimage_linearMap _ (by rw [det_rot, q.unit]; norm_num),
    det_rot, q.unit, Measure.prod_prod, Real.volume_Ioo]
  rw [inv_one, abs_one, ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (by linarith [q.nonneg])]
  congr 1
  ring

theorem isOpen_inner (q : Sq) : IsOpen q.inner := by
  have hu : Continuous q.u := by unfold u; fun_prop
  have hv : Continuous q.v := by unfold v; fun_prop
  exact (isOpen_lt (continuous_abs.comp hu) continuous_const).inter
    (isOpen_lt (continuous_abs.comp hv) continuous_const)

theorem inner_subset_closed (q : Sq) : q.inner ⊆ q.closed :=
  fun _ hp => ⟨hp.1.le, hp.2.le⟩

end Sq

theorem volume_unitSquare : volume unitSquare = 1 := by
  have : unitSquare = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    ext p
    simp only [unitSquare, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc]
    tauto
  rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  simp

namespace Packing

variable {n : ℕ}

/-- **Area bound.** The squares of a packing have total area at most one. -/
theorem sum_sq_le_one (P : Packing n) : ∑ i, (P.sq i).d ^ 2 ≤ 1 := by
  have hU : volume (⋃ i, (P.sq i).inner) = ∑ i, volume (P.sq i).inner := by
    rw [measure_iUnion (fun i j h => P.disjoint h) (fun i => (P.sq i).isOpen_inner.measurableSet),
      tsum_fintype]
  have hle : volume (⋃ i, (P.sq i).inner) ≤ volume unitSquare :=
    measure_mono (Set.iUnion_subset fun i => (Sq.inner_subset_closed _).trans (P.inside i))
  rw [hU, volume_unitSquare] at hle
  simp only [Sq.volume_inner] at hle
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _), ENNReal.ofReal_le_one] at hle
  exact hle

/-- **Cauchy–Schwarz bound.** A packing of `n` squares has `(∑ dᵢ)² ≤ n`. -/
theorem total_sq_le (P : Packing n) : P.total ^ 2 ≤ n := by
  have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n))) (f := fun i => (P.sq i).d)
  simp only [card_univ, Fintype.card_fin] at h
  calc P.total ^ 2 ≤ n * ∑ i, (P.sq i).d ^ 2 := h
    _ ≤ n * 1 := by gcongr; exact P.sum_sq_le_one
    _ = n := mul_one _

theorem total_le_sqrt (P : Packing n) : P.total ≤ Real.sqrt n :=
  Real.le_sqrt_of_sq_le P.total_sq_le

end Packing

/-- **`f(k²) = k`.** -/
theorem isGreatest_sq {k : ℕ} (hk : 1 ≤ k) : IsGreatest (totals (k ^ 2)) k := by
  refine ⟨k_mem_totals_sq hk, ?_⟩
  rintro _ ⟨P, rfl⟩
  have h := P.total_sq_le
  push_cast at h
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith [sq_nonneg (P.total - k), sq_nonneg (P.total + k)]

/-- **The exact wall.** Given the lower bound, Erdős #106 is equivalent to the upper bound
alone: no packing of `k² + 1` squares has total side length above `k`. -/
theorem conjecture_iff : Conjecture ↔ ∀ k : ℕ, 1 ≤ k → ∀ P : Packing (k ^ 2 + 1), P.total ≤ k := by
  constructor
  · intro h k hk P
    exact (h k hk).2 ⟨P, rfl⟩
  · intro h k hk
    exact ⟨k_mem_totals hk, by rintro _ ⟨P, rfl⟩; exact h k hk P⟩

/-- The best unconditional upper bound proved here for `k² + 1` squares. -/
theorem total_le_sqrt_succ {k : ℕ} (P : Packing (k ^ 2 + 1)) : P.total ≤ Real.sqrt (k ^ 2 + 1) := by
  have := P.total_le_sqrt
  push_cast at this
  exact this

end Erdos106
