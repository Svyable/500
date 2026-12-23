module
public import Mathlib.Tactic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section

/-! Checked integer dual carrier for the nine-pile threshold. A certificate is
a finite weighted family of permissible monotone rank subsets. This file
proves soundness independently of the search procedure. -/
namespace NinePiles
open Finset
abbrev Rank := Fin 9
abbrev Mask := Finset Rank
def scale : ℤ := 720720
def suffix (i : Rank) (m : Mask) : ℤ := ((m.filter (fun j => i ≤ j)).card : ℤ)
def weight (d : Rank → ℤ) (m : Mask) : ℤ := ∑ i ∈ m, ∑ j ∈ univ.filter (· ≤ i), d j
def total (d : Rank → ℤ) : ℤ := weight d univ
def coverage {ι : Type} [Fintype ι] (m : ι → Mask) (c : ι → ℤ) (j : Rank) : ℤ := ∑ i, c i * suffix j (m i)
def cost {ι : Type} [Fintype ι] (c : ι → ℤ) : ℤ := ∑ i, c i

theorem weight_transpose (d : Rank → ℤ) (m : Mask) :
    weight d m = ∑ j : Rank, suffix j m * d j := by
  classical
  unfold weight suffix
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_filter, sum_const, nsmul_eq_mul]

theorem weighted_transpose {ι : Type} [Fintype ι] (d : Rank → ℤ) (m : ι → Mask) (c : ι → ℤ) :
    ∑ i, c i * weight d (m i) = ∑ j : Rank, coverage m c j * d j := by
  simp only [weight_transpose, mul_sum, mul_assoc, coverage, sum_mul]
  rw [sum_comm]

/-- The loss is the exact integer advantage obtained by mandatory positive gaps. -/
theorem affine_dual
    {ι : Type} [Fintype ι] (d : Rank → ℤ) (m : ι → Mask) (c : ι → ℤ) (g : Rank → ℤ) (S : ℤ)
    (hc : ∀ m, 0 ≤ c m)
    (hcap : ∀ i, c i ≠ 0 → weight d (m i) ≤ S)
    (hg : ∀ j, 0 ≤ g j ∧ g j ≤ d j)
    (hcover : ∀ j, scale * suffix j univ ≤ coverage m c j ∨ d j = 0) :
    scale * total d + ∑ j : Rank, (coverage m c j - scale * suffix j univ) * g j
      ≤ cost c * S := by
  have h1 : ∑ i, c i * weight d (m i) ≤ cost c * S := by
    unfold cost
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    by_cases h : c i = 0
    · simp [h]
    · exact mul_le_mul_of_nonneg_left (hcap i h) (hc i)
  rw [weighted_transpose] at h1
  have h2 : scale * total d +
      ∑ j : Rank, (coverage m c j - scale * suffix j univ) * g j
        ≤ ∑ j : Rank, coverage m c j * d j := by
    unfold total
    rw [weight_transpose, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro j _
    rcases hcover j with h | h
    · have hh := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hg j).2)
      nlinarith only [hh]
    · have hz : g j = 0 := le_antisymm (h ▸ (hg j).2) (hg j).1
      simp [h,hz]
  exact h2.trans h1
end NinePiles

namespace NinePiles
open Finset
def coordinate (d : Rank → ℤ) (i : Rank) : ℤ := ∑ j ∈ univ.filter (· ≤ i), d j

/-- Any nondecreasing nonnegative rank weights have nonnegative adjacent gaps. -/
def gaps (w : Rank → ℤ) (j : Rank) : ℤ := w j - if j.val = 0 then 0 else w (j-1)

theorem gaps_nonneg (w : Rank → ℤ) (hw : Monotone w) (h0 : 0 ≤ w 0) :
    ∀ j, 0 ≤ gaps w j := by
  intro j
  fin_cases j <;> norm_num [gaps] <;> first | exact h0 | exact hw (by decide)

theorem coordinate_gaps (w : Rank → ℤ) (i : Rank) : coordinate (gaps w) i = w i := by
  fin_cases i <;> simp [coordinate, gaps, sum_filter, Fin.sum_univ_succ]

theorem weight_gaps (w : Rank → ℤ) (m : Mask) :
    weight (gaps w) m = ∑ i ∈ m, w i := by
  apply sum_congr rfl
  intro i _
  exact coordinate_gaps w i

/-- The 17/6 long-chain bound gives the exact prediction for B ≥ 19. -/
theorem ratio_cut (B r s S : ℤ) (hb : 19 ≤ B)
    (hr : 0 ≤ r ∧ r < 9) (hs : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3)

    (hr2 : s = 2 → 2 ≤ r) (hr3 : s = 3 → 5 ≤ r)
    (hratio : 6 * (9 * B + r) ≤ 17 * S) :
    3 * B + 3 + s ≤ S := by
  rcases hs with h | h | h | h <;> omega

/-- A valid affine exclusion at B=8 propagates to every larger budget when
the dual cost is at most three times the scale. No additional search. -/
theorem affine_propagate (B r s z loss S : ℤ) (hb : 8 ≤ B)
    (hz : 0 ≤ z) (hslope : z ≤ 3 * scale)
    (hbad : S ≤ 3*B+2+s)
    (hbase : z * (3*8+2+s)-loss < scale*(9*8+r))
    (hbound : scale*(9*B+r)+loss ≤ z*S) : False := by
  have h1 := mul_le_mul_of_nonneg_left hbad hz
  have h2 := mul_nonneg (sub_nonneg.mpr hslope) (sub_nonneg.mpr hb)
  unfold scale at *
  nlinarith only [h1,h2,hbase,hbound]

end NinePiles

#print axioms NinePiles.affine_dual
#print axioms NinePiles.affine_propagate
#print axioms NinePiles.coordinate_gaps
