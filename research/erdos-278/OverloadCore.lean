/-
Copyright 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open scoped BigOperators
namespace Erdos278.Overload

variable {ι : Type*} [DecidableEq ι]

/-- The exact overlap loss of an independent family in one common residue. -/
def loss (w : ι → ℚ) (s : Finset ι) : ℚ :=
  (∑ i ∈ s, w i) - 1 + ∏ i ∈ s, (1 - w i)

omit [DecidableEq ι] in
@[simp] theorem loss_empty (w : ι → ℚ) : loss w ∅ = 0 := by
  simp [loss]

omit [DecidableEq ι] in
@[simp] theorem loss_singleton (w : ι → ℚ) (a : ι) : loss w {a} = 0 := by
  simp [loss]

theorem loss_insert_delta (w : ι → ℚ) (s : Finset ι) (a : ι) (ha : a ∉ s) :
    loss w (insert a s) = loss w s + w a * (1 - ∏ i ∈ s, (1 - w i)) := by
  simp only [loss,Finset.sum_insert ha,Finset.prod_insert ha]
  ring

theorem loss_insert_ge (w : ι → ℚ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (s : Finset ι) (a : ι) : loss w s ≤ loss w (insert a s) := by
  by_cases ha : a ∈ s
  · rw [Finset.insert_eq_of_mem ha]
  · rw [loss_insert_delta w s a ha]
    have hprod : (∏ i ∈ s, (1 - w i)) ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => sub_nonneg.mpr (hw i).2)
        (fun i _ => by linarith [(hw i).1])
    linarith [mul_nonneg (hw a).1 (sub_nonneg.mpr hprod)]

theorem loss_mono (w : ι → ℚ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    {s t : Finset ι} (hst : s ⊆ t) : loss w s ≤ loss w t := by
  have aux (u : Finset ι) : loss w s ≤ loss w (s ∪ u) := by
    induction u using Finset.induction_on with
    | empty => simp
    | insert a u _ ih =>
      rw [Finset.union_insert]
      exact ih.trans (loss_insert_ge w hw _ _)
  simpa [Finset.union_eq_right.mpr hst] using aux t

theorem loss_nonneg (w : ι → ℚ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (s : Finset ι) : 0 ≤ loss w s := by
  simpa using loss_mono w hw (Finset.empty_subset s)

theorem loss_pair (w : ι → ℚ) {a b : ι} (hab : a ≠ b) :
    loss w {a,b} = w a * w b := by
  simp [loss, hab]
  ring

def triple (a b c : ℚ) : ℚ := a*b+a*c+b*c-a*b*c

theorem loss_triple (w : ι → ℚ) {a b c : ι}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    loss w {a,b,c} = triple (w a) (w b) (w c) := by
  simp [loss, triple, hab, hac, hbc]
  ring

theorem triple_mono {a b c A B C : ℚ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (haA : a ≤ A) (hbB : b ≤ B) (hcC : c ≤ C)
    (hB : B ≤ 1) (hC : C ≤ 1) :
    triple a b c ≤ triple A B C := by
  have hbc : 0 ≤ b+c-b*c := by
    nlinarith [mul_nonneg hb (show 0 ≤ 1-c by linarith)]
  have hAc : 0 ≤ A+c-A*c := by
    nlinarith [mul_nonneg (ha.trans haA) (show 0 ≤ 1-c by linarith)]
  have hAB : 0 ≤ A+B-A*B := by
    nlinarith [mul_nonneg (ha.trans haA) (sub_nonneg.mpr hB)]
  unfold triple
  calc
    a*b+a*c+b*c-a*b*c ≤ A*b+A*c+b*c-A*b*c := by
      nlinarith [mul_nonneg (sub_nonneg.mpr haA) hbc]
    _ ≤ A*B+A*c+B*c-A*B*c := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hbB) hAc]
    _ ≤ A*B+A*C+B*C-A*B*C := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hcC) hAB]

/-- Among the three pairing shapes of four ordered weights, outside-in wins. -/
theorem outside_in {a b c d : ℚ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    a*d+b*c ≤ a*b+c*d ∧ a*d+b*c ≤ a*c+b*d := by
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr (hab.trans hbc))
      (sub_nonneg.mpr (hbc.trans hcd))]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd)]

theorem collision_choice {a b c d : ℚ} (ha : 0 < a) :
    triple a b c ≤ a*d+b*c ↔ b+c-b*c ≤ d := by
  unfold triple
  constructor
  · intro h
    by_contra! h'
    nlinarith [mul_pos ha (sub_pos.mpr h')]
  · intro h
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr h)]

theorem collision_tie {a b c d : ℚ} (ha : 0 < a) :
    triple a b c = a*d+b*c ↔ b+c-b*c = d := by
  unfold triple
  have id : a*b+a*c+b*c-a*b*c - (a*d+b*c) = a*(b+c-b*c-d) := by ring
  constructor
  · intro h
    have hz : a*(b+c-b*c-d) = 0 := by linarith
    rcases mul_eq_zero.mp hz with h'|h'
    · exact (ha.ne' h').elim
    · linarith
  · intro h
    rw [h] at id
    simp at id
    linarith

#print axioms loss_mono
#print axioms triple_mono
#print axioms outside_in
end Erdos278.Overload
