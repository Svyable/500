import Mathlib.Data.Fintype.Prod
import Phase
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace CubePhase
open Finset K6Directions
open scoped Classical
noncomputable section

abbrev D := Fin 4
abbrev Phases := Fin 8 → EdgeBits D
abbrev Face := Fin 8 × Finset D × D × D

def bad (e : Phases) (r : Face) : Prop :=
  let (w,S,i,j) := r
  i ∈ S ∧ j ∈ S ∧ i ≠ j ∧ ¬ FlatAt (e w) S i j

-- Both orders of each face are counted.
def charge (e : Phases) (p : D → ℝ) (r : Face) : ℝ :=
  if bad e r then 4515840 * (1-p r.2.2.1)^2 * (1-p r.2.2.2)^2 else 0

def adjusted (e : Phases) (p : D → ℝ) :=
  cost (p 0) (p 1) (p 2) (p 3) + ∑ r, charge e p r

def mean (p : D → ℝ) := mid (mid (p 0) (p 1)) (mid (p 2) (p 3))

private theorem nn (e : Phases) (p : D → ℝ) (r : Face) : 0 ≤ charge e p r := by
  unfold charge
  split
  · exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)
  · exact le_rfl

theorem optimal (e : Phases) (p : D → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    cost (mean p) (mean p) (mean p) (mean p) ≤ adjusted e p := by
  unfold adjusted
  have h := average _ _ _ _ (hp 0) (hp 1) (hp 2) (hp 3)
  apply le_trans _ (le_add_of_nonneg_right (sum_nonneg (s := univ) (fun r _ => nn e p r)))
  apply le_trans _ h
  apply le_add_of_nonneg_right
  exact mul_nonneg (by norm_num) (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_nonneg (by norm_num) (sq_nonneg _)))

set_option maxHeartbeats 1000000 in
theorem rigidity (e : Phases) (p : D → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i < 1) :
    cost (mean p) (mean p) (mean p) (mean p) = adjusted e p ↔
      (∀ i, p i = p 0) ∧ (∀ w, Switch (e w)) := by
  have h (i : D) := And.intro (hp i).1 (hp i).2.le
  have eq := equality _ _ _ _ (h 0) (h 1) (h 2) (h 3)
  have pos : 0 ≤ ∑ r, charge e p r := sum_nonneg (fun r _ => nn e p r)
  have bound := average _ _ _ _ (h 0) (h 1) (h 2) (h 3)
  have lo : cost (mean p) (mean p) (mean p) (mean p) ≤ cost (p 0) (p 1) (p 2) (p 3) := by
    apply le_trans _ bound
    apply le_add_of_nonneg_right
    exact mul_nonneg (by norm_num) (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_nonneg (by norm_num) (sq_nonneg _)))
  unfold adjusted
  constructor
  · intro hit
    have zero : ∑ r, charge e p r = 0 := by linarith
    have flat := (sum_eq_zero_iff_of_nonneg (fun r _ => nn e p r)).mp zero
    rw [zero,add_zero] at hit
    obtain ⟨a,b,c⟩ := eq.mp hit
    constructor
    · intro i
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
      rcases this with rfl|rfl|rfl|rfl <;> simp [a,b,c]
    · intro w
      apply (flat_iff_switch _).mp
      intro S i hi j hj ne
      by_contra no
      have u := flat (w,S,i,j) (mem_univ _)
      unfold charge at u
      rw [ite_eq_left (show bad e (w,S,i,j) from ⟨hi,hj,ne,no⟩)] at u
      exact (ne_of_gt (mul_pos (mul_pos (by norm_num : (0:ℝ) < 4515840)
        (pow_pos (sub_pos.mpr (hp i).2) 2)) (pow_pos (sub_pos.mpr (hp j).2) 2))) u
  · rintro ⟨a,g⟩
    have zero : ∑ r, charge e p r = 0 := by
      apply sum_eq_zero
      rintro ⟨w,S,i,j⟩ _
      have flat := (flat_iff_switch _).mpr (g w)
      have good : ¬ bad e (w,S,i,j) := fun h => h.2.2.2 (flat S i h.1 j h.2.1 h.2.2.1)
      exact ite_eq_right good
    rw [zero,add_zero]
    exact eq.mpr ⟨(a 1).symm,(a 1).trans (a 2).symm,(a 2).trans (a 3).symm⟩

#print axioms optimal
#print axioms rigidity
end
end CubePhase
