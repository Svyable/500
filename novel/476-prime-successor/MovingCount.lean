import Mathlib.GroupTheory.Perm.Option
import Mathlib.Data.Fintype.Perm

namespace Branching.Four
open Equiv Finset

/-- Postcomposition with a transposition identifies the four fibers. -/
theorem moving_count {I : Type} [Fintype I] [DecidableEq I]
    (size : Fintype.card I = 4) (x i : I) :
    (univ.filter fun r : Perm I => r i ≠ x).card = 18 := by
  let S := (univ : Finset (Perm I))
  let F := fun y => S.filter fun r => r i = y
  have same (y : I) : (F y).card = (F x).card := by
    refine card_bij' (fun r _ => swap x y * r) (fun r _ => swap x y * r) ?_ ?_ ?_ ?_
    · intro r hr
      exact mem_filter.mpr ⟨mem_univ _, by rw [Perm.mul_apply, (mem_filter.mp hr).2, swap_apply_right]⟩
    · intro r hr
      exact mem_filter.mpr ⟨mem_univ _, by rw [Perm.mul_apply, (mem_filter.mp hr).2, swap_apply_left]⟩
    · intro r _
      simp [← mul_assoc]
    · intro r _
      simp [← mul_assoc]
  have total : S.card = 24 := by rw [card_univ,Fintype.card_perm,size]; rfl
  have all : 4 * (F x).card = 24 := by
    calc
      _ = ∑ y : I, (F y).card := by
        rw [sum_const_nat (m := (F x).card) (fun y _ => same y),card_univ,size]
      _ = 24 := by
        unfold F
        rw [sum_card_fiberwise_eq_card_filter]
        simpa using total
  have split : (F x).card + (univ.filter fun r : Perm I => r i ≠ x).card = 24 :=
    (card_filter_add_card_filter_not (s := S) (fun r => r i = x)).trans total
  omega

end Branching.Four
#print axioms Branching.Four.moving_count
