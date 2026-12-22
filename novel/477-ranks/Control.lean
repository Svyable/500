import Target
open Stitch
private def fixedOrder (i : Nat) := if i=12 then 12 else if i<6 then i else 17-i
example : Grace 12 (added 1 1 0) fixedOrder ∧ edits 6 fixedOrder=[] := by
  unfold Grace
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro e h
    have l : (added 1 1 0).all (fun z => decide (z.1≤12 ∧ z.2≤12)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp l e h)
  all_goals decide +kernel
