import Sharp
open CutTwins
def wt (i : Nat) := i+1
example : ¬ Near 4 (score 1 wt (twins 1).1) (score 1 wt (twins 1).2) := by
  intro h
  have bad : score 1 wt (twins 1).1 0 3 ≠ score 1 wt (twins 1).2 0 3 := by decide +kernel
  exact bad (h 0 3 (by decide))
