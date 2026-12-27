import Triple

open Runner Runner.Triple

-- Independent restatement: every speed in {x, y, x+y} and every integer lift.
private def good (x y d t : ℝ) :=
  ∀ v : ℝ, v = x ∨ v = y ∨ v = x+y → ∀ z : ℤ, d ≤ |v*t-z|

private theorem checkTriple (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (cop : Nat.Coprime x y) :
    (∃ t, good x y (value x y) t) ∧ ∀ r t, good x y r t → r ≤ value x y := by
  obtain ⟨⟨t, a, b, c⟩, u⟩ := sumSpectrum x y hx hy cop
  refine ⟨⟨t, ?_⟩, ?_⟩
  · rintro v (rfl | rfl | rfl)
    · exact a
    · exact b
    · exact c
  · intro r t h
    exact u r t ⟨h _ (.inl rfl), h _ (.inr (.inl rfl)), h _ (.inr (.inr rfl))⟩

-- Instances matching an independent rational search (scratch/ml.py).
example : Exact3 3 5 (4/13) := by
  have h := sumSpectrum 3 5 (by decide) (by decide) (by decide)
  unfold value at h; norm_num at h; exact h

example : Exact3 1 2 (1/4) := by
  have h := sumSpectrum 1 2 (by decide) (by decide) (by decide)
  unfold value at h; norm_num at h; exact h

example : Exact3 4 7 (1/3) := by
  have h := sumSpectrum 4 7 (by decide) (by decide) (by decide)
  unfold value at h; norm_num at h; exact h

example : Exact3 9 5 (6/19) := by
  have h := sumSpectrum 9 5 (by decide) (by decide) (by decide)
  unfold value at h; norm_num at h; exact h

#print axioms checkTriple
#print axioms Runner.Triple.sumSpectrum
#print axioms Runner.Triple.exactL
#print axioms Runner.Triple.exactThird
#print axioms Runner.Triple.upperThird
