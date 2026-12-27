import Quad
import Mathlib.Data.Nat.GCD.Basic

open Runner Runner.Quad

-- Independent restatement in the speeds y, x, x+y, x+2y and every integer lift.
private def good (x y d t : ℝ) :=
  ∀ v : ℝ, v = x ∨ v = y ∨ v = x+y ∨ v = x+2*y → ∀ z : ℤ, d ≤ |v*t-z|

private theorem restate (x y : ℕ) (d : ℝ) (h : Exact y (x+y : ℕ) d) :
    (∃ t, good x y d t) ∧ ∀ r t, good x y r t → r ≤ d := by
  have e1 : ((x+y : ℕ) : ℝ) - y = x := by push_cast; ring
  have e2 : ((x+y : ℕ) : ℝ) + y = x+2*y := by push_cast; ring
  have e3 : ((x+y : ℕ) : ℝ) = x+y := by push_cast; ring
  obtain ⟨⟨t, a, b, c, f⟩, u⟩ := h
  rw [e1] at b; rw [e3] at c; rw [e2] at f
  refine ⟨⟨t, ?_⟩, ?_⟩
  · rintro v (rfl | rfl | rfl | rfl)
    · exact b
    · exact a
    · exact c
    · exact f
  · intro r t g
    apply u r t
    refine ⟨g _ (.inr (.inl rfl)), ?_, ?_, ?_⟩
    · rw [e1]; exact g _ (.inl rfl)
    · rw [e3]; exact g _ (.inr (.inr (.inl rfl)))
    · rw [e2]; exact g _ (.inr (.inr (.inr rfl)))

/-- The whole family y, x, x+y, x+2y for coprime positive x, y. -/
private theorem checkQuad (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (cop : Nat.Coprime x y) :
    (¬ Stuck (x+y) y ∧ (∃ t, good x y (1/4) t) ∧ ∀ r t, good x y r t → r ≤ 1/4) ∨
    (Stuck (x+y) y ∧ ∃ L, Seam (x+y) y L ∧ Best (x+y) y L ∧
      (∃ t, good x y (((L/4 : ℕ) : ℝ)/L) t) ∧
      ∀ r t, good x y r t → r ≤ ((L/4 : ℕ) : ℝ)/L) := by
  rcases fourSpectrum (x+y) y hy (by omega) (Nat.coprime_add_self_left.2 cop) with
    ⟨s, h⟩ | ⟨s, L, a, b, h⟩
  · exact Or.inl ⟨s, restate x y _ h⟩
  · exact Or.inr ⟨s, L, a, b, restate x y _ h⟩

-- Instances matching an independent rational search (scratch/ml.py).
-- x = 3, y = 4: seams 18 and 10; the residue-2 seam 18 wins with 2/9.
example : Exact 4 7 (2/9) := by
  have h := seamExact 7 4 18 (by decide) (by decide) (by decide) (by unfold Stuck; decide)
    ⟨by decide, by decide⟩ (by
      rintro n ⟨hn, -⟩; rcases hn with rfl | rfl | rfl <;> norm_num)
  norm_num at h; exact h

-- x = 7, y = 4: residue-2 seam 26 gives 3/13.
example : Exact 4 11 (3/13) := by
  have h := seamExact 11 4 26 (by decide) (by decide) (by decide) (by unfold Stuck; decide)
    ⟨by decide, by decide⟩ (by
      rintro n ⟨hn, -⟩; rcases hn with rfl | rfl | rfl <;> norm_num)
  norm_num at h; exact h

-- x = 1, y = 4: seam 13 (residue 1) beats 14 (residue 2), value 3/13.
example : Exact 4 5 (3/13) := by
  have h := seamExact 5 4 13 (by decide) (by decide) (by decide) (by unfold Stuck; decide)
    ⟨by decide, by decide⟩ (by
      rintro n ⟨hn, -⟩; rcases hn with rfl | rfl | rfl <;> norm_num)
  norm_num at h; exact h

-- x = 2, y = 5: seam 17, value 4/17.
example : Exact 5 7 (4/17) := by
  have h := seamExact 7 5 17 (by decide) (by decide) (by decide) (by unfold Stuck; decide)
    ⟨by decide, by decide⟩ (by
      rintro n ⟨hn, -⟩; rcases hn with rfl | rfl | rfl <;> norm_num)
  norm_num at h; exact h

-- x = 1, y = 2: no speed divisible by 4, value 1/4.
example : Exact 2 3 (1/4) := quarterExact 3 2 (by decide) (by unfold Stuck; decide)

#print axioms checkQuad
#print axioms Runner.Quad.fourSpectrum
#print axioms Runner.Quad.seamExact
#print axioms Runner.Quad.quarterExact
#print axioms Runner.Quad.bestSeam
