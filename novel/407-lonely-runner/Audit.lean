import Runner

-- Independent statement using the actual four speeds and every integer lift.
private def good (q p d t : ℝ) :=
  ∀ v : ℝ, v = q ∨ v = p-q ∨ v = p ∨ v = p+q → ∀ z : ℤ, d ≤ |v*t-z|

private theorem checkStatement (s k : ℕ) (hk : 0 < k) (lt : 8*k < 4*s+3)
    (cop : Nat.Coprime (4*s+3) (8*k)) :
    let p : ℝ := 4*s+3
    let q : ℝ := 8*k
    let d : ℝ := (2*(s+k)+1)/(8*(s+k)+6)
    (∃ t, good q p d t) ∧ ∀ r t, good q p r t → r ≤ d := by
  obtain ⟨⟨t,a,b,c,e⟩,u⟩ := Runner.family s k hk lt cop
  refine ⟨⟨t, ?_⟩, ?_⟩
  · rintro v (rfl | rfl | rfl | rfl)
    · exact a
    · exact b
    · exact c
    · exact e
  · intro r t h
    exact u r t ⟨h _ (.inl rfl), h _ (.inr (.inl rfl)),
      h _ (.inr (.inr (.inl rfl))), h _ (.inr (.inr (.inr rfl)))⟩

example : Runner.Exact 16 19 (13/54) := by
  have h := Runner.family 4 2 (by decide) (by decide) (by decide)
  norm_num at h ⊢
  exact h

example : Runner.Exact 8 11 (7/30) := Runner.counterexample.1

#print axioms checkStatement
#print axioms Runner.family
#print axioms Runner.familyCounterexamples
#print axioms Runner.fanSun
#print axioms Runner.offSpectrum
#print axioms Runner.atlasFamily
#print axioms Runner.counterexample

example : Runner.Exact 3 5 (3/13) := by
  have h := Runner.oddExact 5 3 (by decide) (by decide) (by decide) (by decide)
  norm_num at h ⊢
  exact h

#print axioms Runner.oddUpper
#print axioms Runner.oddExact
