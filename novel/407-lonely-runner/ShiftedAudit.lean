import ShiftedFalse

/-! Independent restatement and dependency audit for `ShiftedFalse.lean`. -/

open Runner Runner.Shifted

/-- The statement, unfolded: for these `n` there are distinct positive integer
speeds and real phases such that at every real time some runner is closer than
`1/(n+1)` to an integer. -/
example (n : ℕ) (hn : (5 ≤ n ∧ n ≤ 28) ∨ 95 ≤ n) :
    ∃ (v : Fin n → ℕ) (α : Fin n → ℝ), Function.Injective v ∧ (∀ i, 0 < v i) ∧
      ∀ t : ℝ, ∃ i, ∃ a : ℤ, |α i + v i * t - a| < 1 / (n + 1) := by
  have h := shifted_fails n hn
  simp only [ShiftedLonely, Far, not_forall, not_exists, not_le] at h
  obtain ⟨v, α, hv, hpos, h⟩ := h
  exact ⟨v, α, hv, hpos, fun t => by
    obtain ⟨i, a, ha⟩ := h t
    exact ⟨i, a, ha⟩⟩

#print axioms Runner.Shifted.Cert.walk_sound
#print axioms Runner.Shifted.Cert.refutes
#print axioms Runner.Shifted.refutes_of_cover
#print axioms Runner.Shifted.cover
#print axioms Runner.Shifted.large
#print axioms Runner.Shifted.Cert.refute5
#print axioms Runner.Shifted.Cert.refute27
#print axioms Runner.Shifted.shifted_fails
