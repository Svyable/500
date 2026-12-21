import Tower

namespace PathTwins

theorem cover (m : Nat) : ∃ n, m+1 ≤ depth (n+1) ∧ depth (n+1) ≤ 2*m+2 := by
  induction m with
  | zero => exact ⟨0, by decide, by decide⟩
  | succ m ih =>
    obtain ⟨n,lo,hi⟩ := ih
    by_cases e : depth (n+1) = m+1
    · exact ⟨n+1, by rw [depth, e]; omega, by rw [depth, e]; omega⟩
    exact ⟨n, by omega, by omega⟩

/-- The quadratic upper bound holds at every truncation, starting at one. -/
theorem allDepths (m : Nat) :
    ∃ s t : Tree, size s = size t ∧ size s < (2*m+4)*(2*m+4) ∧
      centered s ∧ centered t ∧ ¬ Iso s t ∧
      (∀ p, coeff (m+1) s p = coeff (m+1) t p) := by
  obtain ⟨n,lo,hi⟩ := cover m
  refine ⟨tower (n+1) false, tower (n+1) true, ?_, ?_, towerCenter n false,
    towerCenter n true, towerDifferent (n+1), ?_⟩
  · rw [towerSize, towerSize]
  · rw [towerSize]
    have h : depth (n+1)+2 ≤ 2*m+4 := by omega
    have b := Nat.mul_le_mul h h
    rw [← quadratic] at b
    omega
  · intro p
    unfold coeff
    apply towerForests n
    intro s hs
    simp [show ¬ s.cuts ≤ m+1 by omega]

end PathTwins
#print axioms PathTwins.allDepths
