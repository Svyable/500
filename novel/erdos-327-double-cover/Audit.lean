import C327Single
import C327Double

namespace Erdos327

/-- The original condition and its doubled variant, at a common threshold. -/
theorem density_ceilings :
    ∃ L : ℕ, ∀ N ≥ L, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      ((∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ x + y ∣ x * y) →
        1000000 * A.card < 749923 * N) ∧
      ((∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ x + y ∣ 2 * x * y) →
        1000000 * A.card < 737265 * N) := by
  obtain ⟨L, h⟩ := SmoothTransfer.Clique1.density
  obtain ⟨M, g⟩ := SmoothTransfer.Clique2.density
  refine ⟨max L M, ?_⟩
  intro N hn A hs
  obtain ⟨hl, hm⟩ := max_le_iff.mp hn
  exact ⟨fun ha => h N hl A hs (by simpa only [one_mul] using ha), g N hm A hs⟩

#print axioms density_ceilings
end Erdos327
