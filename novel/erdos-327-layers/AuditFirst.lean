import First

namespace Erdos327

theorem first_ceiling :
    ∃ L : ℕ, ∀ N ≥ L, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ x + y ∣ x*y) →
      1000000 * A.card < 729747 * N :=
  SmoothTransfer.First.density

#print axioms first_ceiling

end Erdos327
