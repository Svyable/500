import Pack
import Bridge

namespace SmoothTransfer.Pack
variable {idx : Nat → Nat} {k D len pts : Nat}

theorem releaseBound (h : Ticket idx k D 1 0 0 0 len pts) (hd : 0 < D)
    (p : ℕ) (hp : p ≤ 1000000)
    (margin : 1 * (1000000 - p) * (D * 10000000000) < 1000000 * D.totient * pts) :
    ∃ L : ℕ, ∀ N ≥ L, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ x + y ∣ k*x*y) →
      1000000 * A.card < p * N := by
  obtain ⟨a, ha, _, rfl⟩ := h
  exact bound ha hd p hp margin

-- Paying for the same triangle twice across a handoff is forbidden.
example : walk id 1 30 60 (.add [15,30,60] .stop) (1 <<< 15) 0 = none := by
  decide +kernel

end SmoothTransfer.Pack
