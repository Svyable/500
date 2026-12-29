import Bounds

namespace Fair

/-- The worst regular effective-depth score below a dyadic variable
budget has leading coefficient two, even at deficiency one. -/
theorem regular_resolution_envelope (h : ℕ) (hh : 64 ≤ h) :
    (∀ (V C : Type) [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C],
      Fintype.card V ≤ 2^h → ∀ (F : C → Clause V) (p : C → ℝ),
      Derives F ∅ ∅ p → score F p ≤ 2*(h:ℝ) + 4) ∧
    (∃ (m k : ℕ) (p : Idx m k → ℝ),
      Fintype.card (Var m k) ≤ 2^h ∧
      Fintype.card (Idx m k) = Fintype.card (Var m k) + 1 ∧
      Function.Injective (blocks m k) ∧ Minimal (blocks m k) ∧
      Derives (blocks m k) ∅ ∅ p ∧
      2*(h:ℝ) - 6*(Nat.clog 2 h : ℝ) - 15 ≤ score (blocks m k) p) := by
  constructor
  · intro V C _ _ _ _ hn F p d
    exact ceiling h hn F p d
  · exact witness h hh

end Fair
