module
public import Bounds

@[expose] public section

namespace Fair

/-- The worst regular effective-depth score at a scale of
128 h² 2^h is 2h up to bounded additive error, even at deficiency one. -/
theorem regular_resolution_envelope (h : ℕ) (hh : 16 ≤ h) :
    (∀ (V C : Type) [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C],
      Fintype.card V ≤ 128*h^2*2^h → ∀ (F : C → Clause V) (p : C → ℝ),
      Derives F ∅ ∅ p → score F p ≤ 2*(h:ℝ) + 16) ∧
    (∃ (m k : ℕ) (p : Idx m k → ℝ),
      Fintype.card (Var m k) ≤ 128*h^2*2^h ∧
      Fintype.card (Idx m k) = Fintype.card (Var m k) + 1 ∧
      Function.Injective (blocks m k) ∧ Minimal (blocks m k) ∧
      Derives (blocks m k) ∅ ∅ p ∧
      2*(h:ℝ) - 1 ≤ score (blocks m k) p) := by
  constructor
  · intro V C _ _ _ _ hn F p d
    exact ceiling h hh hn F p d
  · exact witness h hh

end Fair
