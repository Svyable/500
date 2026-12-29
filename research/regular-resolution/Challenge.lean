import Bounds

/- A separate statement file with a complete proof. It shares the checked
lemmas in Bounds and imports no endpoint from Solution. -/
namespace Fair
theorem regular_resolution_envelope (h : ℕ) (hh : 64 ≤ h) :
    (∀ (V C : Type) [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C],
      Fintype.card V ≤ 2^h → ∀ (F : C → Clause V) (p : C → ℝ),
      Derives F ∅ ∅ p → score F p ≤ 2*(h:ℝ) + 4) ∧
    (∃ (m k : ℕ) (p : Idx m k → ℝ),
      Fintype.card (Var m k) ≤ 2^h ∧
      Fintype.card (Idx m k) = Fintype.card (Var m k) + 1 ∧
      Function.Injective (blocks m k) ∧ Minimal (blocks m k) ∧
      Derives (blocks m k) ∅ ∅ p ∧
      2*(h:ℝ) - 6*(Nat.clog 2 h : ℝ) - 15 ≤ score (blocks m k) p) :=
  ⟨fun _ _ _ _ _ _ hn F p d => ceiling h hn F p d, witness h hh⟩
end Fair
