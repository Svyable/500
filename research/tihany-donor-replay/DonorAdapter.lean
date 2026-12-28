import TihanyBridge
import DoubleCritical.Explicit96MainCounterexample
import DoubleCritical.Criticality

/-! Exact donor interface: Obinna Okechukwu, Hexagon 2612.10134v1.
No use of the donor's theorem before its independent build and axiom audit. -/
namespace TihanyBridge
open SimpleGraph DoubleCritical

theorem negate_from_headline (h : MainCounterexampleClaim) : ¬ FC628Statement := by
  classical
  obtain ⟨n, G, hdc, hnc, hk⟩ := h.1 kStar le_rfl
  have hsmall : 3 ≤ kStar := by norm_num [kStar]
  have hχ : G.chromaticNumber = (kStar : ℕ∞) := by
    rw [← natCast_chi G, hk]
  apply fc628_neg_of_witness G kStar hsmall hχ hnc
  · intro x
    rw [← natCast_chi (G.induce ({x}ᶜ : Set (Fin n)))]
    have hv := (vertexCritical_of_doubleCritical G hdc).2 x
    change chi (G.induce ({x}ᶜ : Set (Fin n))) + 1 = chi G at hv
    rw [hk] at hv
    exact_mod_cast (show chi (G.induce ({x}ᶜ : Set (Fin n))) < kStar by omega)
  · intro x y hxy
    rw [← natCast_chi (G.induce ({x, y}ᶜ : Set (Fin n)))]
    have he := hdc.2 x y hxy
    change chi (G.induce ({x, y}ᶜ : Set (Fin n))) + 2 = chi G at he
    rw [hk] at he
    exact_mod_cast (show chi (G.induce ({x, y}ᶜ : Set (Fin n))) < kStar - 1 by omega)

/-- The proposed exact unconditional negation. Its validity depends on the
independent kernel verification of the pinned donor, not the manuscript report. -/
theorem erdos628_neg : ¬ FC628Statement :=
  negate_from_headline explicit96_main_counterexample

#print axioms DoubleCritical.explicit96_main_counterexample
#print axioms negate_from_headline
#print axioms erdos628_neg
end TihanyBridge
