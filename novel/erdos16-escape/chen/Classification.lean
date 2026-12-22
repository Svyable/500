import Chen
import Dichotomy

open Filter Finset Nat
open scoped Classical Topology
namespace Escape

/-- Exact threshold for approximation by finitely many progressions.
No assumption that the exponent set has a density. -/
theorem exponentDichotomy (A : Set ℕ) : Approx A ↔ Sparse A :=
  ⟨onlySparse energy supply A, sparseApprox A⟩

/-- Both the exponent set and the labeling may depend on the scale. -/
theorem uniformThinning (d : ℕ) (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      ∀ K : Finset ℕ, K ⊆ Ico 1 (Nat.log 2 X) → ∀ η : ℝ, 0 ≤ η →
        η * Nat.log 2 X ≤ K.card → ∀ P : ℕ → Prop,
        c * η^2 * X ≤ ((failures d X K P).card : ℝ) :=
  adaptive energy supply d hd

/-- Arbitrary parts of the exponent sequence can be deleted independently
on each scale. The constant depends only on the shift. -/
theorem oscillation (d : ℕ) (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      ∀ A : Set ℕ, ∀ η : ℝ, 0 ≤ η →
        η * Nat.log 2 X ≤ ((Ico 1 (Nat.log 2 X)).filter (· ∈ A)).card →
        c * η^2 * X ≤ ((changes d X A).card : ℝ) :=
  masked energy supply d hd

#print axioms rotate
#print axioms anchors
#print axioms exponentDichotomy
#print axioms uniformThinning
#print axioms oscillation

end Escape
