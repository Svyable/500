/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported from Svyable/500 #470 at 95508fe9e9b162394536cbb167a2fe36cf6b8a01.
-/
module

public import Chen
public import Dichotomy

@[expose] public noncomputable section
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

/-- Linear form of `uniformThinning`: the loss is `η`, not `η²`. It comes
from the per-exponent row of the second moment (`rowEnergy`) and the
classical second-moment inequality applied row by row. -/
theorem uniformThinningLinear (d : ℕ) (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      ∀ K : Finset ℕ, K ⊆ Ico 1 (Nat.log 2 X) → ∀ η : ℝ, 0 ≤ η →
        η * Nat.log 2 X ≤ K.card → ∀ P : ℕ → Prop,
        c * η * X ≤ ((failures d X K P).card : ℝ) :=
  adaptiveLinear rowEnergy supply d hd

/-- Linear form of `oscillation`. -/
theorem oscillationLinear (d : ℕ) (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      ∀ A : Set ℕ, ∀ η : ℝ, 0 ≤ η →
        η * Nat.log 2 X ≤ ((Ico 1 (Nat.log 2 X)).filter (· ∈ A)).card →
        c * η * X ≤ ((changes d X A).card : ℝ) :=
  maskedLinear rowEnergy supply d hd

#print axioms rotate
#print axioms anchors
#print axioms exponentDichotomy
#print axioms uniformThinning
#print axioms oscillation
#print axioms rowEnergy
#print axioms uniformThinningLinear
#print axioms oscillationLinear
#print axioms targetsUpper
#print axioms OverlapBudget.certificate
#print axioms OverlapBudget.identical_attains
#print axioms OverlapBudget.additive_fails

end Escape
