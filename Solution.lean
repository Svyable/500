/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Classification

@[expose] public section
open Filter Finset Nat
open scoped Classical Topology

namespace ExponentThreshold

/-- Natural density zero, measured on [0,N). -/
def sparse (A : Set ℕ) : Prop :=
  Tendsto (fun n : ℕ => (Nat.count (· ∈ A) n : ℝ) / (n : ℝ)) atTop (𝓝 0)

/-- An odd integer avoided by all prime-plus-power representations from A. -/
def avoided (A : Set ℕ) (n : ℕ) : Prop :=
  Odd n ∧ ¬ ∃ k ∈ A, ∃ p : ℕ, p.Prime ∧ n = 2^k+p

/-- A ray includes its first term. The approximation below requires positive steps. -/
def ray (a d n : ℕ) : Prop := ∃ j, n = a+d*j

/-- The avoided set and a finite union of rays can be made equal by adding
density-zero sets independently to the two sides. -/
def approximable (A : Set ℕ) : Prop :=
  ∃ (t : ℕ) (a b : Fin t → ℕ) (S W : Set ℕ), (∀ i, 0 < b i) ∧ sparse S ∧ sparse W ∧
    ∀ n, avoided A n ∨ n ∈ S ↔ (∃ i, ray (a i) (b i) n) ∨ n ∈ W

/-- Downward transitions at step d, counting only starts in (X/2,2X]. -/
noncomputable def downward (d X : ℕ) (A : Set ℕ) : Finset ℕ :=
  (Ioc (X/2) (2*X)).filter fun n => avoided A n ∧ ¬ avoided A (n+d)

/-- No density-existence hypothesis on the allowed exponent set. -/
theorem dichotomy (A : Set ℕ) : approximable A ↔ sparse A := by
  exact Escape.exponentDichotomy A

/-- The density fraction is measured among positive exponents below floor(log₂ X).
Both it and the exponent set may vary with X. For even d both endpoints are odd, so the transition records an actual change in representability.
For odd d the second endpoint is even, hence automatically not avoided; this case has no representability content. -/
theorem uniform_downward_linear (d : ℕ) (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      ∀ A : Set ℕ, ∀ η : ℝ, 0 ≤ η →
        η * Nat.log 2 X ≤ ((Ico 1 (Nat.log 2 X)).filter (· ∈ A)).card →
        c * η * X ≤ ((downward d X A).card : ℝ) := by
  exact Escape.oscillationLinear d hd

end ExponentThreshold

#print axioms ExponentThreshold.dichotomy
#print axioms ExponentThreshold.uniform_downward_linear
