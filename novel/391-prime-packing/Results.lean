import Consequences
import Crest

namespace PrimePatterns.Crest
open Finset hiding pi
open Selection
open Window (pi Subadditive)
open Intervals (Legal cap)

theorem surplus : 3550 ≤ H.card - pi 1763395 := by
  rw [size]
  have := pi_le
  omega

theorem loss (k : ℕ) :
    ∃ A : Finset ℕ, A.card = k ∧ Admissible A ∧
      ∀ B ⊆ A, Legal cap B → k / 136054 * 3550 ≤ A.card - B.card := by
  simpa only [size] using Gain.legal_barrier admissible inside surplus (by decide) k

theorem one_shift {x : ℕ} (hm : (misses H x).card ≤ 3488) :
    pi x + pi 1763395 + 62 ≤ pi (x+1763395) := by
  have h := charged inside x
  rw [size] at h
  have := pi_le
  omega

theorem recurrent {e : ℕ → ℕ} (growth : ∀ b, ∃ L, ∀ k ≥ L, b ≤ e k)
    (test : Test39 e) : RecurrentExcess :=
  recurrent_of_rate admissible inside size pi_le growth test

theorem incompatible {e : ℕ → ℕ} (growth : ∀ b, ∃ L, ∀ k ≥ L, b ≤ e k)
    (test : Test39 e) : ¬ Subadditive :=
  (recurrent growth test).incompatible

theorem dichotomy (e : ℕ → ℕ) (growth : ∀ b, ∃ L, ∀ k ≥ L, b ≤ e k) :
    RecurrentExcess ∨ ∃ d L : ℕ, ∀ k ≥ L, ∃ A : Finset ℕ,
      Fits e k A ∧ ∀ x : ℕ, d*k+k < d * (39 * (misses A x).card) := by
  by_cases h : Test39 e
  · exact .inl (recurrent growth h)
  · unfold Test39 at h
    push Not at h
    exact .inr h

end PrimePatterns.Crest
