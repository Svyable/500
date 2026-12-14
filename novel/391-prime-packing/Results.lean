import Consequences
import Crest

namespace PrimePatterns.Crest
open Finset hiding pi
open Selection
open Window (pi Subadditive)
open Intervals (Legal cap)

theorem surplus : 3262 ≤ H.card - pi 1665015 := by
  rw [size]
  have := pi_le
  omega

theorem loss (k : ℕ) :
    ∃ A : Finset ℕ, A.card = k ∧ Admissible A ∧
      ∀ B ⊆ A, Legal cap B → k / 128933 * 3262 ≤ A.card - B.card := by
  simpa only [size] using Gain.legal_barrier admissible inside surplus (by decide) k

theorem one_shift {x : ℕ} (hm : (misses H x).card ≤ 3223) :
    pi x + pi 1665015 + 39 ≤ pi (x+1665015) := by
  have h := charged inside x
  rw [size] at h
  have := pi_le
  omega

theorem recurrent {e : ℕ → ℕ} (growth : ∀ b, ∃ L, ∀ k ≥ L, b ≤ e k)
    (test : Test40 e) : RecurrentExcess :=
  recurrent_of_rate admissible inside size pi_le growth test

theorem incompatible {e : ℕ → ℕ} (growth : ∀ b, ∃ L, ∀ k ≥ L, b ≤ e k)
    (test : Test40 e) : ¬ Subadditive :=
  (recurrent growth test).incompatible

theorem dichotomy (e : ℕ → ℕ) (growth : ∀ b, ∃ L, ∀ k ≥ L, b ≤ e k) :
    RecurrentExcess ∨ ∃ d L : ℕ, ∀ k ≥ L, ∃ A : Finset ℕ,
      Fits e k A ∧ ∀ x : ℕ, d*k+k < d * (40 * (misses A x).card) := by
  by_cases h : Test40 e
  · exact .inl (recurrent growth h)
  · unfold Test40 at h
    push Not at h
    exact .inr h

end PrimePatterns.Crest
