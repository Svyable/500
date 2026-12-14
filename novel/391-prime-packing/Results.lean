import Boundary
import Consequences
import Crest

namespace PrimePatterns.Crest
open Finset hiding pi
open Selection
open Window (pi Subadditive)
open Intervals (Legal cap)

theorem surplus : 7677 ≤ H.card - pi 3998105 := by
  rw [size]
  have := pi_le
  omega

theorem loss (k : ℕ) :
    ∃ A : Finset ℕ, A.card = k ∧ Admissible A ∧
      ∀ B ⊆ A, Legal cap B → k / 290694 * 7677 ≤ A.card - B.card := by
  simpa only [size] using Gain.legal_barrier admissible inside surplus (by decide) k

theorem one_shift {x : ℕ} (hm : (misses H x).card ≤ 7649) :
    pi x + pi 3998105 + 28 ≤ pi (x+3998105) := by
  have h := charged inside x
  rw [size] at h
  have := pi_le
  omega

theorem recurrent {e : ℕ → ℕ} (growth : ∀ b, ∃ L, ∀ k ≥ L, b ≤ e k)
    (test : Test38 e) : RecurrentExcess :=
  recurrent_of_rate admissible inside size pi_le growth test

theorem incompatible {e : ℕ → ℕ} (growth : ∀ b, ∃ L, ∀ k ≥ L, b ≤ e k)
    (test : Test38 e) : ¬ Subadditive :=
  (recurrent growth test).incompatible

theorem dichotomy (e : ℕ → ℕ) (growth : ∀ b, ∃ L, ∀ k ≥ L, b ≤ e k) :
    RecurrentExcess ∨ ∃ d L : ℕ, ∀ k ≥ L, ∃ A : Finset ℕ,
      Fits e k A ∧ ∀ x : ℕ, d*k+k < d * (38 * (misses A x).card) := by
  by_cases h : Test38 e
  · exact .inl (recurrent growth h)
  · unfold Test38 at h
    push Not at h
    exact .inr h

/-- Below the critical fraction every legal thinning eventually costs more.
At the same rate, approximate prime hits would force recurring violations. -/
theorem frontier (e : ℕ → ℕ) (growth : ∀ b, ∃ L, ∀ k ≥ L, b ≤ e k) :
    ∃ U : ℕ → Finset ℕ, (∃ K, ∀ k ≥ K, Fits e k (U k)) ∧
      (PrimeRate U 1 38 → RecurrentExcess) ∧
      (PrimeRate U 1 39 → ExcessAt 3998105 224) ∧
      ∀ a b : ℕ, a*290694 < b*7677 →
        (PrimeRate U a b → ExcessAt 3998105 1) ∧
        ∃ K, ∀ k ≥ K, ∀ B ⊆ U k, Legal cap B → a*k < b*(k-B.card) :=
  finite_rates admissible inside size pi_le e growth

theorem one_sequence_dichotomy (e : ℕ → ℕ) (growth : ∀ b, ∃ L, ∀ k ≥ L, b ≤ e k) :
    ∃ U : ℕ → Finset ℕ, (∃ K, ∀ k ≥ K, Fits e k (U k)) ∧
      (RecurrentExcess ∨ ∃ d L : ℕ, ∀ k ≥ L, ∀ x : ℕ,
        d*k+k < d * (38 * (misses (U k) x).card)) := by
  obtain ⟨U,hu,h,_⟩ := frontier e growth
  refine ⟨U,hu,?_⟩
  by_cases hh : PrimeRate U 1 38
  · exact .inl (h hh)
  · simp only [PrimeRate,Nat.one_mul] at hh
    push Not at hh
    exact .inr hh

end PrimePatterns.Crest
