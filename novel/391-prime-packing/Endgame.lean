import Rich
import Summit

namespace PrimePatterns.Summit
open Finset hiding pi
open Selection
open Window (pi Subadditive beats)
open Intervals (Legal cap)

theorem certificate : Certificate H := ⟨admissible, size, inside, pi_le⟩

theorem surplus : 1018 ≤ H.card - pi 515619 := by
  rw [size]
  have := pi_le
  omega

theorem loss (k : ℕ) :
    ∃ A : Finset ℕ, A.card = k ∧ Admissible A ∧
      ∀ B ⊆ A, Legal cap B → k / 43725 * 1018 ≤ A.card - B.card := by
  simpa only [size] using Gain.legal_barrier admissible inside surplus (by decide) k

theorem one_shift {x : ℕ} (hm : (misses H x).card ≤ 1017) : beats x 515619 := by
  have h := charged inside x
  rw [size] at h
  have := pi_le
  unfold beats
  omega

theorem square_tradeoff : Tradeoff := tradeoff certificate

theorem test43_of_square (h : ∀ L : ℕ, ∃ k ≥ L, ∀ A : Finset ℕ, A.card = k → Admissible A →
    (∀ a ∈ A, 1 ≤ a ∧ a ≤ k*k) → ∃ x, 43 * (misses A x).card ≤ k) : Test43 := by
  intro L
  obtain ⟨k,hk,ht⟩ := h L
  exact ⟨k,hk,fun A hc ha hi => ht A hc ha (fun a ham =>
    ⟨(hi a ham).1,(hi a ham).2.trans (min_le_left _ _)⟩)⟩

theorem repeated_of_test43 (ht : Test43) : Repeated := repeated square_tradeoff ht

/-- Either one fixed width beats the cap by two on arbitrarily many
disjoint windows beyond any cutoff, or every sufficiently large size
has an admissible obstruction inside the restricted box. -/
theorem dichotomy : Repeated ∨
    ∃ K, ∀ k ≥ K, ∃ A : Finset ℕ, A.card = k ∧ Admissible A ∧
      (∀ a ∈ A, 1 ≤ a ∧ a ≤ short k) ∧ ∀ x, k < 43 * (misses A x).card := by
  by_cases h : Test43
  · exact Or.inl (repeated_of_test43 h)
  · unfold Test43 at h
    push Not at h
    exact Or.inr h

theorem fixed_tolerance (ht : Test43) (N : ℕ) :
    ∃ z ≥ N, pi z + pi 515619 + 2 ≤ pi (z+515619) := by
  obtain ⟨x,S,hs,hh⟩ := repeated_of_test43 ht N 1
  obtain ⟨i,hi⟩ := card_pos.mp hs
  exact ⟨x+startAt N 515619 i, by unfold startAt; omega, hh i hi⟩

theorem incompatible (ht : Test43) : ¬ Subadditive := by
  intro h
  obtain ⟨z,hz,he⟩ := fixed_tolerance ht 2
  have := h z 515619 hz (by decide)
  omega

end PrimePatterns.Summit
