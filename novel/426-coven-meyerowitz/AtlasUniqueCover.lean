import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Basic

open scoped BigOperators

namespace Atlas426

/-- Literal unique representation by a pair of signed integers. The same
complement works for every integer; no periodicity is assumed. -/
def UniqueCover (F : Finset ℤ) (C : Set ℤ) : Prop :=
  ∀ t : ℤ, ∃! u : ℤ × ℤ, u.1 ∈ F ∧ u.2 ∈ C ∧ u.1 + u.2 = t

/-- Turn unique representations into the natural-valued convolution premise
of the donor, without importing any donor declaration. -/
theorem uniqueCover_sum (F : Finset ℤ) (C : Set ℤ)
    (h : UniqueCover F C) :
    ∃ c : ℤ → ℕ, ∀ t : ℤ, (∑ a ∈ F, c (t - a)) = 1 := by
  classical
  refine ⟨fun z => if z ∈ C then 1 else 0, ?_⟩
  intro t
  obtain ⟨u, hu, huniq⟩ := h t
  rcases hu with ⟨huF, huC, hsum⟩
  have hsub : t - u.1 = u.2 := by omega
  rw [Finset.sum_eq_single u.1]
  · simp [hsub, huC]
  · intro b hb hne
    have hnot : t - b ∉ C := by
      intro hc
      have heq : (b, t - b) = u := huniq _ ⟨hb, hc, by omega⟩
      exact hne (congrArg Prod.fst heq)
    simp [hnot]
  · intro hn
    exact (hn huF).elim

end Atlas426

#print axioms Atlas426.uniqueCover_sum
