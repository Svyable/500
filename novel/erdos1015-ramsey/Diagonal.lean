import FourGap
import StrongGap
import Moon
import Compare

/-!
# When does the diagonal Ramsey number suffice?

The mixed packing formula starts at the diagonal Ramsey number exactly
for triangles. At higher orders, blowing up one vertex of the critical
colouring forces additional failures even after the first tile is forced.
-/

open SimpleGraph Finset

namespace Erdos1015

/-- For the two orders beginning at D, exactly one tile is guaranteed. -/
theorem first_tile {t n : ℕ} (ht : 3 ≤ t) (lo : classicalRamsey t t ≤ n)
    (hi : n ≤ classicalRamsey t t + 1) : f t n = n - t := by
  have hg := ramsey_gap ht
  let r := classicalRamsey t t - 2
  have criticalGraph := critical t t (by omega) (by omega)
  rw [show classicalRamsey t t - 1 = r + 1 by unfold r; omega] at criticalGraph
  obtain ⟨H,hr,hb⟩ := criticalGraph
  have hl := clone_bound (n := n) hr hb
  rw [show (n-r)/2 = 1 by unfold r; omega, one_mul] at hl
  refine le_antisymm (Nat.sInf_le (s := {b | CanLeave t n b}) ?_) (by omega)
  intro G
  obtain ⟨K,hK⟩ : ∃ K, G.IsNClique t K ∨ Gᶜ.IsNClique t K := by
    rcases ramsey G univ t t (by rwa [card_fin]) with ⟨K,_,h⟩ | ⟨K,_,h⟩
    · exact ⟨K,Or.inl h⟩
    exact ⟨K,Or.inr h⟩
  exact ⟨{K},by simp,by simpa using hK,by simp [hK.elim (·.card_eq) (·.card_eq)]⟩

theorem onset_four : classicalRamsey 4 4 + 4 ≤ onset 4 :=
  onset_twins (j := 2) (by decide) (by have := ramsey_four_gap; omega)

theorem onset_past_diagonal {t : ℕ} (ht : 4 ≤ t) : classicalRamsey t t + 2 ≤ onset t := by
  by_cases h : t = 4
  · subst t
    have := onset_four
    omega
  have := ramsey_strong_gap (by omega : 5 ≤ t)
  exact onset_twins (j := 1) (by omega) (by omega)

/-- Complete classification among clique orders at least three. -/
theorem onset_eq_diagonal_iff {t : ℕ} (ht : 3 ≤ t) :
    onset t = classicalRamsey t t ↔ t = 3 := by
  constructor
  · intro h
    by_contra hn
    have := onset_past_diagonal (by omega : 4 ≤ t)
    omega
  rintro rfl
  exact onset_three.trans ramsey_three_three.symm

/-- With at least four vertices in each tile the exact formula already
fails at D+1. -/
theorem second_failure {t n : ℕ} (ht : 4 ≤ t) (lo : classicalRamsey t t < n)
    (hi : n ≤ classicalRamsey t t + 1) : erdos_1015.answer t n < f t n := by
  have gap : classicalRamsey t (t-1) + (2*t-2) ≤ classicalRamsey t t := by
    by_cases h : t = 4
    · subst t
      change classicalRamsey 4 3 + 6 ≤ classicalRamsey 4 4
      have := ramsey_four_gap
      omega
    exact ramsey_strong_gap (by omega)
  rw [first_tile (by omega) lo.le hi]
  unfold erdos_1015.answer
  have := ramsey_pos t (t-1) (by omega) (by omega)
  have hmod := Nat.mod_lt (n - (classicalRamsey t (t-1) - 1)) (by omega : 0 < t)
  omega

end Erdos1015

namespace FCReference.Erdos1015

theorem diagonal_iff {t : ℕ} (ht : 3 ≤ t) :
    sInf {n | ∀ m ≥ n, f t m = erdos_1015.answer t m} = SimpleGraph.classicalRamsey t t ↔ t = 3 :=
  _root_.Erdos1015.onset_eq_diagonal_iff ht

theorem triangle_value (n : ℕ) : f 3 n = if n < 6 then n else 2 + (n-2)%3 :=
  _root_.Erdos1015.triangle_all n

end FCReference.Erdos1015

#print axioms Erdos1015.first_tile
#print axioms Erdos1015.onset_four
#print axioms Erdos1015.onset_past_diagonal
#print axioms Erdos1015.onset_eq_diagonal_iff
#print axioms Erdos1015.second_failure
#print axioms FCReference.Erdos1015.diagonal_iff
#print axioms FCReference.Erdos1015.triangle_value
