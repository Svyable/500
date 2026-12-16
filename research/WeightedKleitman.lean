import Mathlib

/-!
# A uniform lower-bound mechanism at ground size 4m+1

The construction is Chi–Kupavskii–Sokolov–Wang, arXiv:2612.09792,
Equation (1.2), specialized to s=4 and c=1. Svyable/500 #173 uses it at m=4.
This module formalizes its admissibility and a closed-form margin identity.
The no-four lemma is semantic; the tail identity is its numerical margin over
the baseline that ignores the two distinguished points. Neither asserts an
upper bound for arbitrary four-matching-free families.
-/

open Finset BigOperators

namespace WeightedKleitman

/-- More general than the two-special-point case: no four disjoint sets
can each meet the weight threshold when their total budget is too low. -/
theorem noFour_of_weight {α : Type*} [DecidableEq α] (U : Finset α)
    (w : α → ℕ) (m : ℕ) (A : Fin 4 → Finset α)
    (hsub : ∀ i, A i ⊆ U)
    (hpair : (↑(univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint A)
    (hlarge : ∀ i, m ≤ ∑ x ∈ A i, w x)
    (hbudget : (∑ x ∈ U, w x) < 4 * m) : False := by
  have hU : univ.biUnion A ⊆ U := by
    intro x hx
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
    exact hsub i hi
  have hmono := sum_le_sum_of_subset hU (f := w)
  rw [sum_biUnion hpair] at hmono
  have hlow : (∑ _i : Fin 4, m) ≤ ∑ i : Fin 4, ∑ x ∈ A i, w x :=
    sum_le_sum fun i _ => hlarge i
  simp at hlow
  omega

/-- The concrete two-special-point construction passes the matching constraint
on any ground set of size 4m+1. -/
theorem twoPoint_noFour {α : Type*} [DecidableEq α] (U B : Finset α)
    (m : ℕ) (hU : U.card = 4*m+1) (hB : B.card ≤ 2)
    (A : Fin 4 → Finset α) (hsub : ∀ i, A i ⊆ U)
    (hpair : (↑(univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint A)
    (hlarge : ∀ i, m+1 ≤ (A i).card + (A i ∩ B).card) : False := by
  let w : α → ℕ := fun x => 1 + if x ∈ B then 1 else 0
  have hw (S : Finset α) : (∑ x ∈ S, w x) = S.card + (S ∩ B).card := by
    simp only [w, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
    congr 1
    rw [← card_filter]
    congr 1
  apply noFour_of_weight U w (m+1) A hsub hpair
  · intro i
    rw [hw]
    exact hlarge i
  · rw [hw U, hU]
    have h := (card_le_card (inter_subset_right : U ∩ B ⊆ B)).trans hB
    omega

noncomputable def tail (n j : ℕ) : ℕ := ∑ i ∈ Ico j (n + 1), n.choose i

theorem tail_step {n j : ℕ} (hj : j ≤ n) :
    tail n j = n.choose j + tail n (j + 1) := by
  unfold tail
  exact sum_eq_sum_Ico_succ_bot (f := fun i => n.choose i) (a := j) (b := n + 1) (by omega)

theorem choose_cancel (k : ℕ) :
    (4*k+11).choose (k+3) = 3 * (4*k+11).choose (k+2) := by
  have h := Nat.choose_succ_right_eq (4*k+11) (k+2)
  rw [show 4*k+11-(k+2) = 3*(k+3) by omega, ← mul_assoc, show k+2+1 = k+3 by omega, mul_comm ((4*k+11).choose (k+2)) 3] at h
  exact (Nat.mul_right_cancel (m := k+3) (by omega) h)

/-- For m=k+3, put n=4m−1. Count the ways to take neither,
one, or both distinguished points. The two binomial layers are
exactly the excess over four copies of the tail starting at m. -/
theorem twoPoint_margin (k : ℕ) :
    let n := 4*k+11
    tail n (k+4) + 2 * tail n (k+2) + tail n k =
      4 * tail n (k+3) + n.choose (k+1) + n.choose k := by
  dsimp
  have h0 := tail_step (n := 4*k+11) (j := k) (by omega)
  have h1 := tail_step (n := 4*k+11) (j := k+1) (by omega)
  have h2 := tail_step (n := 4*k+11) (j := k+2) (by omega)
  have h3 := tail_step (n := 4*k+11) (j := k+3) (by omega)
  have hc := choose_cancel k
  rw [show k + 1 + 1 = k+2 by omega] at h1
  rw [show k + 2 + 1 = k+3 by omega] at h2
  rw [show k + 3 + 1 = k+4 by omega] at h3
  omega

/-- At ground size `4m+1` with `m=k+3`, putting the two extra weight
units on distinct points strictly beats putting both on a single point.
This is a comparison of tail counts, not an unrestricted upper bound. -/
theorem twoPoint_beats_oneTriple (k : ℕ) :
    let n := 4*k+11
    tail n (k+4) + tail n (k+3) + tail n (k+1) + tail n k <
      tail n (k+4) + 2 * tail n (k+2) + tail n k := by
  dsimp
  have h1 := tail_step (n := 4*k+11) (j := k+1) (by omega)
  have h2 := tail_step (n := 4*k+11) (j := k+2) (by omega)
  rw [show k+1+1=k+2 by omega] at h1
  rw [show k+2+1=k+3 by omega] at h2
  have hstrict : (4*k+11).choose (k+1) < (4*k+11).choose (k+2) := by
    by_contra! hle
    have hpos : 0 < (4*k+11).choose (k+1) := Nat.choose_pos (by omega)
    have h := Nat.choose_succ_right_eq (4*k+11) (k+1)
    have ha : (k+1)+1 = k+2 := by omega
    rw [ha] at h
    have hm := Nat.mul_le_mul_left (k+2) hle
    have ht := Nat.mul_lt_mul_of_pos_right (show k+2 < 4*k+11-(k+1) by omega) hpos
    have he : (k+2) * (4*k+11).choose (k+2) =
        (4*k+11-(k+1)) * (4*k+11).choose (k+1) := by
      simpa only [Nat.mul_comm] using h
    rw [he] at hm
    exact (not_lt_of_ge hm) ht
  omega

#print axioms WeightedKleitman.twoPoint_beats_oneTriple
#print axioms WeightedKleitman.noFour_of_weight
#print axioms WeightedKleitman.twoPoint_noFour
#print axioms WeightedKleitman.twoPoint_margin

end WeightedKleitman
