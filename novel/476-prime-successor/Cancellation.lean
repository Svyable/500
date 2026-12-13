import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Signed completion scores may have zero total but still certify several moves.
The lemmas below do not depend on any particular game or notion of completion. -/

namespace PrimeRota.Cancellation

open Finset
open scoped BigOperators

variable {I K : Type*} [Fintype I] [AddCommGroup K]

/-- A nonzero score family with zero total retains a nonzero option
after any one option is forbidden. -/
theorem exists_nonzero_avoiding (w : I → K) (hsum : ∑ i, w i = 0)
    (hne : ∃ i, w i ≠ 0) (ban : I) :
    ∃ i, i ≠ ban ∧ w i ≠ 0 := by
  classical
  by_contra! all
  have z : w ban = 0 := by
    have eq : ∑ i, w i = w ban :=
      Finset.sum_eq_single ban (fun i _ hi => all i hi) (fun h => (h (mem_univ ban)).elim)
    exact eq.symm.trans hsum
  obtain ⟨i, hi⟩ := hne
  by_cases e : i = ban
  · exact hi (e ▸ z)
  · exact hi (all i e)

/-- If one slice has nonzero score sum and the total is zero, there are
nonzero options both inside and outside that slice. -/
theorem exists_nonzero_on_both_sides (w : I → K) (s : Finset I)
    (hsum : ∑ i, w i = 0) (hs : ∑ i ∈ s, w i ≠ 0) :
    (∃ i ∈ s, w i ≠ 0) ∧ (∃ i ∉ s, w i ≠ 0) := by
  classical
  refine ⟨Finset.exists_ne_zero_of_sum_ne_zero hs, ?_⟩
  have ec : ∑ i ∈ univ \ s, w i ≠ 0 := by
    intro h
    apply hs
    have eq := Finset.sum_sdiff (f := w) (subset_univ s)
    rwa [h, zero_add, hsum] at eq
  obtain ⟨i, hi, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero ec
  exact ⟨i, (mem_sdiff.mp hi).2, hn⟩

/-- Distinct viable moves are witnessed directly, not just by a nonzero total. -/
theorem exists_two_nonzero (w : I → K) (hsum : ∑ i, w i = 0)
    (hne : ∃ i, w i ≠ 0) :
    ∃ i j, i ≠ j ∧ w i ≠ 0 ∧ w j ≠ 0 := by
  obtain ⟨j, hj⟩ := hne
  obtain ⟨i, nei, hi⟩ := exists_nonzero_avoiding w hsum ⟨j, hj⟩ j
  exact ⟨i, j, nei, hi, hj⟩

omit [Fintype I] in
/-- A nonzero option in a zero-total slice has another nonzero option in that slice. -/
theorem exists_second_in_slice (w : I → K) (s : Finset I) (hs : ∑ i ∈ s, w i = 0)
    {a : I} (ha : a ∈ s) (hwa : w a ≠ 0) :
    ∃ b ∈ s, b ≠ a ∧ w b ≠ 0 := by
  classical
  by_contra! all
  have eq : ∑ i ∈ s, w i = w a :=
    Finset.sum_eq_single_of_mem a ha all
  exact hwa (eq.symm.trans hs)

/-- If scores cancel in every slice and some slice distinguishes any two
options, two nonzero options force four pairwise distinct nonzero options. -/
theorem exists_four_of_zero_slices {J L : Type*} (f : J → I → L)
    (w : I → K)
    (hsep : ∀ i j, i ≠ j → ∃ x, f x i ≠ f x j)
    (hs : ∀ x : J, ∀ y : L, ∀ s : Finset I,
      (∀ i, i ∈ s ↔ f x i = y) → ∑ i ∈ s, w i = 0)
    {a c : I} (ac : a ≠ c) (wa : w a ≠ 0) (wc : w c ≠ 0) :
    ∃ a b c d : I, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      w a ≠ 0 ∧ w b ≠ 0 ∧ w c ≠ 0 ∧ w d ≠ 0 := by
  classical
  obtain ⟨x, hx⟩ := hsep a c ac
  let s := univ.filter fun i : I => f x i = f x a
  let t := univ.filter fun i : I => f x i = f x c
  have ms (i : I) : i ∈ s ↔ f x i = f x a := by simp [s]
  have mt (i : I) : i ∈ t ↔ f x i = f x c := by simp [t]
  obtain ⟨b, mb, ba, wb⟩ := exists_second_in_slice w s (hs x (f x a) s ms)
    ((ms a).mpr rfl) wa
  obtain ⟨d, md, dc, wd⟩ := exists_second_in_slice w t (hs x (f x c) t mt)
    ((mt c).mpr rfl) wc
  have disj {i j : I} (im : i ∈ s) (jm : j ∈ t) : i ≠ j := by
    intro e
    subst j
    exact hx (((ms i).mp im).symm.trans ((mt i).mp jm))
  exact ⟨a, b, c, d, ba.symm, ac, disj ((ms a).mpr rfl) md, disj mb ((mt c).mpr rfl),
    disj mb md, dc.symm, wa, wb, wc, wd⟩

end PrimeRota.Cancellation

#print axioms PrimeRota.Cancellation.exists_nonzero_avoiding
#print axioms PrimeRota.Cancellation.exists_nonzero_on_both_sides
#print axioms PrimeRota.Cancellation.exists_two_nonzero

#print axioms PrimeRota.Cancellation.exists_second_in_slice
#print axioms PrimeRota.Cancellation.exists_four_of_zero_slices
