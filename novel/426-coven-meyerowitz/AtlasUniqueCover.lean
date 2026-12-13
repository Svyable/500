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


namespace Atlas426

/-- An exact convolution forces a nonempty tile; no support assumption
on the complement is needed. -/
theorem convolution_nonempty (F : Finset ℤ) (c : ℤ → ℕ)
    (htile : ∀ t : ℤ, (∑ a ∈ F, c (t - a)) = 1) :
    F.Nonempty := by
  by_contra h
  have he : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
  simpa [he] using htile 0

/-- Any natural-valued exact complement is automatically Boolean globally. -/
theorem convolution_boolean (F : Finset ℤ) (c : ℤ → ℕ)
    (htile : ∀ t : ℤ, (∑ a ∈ F, c (t - a)) = 1) :
    ∀ z, c z = 0 ∨ c z = 1 := by
  classical
  obtain ⟨a, ha⟩ := convolution_nonempty F c htile
  intro z
  have hs := Finset.sum_erase_add (s := F) (f := fun b : ℤ => c ((z + a) - b)) ha
  dsimp only at hs
  rw [htile (z + a), add_sub_cancel_right] at hs
  omega

/-- The convolution interface is not a relaxation: its support gives actual
unique signed pairs, with one complement independent of t. -/
theorem convolution_uniqueCover (F : Finset ℤ) (c : ℤ → ℕ)
    (htile : ∀ t : ℤ, (∑ a ∈ F, c (t - a)) = 1) :
    UniqueCover F {z | c z = 1} := by
  classical
  intro t
  have hex : ∃ a ∈ F, c (t - a) ≠ 0 := by
    by_contra! hzero
    have hz : (∑ a ∈ F, c (t - a)) = 0 := Finset.sum_eq_zero hzero
    rw [htile t] at hz
    omega
  obtain ⟨a, ha, hnonzero⟩ := hex
  have ha1 : c (t - a) = 1 :=
    (convolution_boolean F c htile (t - a)).resolve_left hnonzero
  refine ⟨(a, t - a), ⟨ha, ha1, by omega⟩, ?_⟩
  rintro ⟨b, d⟩ ⟨hb, hd, hbd⟩
  change c d = 1 at hd
  change b + d = t at hbd
  have hbd' : d = t - b := by omega
  have hba : b = a := by
    by_contra hne
    have hmem : b ∈ F.erase a := Finset.mem_erase.mpr ⟨hne, hb⟩
    have hs := Finset.sum_erase_add (s := F.erase a) (f := fun x : ℤ => c (t - x)) hmem
    have hsplit := Finset.sum_erase_add (s := F) (f := fun x : ℤ => c (t - x)) ha
    dsimp only at hs hsplit
    rw [htile t, ha1] at hsplit
    rw [← hbd', hd] at hs
    omega
  subst b
  exact Prod.ext rfl hbd'

theorem uniqueCover_iff_convolution (F : Finset ℤ) :
    (∃ C : Set ℤ, UniqueCover F C) ↔
      ∃ c : ℤ → ℕ, ∀ t : ℤ, (∑ a ∈ F, c (t - a)) = 1 := by
  constructor
  · rintro ⟨C, hC⟩
    exact uniqueCover_sum F C hC
  · rintro ⟨c, hc⟩
    exact ⟨{z | c z = 1}, convolution_uniqueCover F c hc⟩

/-- Nonvacuity at every signed singleton. -/
theorem singleton_uniqueCover (a : ℤ) : UniqueCover {a} Set.univ := by
  simpa using (convolution_uniqueCover {a} (fun _ => 1) (by intro t; simp))

/-- The empty set is excluded by the actual tiling premise. -/
theorem empty_not_uniqueCover (C : Set ℤ) : ¬ UniqueCover ∅ C := by
  intro h
  obtain ⟨c, hc⟩ := uniqueCover_sum ∅ C h
  exact (Finset.not_nonempty_empty (convolution_nonempty ∅ c hc))

end Atlas426

#print axioms Atlas426.convolution_nonempty
#print axioms Atlas426.convolution_boolean
#print axioms Atlas426.convolution_uniqueCover
#print axioms Atlas426.uniqueCover_iff_convolution
#print axioms Atlas426.singleton_uniqueCover
#print axioms Atlas426.empty_not_uniqueCover
