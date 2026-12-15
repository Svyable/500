import Capacity
import Periods
import Reverse

/-!
# Exact test for a universal complement on each arithmetic progression

A single tile containing the basic digit vectors tests the whole class.
For the complement of an arbitrary tile, testing all progressions of a
fixed stride is equivalent to asking for one explicit period.
-/

namespace Atlas426.Newman

variable {p k : ℕ} {A B : Finset ℤ} {C : Set ℤ} {S : Finset ℕ} {M : ℤ}

/-- The same set tiles with every representative having prescribed levels. -/
def Universal (p : ℕ) (S : Finset ℕ) (C : Set ℤ) : Prop :=
  ∀ B : Finset ℤ, B.card = p ^ S.card → levels p B ⊆ S → Tiles B C

theorem separated_slices (hp : p.Prime) (hc : A.card = p ^ S.card) (ht : Tiles A C)
    (h : Separates p S C M) (r : ℤ) : Universal p S {z | M * z + r ∈ C} := by
  intro B hB hs
  apply tiles_decimate ht (hB.trans hc.symm)
  intro a ha b hb hn
  obtain ⟨j,hj,hlev⟩ := level_in hp hs ha hb hn
  exact h j hj _ hlev

private theorem subset_of_diffs (hp : p.Prime)
    (hd : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ∃ j ∈ S, Level p j (x - y)) :
    levels p B ⊆ S := by
  intro j hj
  obtain ⟨x,hx,y,hy,h⟩ := (mem_levels hp).mp hj
  obtain ⟨hn,he⟩ := (level_iff hp).mp h
  obtain ⟨i,hi,h'⟩ := hd _ hx _ hy (sub_ne_zero.mp hn)
  rwa [← he, ((level_iff hp).mp h').2]

/-- Existence of a single finite test for all complements of this profile. -/
theorem single_test (hp : p.Prime) (S : Finset ℕ) :
    ∃ B : Finset ℤ, B.card = p ^ S.card ∧ levels p B = S ∧
      ∀ C, Tiles B C ↔ Universal p S C := by
  obtain ⟨B,hc,hd,h0,hb⟩ := standard_tile hp S
  have hs := subset_of_diffs hp hd
  refine ⟨B,hc,Finset.eq_of_subset_of_card_le hs (levels_lower hp hc),?_⟩
  intro C
  refine ⟨fun ht => ?_, fun h => h B hc hs⟩
  have h : Separates p S C 1 := by
    intro j hj z hz x hx y hy he
    apply standard_avoid hp hc h0 hb ht j hj x hx y hy
    simpa [he] using hz
  simpa using separated_slices hp hc ht h 0

theorem universal_period (hp : p.Prime) (hne : S.Nonempty)
    (h : Universal p S C) (d : ℤ) :
    (∀ x : ℤ, x + d ∈ C ↔ x ∈ C) ↔ (p : ℤ)^(S.max' hne + 1) ∣ d := by
  obtain ⟨B,hc,hd,h0,hb⟩ := standard_tile hp S
  exact standard_period_iff hp hne hc h0 hb hd (h B hc (subset_of_diffs hp hd)) d

theorem period_of_separates (hp : p.Prime) (hc : A.card = p ^ S.card) (ht : Tiles A C)
    (hne : S.Nonempty) (h : Separates p S C M) :
    ∀ x : ℤ, x + M * (p : ℤ)^(S.max' hne + 1) ∈ C ↔ x ∈ C := by
  intro x
  have hu := separated_slices hp hc ht h x
  have hper := (universal_period hp hne hu _).mpr (dvd_refl _)
  simpa only [Set.mem_ofPred_eq, add_zero, zero_add, mul_zero, add_comm _ x] using hper 0

theorem separates_of_period (hp : p.Prime) (hc : A.card = p ^ k) (ht : Tiles A C)
    (hm : ¬ (p : ℤ) ∣ M) {n : ℕ}
    (h : ∀ x : ℤ, x + M * (p : ℤ)^n ∈ C ↔ x ∈ C) :
    Separates p (levels p A) C M := by
  intro j hj z hz x hx y hy
  obtain ⟨a,ha,b,hb,hl⟩ := (mem_levels hp).mp hj
  exact avoid_of_period hp hc ht hm h (lt_of_period hp hc ht hm h ha hb hl) ha hb hl hz hx hy

/-- For every stride coprime to p, a single period test determines
whether every slice is a universal complement. -/
theorem period_iff_slices (hp : p.Prime) (hc : A.card = p ^ k) (ht : Tiles A C)
    (hne : (levels p A).Nonempty) (hm : ¬ (p : ℤ) ∣ M) :
    (∀ x : ℤ, x + M * (p : ℤ)^((levels p A).max' hne + 1) ∈ C ↔ x ∈ C) ↔
    ∀ r : ℤ, Universal p (levels p A) {z | M * z + r ∈ C} := by
  have hh : A.card = p ^ (levels p A).card := by rw [(newman_iff hp hc).mp ⟨C,ht⟩, hc]
  refine ⟨fun h => separated_slices hp hh ht (separates_of_period hp hc ht hm h), ?_⟩
  intro hs x
  have hper := (universal_period hp hne (hs x) _).mpr (dvd_refl _)
  simpa only [Set.mem_ofPred_eq, add_zero, zero_add, mul_zero, add_comm _ x] using hper 0

end Atlas426.Newman

#print axioms Atlas426.Newman.single_test
#print axioms Atlas426.Newman.universal_period
#print axioms Atlas426.Newman.period_iff_slices
