module
public import Mathlib
@[expose] public section
/-! # Finite modular tests under a shared information budget
Motivated by the nilpotent-shift finite approximants in OpenAI,
Synthetic arithmetic cohomology II (Dec 25, 2026).
The statements below concern ordinary natural-number residues, not synthetic objects.
-/
namespace GhostTests

/-- Highest queried exponent; an empty schedule observes no digits. -/
def precision : List ℕ → ℕ
  | [] => 0
  | k::ks => max k (precision ks)

theorem precision_le_sum (ks : List ℕ) : precision ks ≤ ks.sum := by
  induction ks with
  | nil => simp [precision]
  | cons k ks ih =>
    simp only [precision,List.sum_cons]
    omega

/-- A deeper residue determines every shallower residue in the same radix. -/
theorem residue_of_le {a u v x y : ℕ} (h : u ≤ v)
    (he : x % a^v = y % a^v) : x % a^u = y % a^u := by
  have hd : a^u ∣ a^v := pow_dvd_pow a h
  have h' := congrArg (fun z : ℕ => z % a^u) he
  simpa only [Nat.mod_mod_of_dvd _ hd] using h'

/-- A joint schedule of radix tests is exactly its deepest clipped reading. -/
theorem tests_iff (a N : ℕ) (ks : List ℕ) (x y : ℕ) :
    (∀ k ∈ ks, x % a^(min N k) = y % a^(min N k)) ↔
      x % a^(min N (precision ks)) = y % a^(min N (precision ks)) := by
  induction ks with
  | nil => simp [precision, Nat.mod_one]
  | cons k ks ih =>
    constructor
    · intro h
      have hk := h k (by simp)
      have ht := ih.mp (fun j hj => h j (by simp [hj]))
      rcases le_total k (precision ks) with hle | hle
      · simpa [precision,max_eq_right hle] using ht
      · simpa [precision,max_eq_left hle] using hk
    · intro h j hj
      simp only [List.mem_cons] at hj
      rcases hj with rfl|hj
      · exact residue_of_le (min_le_min_left N (le_max_left _ _)) h
      · apply ih.mpr _ j hj
        exact residue_of_le (min_le_min_left N (le_max_right _ _)) h

/-- Paid digit budgets limit the total distinguishable precision, including overlapping probes. -/
theorem budget_upper {ks : List ℕ} {B N : ℕ} (h : ks.sum ≤ B) :
    min N (precision ks) ≤ min N B :=
  min_le_min_left N ((precision_le_sum ks).trans h)

/-- One deepest test attains the upper bound for every finite budget. -/
theorem budget_attained (B N : ℕ) :
    ∃ ks : List ℕ, ks.sum ≤ B ∧ min N (precision ks) = min N B := by
  exact ⟨[B],by simp,by simp [precision]⟩

/-- If the maximum test depth is too small, two distinct full residues are indistinguishable. -/
theorem insufficient_test_witness {a N : ℕ} (ha : 1 < a) (ks : List ℕ)
    (h : precision ks < N) :
    ∃ x y : ℕ, (∀ k ∈ ks, x % a^(min N k) = y % a^(min N k)) ∧
      x % a^N ≠ y % a^N := by
  refine ⟨0,a^(precision ks),?_,?_⟩
  · apply (tests_iff a N ks _ _).mpr
    rw [min_eq_right h.le]
    simp
  · rw [Nat.zero_mod,Nat.mod_eq_of_lt (Nat.pow_lt_pow_right ha h)]
    exact (Nat.ne_of_gt (pow_pos (by omega : 0 < a) _)).symm

/-- Exact full distinguishability threshold. -/
theorem full_test_iff {a N : ℕ} (ha : 1 < a) (ks : List ℕ) :
    (∀ x y : ℕ, (∀ k ∈ ks, x % a^(min N k) = y % a^(min N k)) →
       x % a^N = y % a^N) ↔ N ≤ precision ks := by
  constructor
  · intro h
    by_contra! hlt
    obtain ⟨x,y,hobs,hne⟩ := insufficient_test_witness ha ks hlt
    exact hne (h x y hobs)
  · intro h x y hobs
    simpa [min_eq_left h] using (tests_iff a N ks x y).mp hobs

/-- Under the finite budget, distinguishability of all full residues is possible iff
the budget is at least their depth. -/
theorem full_budget_iff {a N B : ℕ} (ha : 1 < a) :
    (∃ ks : List ℕ, ks.sum ≤ B ∧
       ∀ x y : ℕ, (∀ k ∈ ks, x % a^(min N k) = y % a^(min N k)) →
       x % a^N = y % a^N) ↔ N ≤ B := by
  constructor
  · rintro ⟨ks,hbudget,hs⟩
    exact ((full_test_iff ha ks).mp hs).trans ((precision_le_sum ks).trans hbudget)
  · intro h
    refine ⟨[N],by simpa,?_⟩
    exact (full_test_iff ha [N]).mpr (by simp [precision])

end GhostTests

#print axioms GhostTests.precision_le_sum
#print axioms GhostTests.residue_of_le
#print axioms GhostTests.tests_iff
#print axioms GhostTests.budget_upper
#print axioms GhostTests.budget_attained
#print axioms GhostTests.insufficient_test_witness
#print axioms GhostTests.full_test_iff
#print axioms GhostTests.full_budget_iff
