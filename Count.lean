module

public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
/-! Counting permutations that allow a local alternative on every set of more than k slots. -/

namespace Branching
open Finset Equiv

/-- Product of the successive branching factors ⌈t/k⌉, starting with t = 1. -/
def quota (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n / k + 1) * quota k n

section
variable {I : Type} [DecidableEq I]

/-- Fix a reference permutation. If slot i can never take the reference label of any
slot in U, an alternative supported on U together with i must fix i. -/
lemma forced {r t : Perm I} {i : I} {U : Finset I}
    (avoid : ∀ j ∈ U, r j ≠ t i)
    (fix : ∀ j ∉ insert i U, t j = r j) : t i = r i := by
  let j := r.symm (t i)
  have hj : r j = t i := r.apply_symm_apply _
  have eq : j = i := by
    by_contra ne
    have nj : j ∉ U := fun h => avoid j h hj
    exact ne (t.injective ((fix j (by simp [ne, nj])).trans hj))
  exact hj.symm.trans (congrArg r eq)

/-- If no slot displays more than d labels, at most k d slots are available.
Only the alternatives to one reference permutation are needed in this step. -/
lemma degree_bound (S : Finset (Perm I)) (r : Perm I) (hr : r ∈ S)
    (d k : ℕ) (V : Finset I)
    (deg : ∀ i ∈ V, (S.image (fun t => t i)).card ≤ d)
    (exchange : ∀ U ⊆ V, k < U.card → ∃ t ∈ S, t ≠ r ∧ ∀ j ∉ U, t j = r j) :
    V.card ≤ d * k := by
  induction k generalizing V with
  | zero =>
    by_contra bad
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < V.card by omega)
    obtain ⟨t, _, ne, fix⟩ := exchange {i} (singleton_subset_iff.mpr hi) (by simp)
    apply ne
    apply Equiv.ext
    intro j
    by_cases ji : j = i
    · subst j
      exact forced (U := ∅) (by simp) fix
    · exact fix j (by simp [ji])
  | succ k ih =>
    by_cases nv : V.Nonempty
    · obtain ⟨i, hi⟩ := nv
      let L := S.image (fun t => t i)
      let T := V.filter (fun j => r j ∉ L)
      have it : i ∉ T := fun h =>
        (mem_filter.mp h).2 (mem_image_of_mem (fun t => t i) hr)
      have sub : T ⊆ V := filter_subset _ _
      have small : T.card ≤ d * k := by
        apply ih T (fun j hj => deg j (sub hj))
        intro U hu ku
        have ni : i ∉ U := fun h => it (hu h)
        obtain ⟨t, ht, ne, fix⟩ := exchange (insert i U)
          (insert_subset hi (hu.trans sub)) (by rw [card_insert_of_notMem ni]; omega)
        refine ⟨t, ht, ne, ?_⟩
        intro j nj
        by_cases ji : j = i
        · subst j
          apply forced _ fix
          intro x hx he
          exact (mem_filter.mp (hu hx)).2
            (he.symm ▸ (show t i ∈ L from mem_image_of_mem _ ht))
        · exact fix j (by simp [ji, nj])
      have large : (V.filter fun j => r j ∈ L).card ≤ L.card :=
        card_le_card_of_injOn r (fun _ h => (mem_filter.mp h).2) r.injective.injOn
      have partition : (V.filter fun j => r j ∈ L).card + T.card = V.card :=
        card_filter_add_card_filter_not (s := V) (fun j => r j ∈ L)
      rw [Nat.mul_succ, Nat.add_comm, ← partition]
      exact Nat.add_le_add (large.trans (deg i hi)) small
    · rw [not_nonempty_iff_eq_empty.mp nv, card_empty]
      exact Nat.zero_le _

/-- After any labels have been fixed, recurse on the remaining slots V.
Each nonempty fiber inherits the local alternatives on V without the chosen slot. -/
theorem count_on {k : ℕ} (m : ℕ) (V : Finset I) (size : V.card = m)
    (S : Finset (Perm I)) (ne : S.Nonempty)
    (exchange : ∀ r ∈ S, ∀ U ⊆ V, k < U.card → ∃ t ∈ S, t ≠ r ∧ ∀ j ∉ U, t j = r j) :
    quota k m ≤ S.card := by
  induction m generalizing V S with
  | zero => exact card_pos.mpr ne
  | succ m ih =>
    have wide : ∃ i ∈ V, m / k + 1 ≤ (S.image fun t => t i).card := by
      by_contra! bad
      obtain ⟨r, hr⟩ := ne
      have le := degree_bound S r hr (m/k) k V
        (fun i hi => Nat.le_of_lt_succ (bad i hi)) (exchange r hr)
      exact Nat.not_succ_le_self m (size.ge.trans (le.trans (Nat.div_mul_le_self m k)))
    obtain ⟨i, hi, big⟩ := wide
    let L := S.image fun t => t i
    have count_fiber (x : I) (hx : x ∈ L) :
        quota k m ≤ (S.filter (fun t => t i = x)).card := by
      apply ih (V.erase i) (by rw [card_erase_of_mem hi, size]; rfl)
      · obtain ⟨r, hr, he⟩ := mem_image.mp hx
        exact ⟨r, mem_filter.mpr ⟨hr, he⟩⟩
      intro r hr U hu ku
      obtain ⟨hs, he⟩ := mem_filter.mp hr
      obtain ⟨t, ht, neq, fix⟩ := exchange r hs U (hu.trans (erase_subset _ _)) ku
      have ni : i ∉ U := fun hu' => (mem_erase.mp (hu hu')).1 rfl
      exact ⟨t, mem_filter.mpr ⟨ht, (fix i ni).trans he⟩, neq, fix⟩
    calc
      quota k (m+1) = (m / k + 1) * quota k m := rfl
      _ ≤ L.card * quota k m := Nat.mul_le_mul_right _ big
      _ = ∑ _x ∈ L, quota k m := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ L, (S.filter fun t => t i = x).card := sum_le_sum count_fiber
      _ = S.card := (card_eq_sum_card_fiberwise (f := fun t : Perm I => t i)
        (fun _ h => mem_image_of_mem _ h)).symm
end

theorem count {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} (_hk : 0 < k)
    (S : Finset (Perm I)) (ne : S.Nonempty)
    (exchange : ∀ r ∈ S, ∀ U : Finset I, k < U.card →
      ∃ t ∈ S, t ≠ r ∧ ∀ j ∉ U, t j = r j) : quota k (Fintype.card I) ≤ S.card := by
  exact count_on _ univ card_univ S ne (fun r hr U _ => exchange r hr U)

end Branching

