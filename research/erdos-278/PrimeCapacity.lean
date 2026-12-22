/-
Copyright 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

open scoped BigOperators

namespace Erdos278.PrimeCapacity

/-- Local replacement does not hurt any eligible subfamily. -/
theorem union_le_of_equal_sizes {ι X : Type*} [DecidableEq X]
    (s : Finset ι) (old separated : ι → Finset X)
    (hsize : ∀ i ∈ s, (old i).card = (separated i).card)
    (hsep : (s : Set ι).PairwiseDisjoint separated) :
    (s.biUnion old).card ≤ (s.biUnion separated).card := by
  calc
    _ ≤ ∑ i ∈ s, (old i).card := Finset.card_biUnion_le
    _ = ∑ i ∈ s, (separated i).card := Finset.sum_congr rfl hsize
    _ = _ := (Finset.card_biUnion hsep).symm

/-- Each outer assignment has either already covered its whole slice, or
has a list of eligible congruence classes on the remaining coordinate. -/
def slices {ι X Y : Type*} [DecidableEq X]
    (outer : Finset Y) (settled : Y → Bool) (live : Y → Finset ι)
    (capacity : ℕ) (local : ι → Finset X) : ℕ :=
  ∑ y ∈ outer, if settled y then capacity else ((live y).biUnion local).card

/-- Simultaneous nondecrease of all slice counts, without optimizing their
overlaps separately. This is the finite coordinate replacement step. -/
theorem replace_coordinate {ι X Y : Type*} [DecidableEq X]
    (outer : Finset Y) (settled : Y → Bool) (live : Y → Finset ι)
    (capacity : ℕ) (old separated : ι → Finset X)
    (hs : ∀ y ∈ outer, ∀ i ∈ live y, (old i).card = (separated i).card)
    (hd : ∀ y ∈ outer, (live y : Set ι).PairwiseDisjoint separated) :
    slices outer settled live capacity old ≤ slices outer settled live capacity separated := by
  unfold slices
  apply Finset.sum_le_sum
  intro y hy
  cases h : settled y
  · simpa only [h, Bool.false_eq_true, if_false] using
      union_le_of_equal_sizes (live y) old separated (hs y hy) (hd y hy)
  · simp [h]

/-- Exact coverage in one full period, not a synthetic mask model. -/
def cover4689 (a b c d : ℕ) : ℕ :=
  ((List.range 72).filter fun x =>
    x % 4 == a || x % 6 == b || x % 8 == c || x % 9 == d).length

def scores4689 : List ℕ :=
  (List.range 4).flatMap fun a =>
    (List.range 6).flatMap fun b =>
      (List.range 8).flatMap fun c =>
        (List.range 9).map fun d => cover4689 a b c d

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem scores4689_audit :
    scores4689.all (fun n => decide (n ≤ 44)) = true ∧
    (scores4689.filter (· == 44)).length = 144 ∧
    scores4689.length = 1728 := by
  decide +kernel

theorem maximum4689 :
    (∀ (a : Fin 4) (b : Fin 6) (c : Fin 8) (d : Fin 9),
      cover4689 a.val b.val c.val d.val ≤ 44) ∧
    cover4689 0 1 2 0 = 44 := by
  refine ⟨?_, by decide⟩
  intro a b c d
  have hmem : cover4689 a.val b.val c.val d.val ∈ scores4689 := by
    unfold scores4689
    exact List.mem_flatMap.mpr ⟨a.val, List.mem_range.mpr a.isLt,
      List.mem_flatMap.mpr ⟨b.val, List.mem_range.mpr b.isLt,
        List.mem_flatMap.mpr ⟨c.val, List.mem_range.mpr c.isLt,
          List.mem_map.mpr ⟨d.val, List.mem_range.mpr d.isLt, rfl⟩⟩⟩⟩
  exact of_decide_eq_true (List.all_eq_true.mp scores4689_audit.1 _ hmem)

#print axioms union_le_of_equal_sizes
#print axioms replace_coordinate
#print axioms scores4689_audit
#print axioms maximum4689

end Erdos278.PrimeCapacity
