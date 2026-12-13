/- SPDX-License-Identifier: Apache-2.0
Reflection-core packing: exact finite consequence of the popular-shift chain.
AI-assisted. No assertion about the main conjectures or literature priority.
-/
import RepeatedSumChain

namespace ReflectionCorePacking

open RepeatedSumChain

/-- The points of A whose reflections in both sum centers remain in A. -/
def CommonCore (A : Int → Prop) (s t x : Int) : Prop :=
  A x ∧ A (s - x) ∧ A (t - x)

/-- Every strict pair of common-core points produces a repeated sum. -/
theorem common_pair_repeated (A : Int → Prop) {s t x y : Int}
    (hst : s < t) (hxy : x ≠ y)
    (hx : CommonCore A s t x) (hy : CommonCore A s t y) :
    RepeatedSum A (s + t - x - y) := by
  by_cases h : x < y
  · have h1 : A (s - y + (t - s)) := by
      rw [show s - y + (t - s) = t - y by omega]
      exact hy.2.2
    have h2 : A (s - x + (t - s)) := by
      rw [show s - x + (t - s) = t - x by omega]
      exact hx.2.2
    have hw := repeated_of_shift A hy.2.1 hx.2.1 h1 h2 (by omega) (by omega)
    rw [show s - y + (s - x) + (t - s) = s + t - x - y by omega] at hw
    exact hw
  · have h1 : A (s - x + (t - s)) := by
      rw [show s - x + (t - s) = t - x by omega]
      exact hx.2.2
    have h2 : A (s - y + (t - s)) := by
      rw [show s - y + (t - s) = t - y by omega]
      exact hy.2.2
    have hw := repeated_of_shift A hx.2.1 hy.2.1 h1 h2 (by omega) (by omega)
    rw [show s - x + (s - y) + (t - s) = s + t - x - y by omega] at hw
    exact hw

/-- Quantitative bridge: r common-core points force 2r-3 repeated sums. -/
theorem reflection_overlap_chain (A : Int → Prop) (a : Nat → Int)
    (r : Nat) (hr : 2 ≤ r) (s t : Int) (hst : s < t)
    (hinc : ∀ i j : Nat, i < j → j < r → a i < a j)
    (hmem : ∀ i : Nat, i < r → CommonCore A s t (a i)) :
    AtLeastRepeated A (2 * r - 3) := by
  let b : Nat → Int := fun i => s - a (r - 1 - i)
  apply popular_shift_repeated_sums A b r hr (t - s) (by omega)
  · intro i j hij hj
    have h := hinc (r - 1 - j) (r - 1 - i) (by omega) (by omega)
    dsimp [b]
    omega
  · intro i hi
    have hx := hmem (r - 1 - i) (by omega)
    change A (s - a (r - 1 - i)) ∧ A (s - a (r - 1 - i) + (t - s))
    refine ⟨hx.2.1, ?_⟩
    rw [show s - a (r - 1 - i) + (t - s) = t - a (r - 1 - i) by omega]
    exact hx.2.2

/-- If there are no intervening repeated sums, distinct common points
cannot have their sum strictly between the two centers. -/
theorem gap_exclusion (A : Int → Prop) {s t x y : Int}
    (hst : s < t) (hxy : x ≠ y)
    (hx : CommonCore A s t x) (hy : CommonCore A s t y)
    (hgap : ∀ u : Int, s < u → u < t → ¬ RepeatedSum A u) :
    ¬ (s < x + y ∧ x + y < t) := by
  intro h
  exact hgap (s + t - x - y) (by omega) (by omega)
    (common_pair_repeated A hst hxy hx hy)

/-- When there are only two possible repeated sums, a common-core pair
must itself be complementary about one of those two sum centers. -/
theorem common_pair_complement (A : Int → Prop) {s t x y : Int}
    (hst : s < t) (hxy : x ≠ y)
    (hx : CommonCore A s t x) (hy : CommonCore A s t y)
    (honly : ∀ u : Int, RepeatedSum A u → u = s ∨ u = t) :
    x + y = s ∨ x + y = t := by
  have h := honly _ (common_pair_repeated A hst hxy hx hy)
  omega

/-- Three distinct common-core points are impossible under the two-center
hypothesis, since their three pair sums are distinct. -/
theorem no_three_common (A : Int → Prop) {s t x y z : Int}
    (hst : s < t) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : CommonCore A s t x) (hy : CommonCore A s t y)
    (hz : CommonCore A s t z)
    (honly : ∀ u : Int, RepeatedSum A u → u = s ∨ u = t) : False := by
  have h1 := common_pair_complement A hst hxy hx hy honly
  have h2 := common_pair_complement A hst hxz hx hz honly
  have h3 := common_pair_complement A hst hyz hy hz honly
  omega

/-- Reflection core, listed without multiplicity when A is duplicate-free. -/
def coreList (A : List Int) (s : Int) : List Int :=
  A.filter (fun x => decide (s - x ∈ A))

/-- Common reflection core. -/
def overlapList (A : List Int) (s t : Int) : List Int :=
  A.filter (fun x => decide (s - x ∈ A) && decide (t - x ∈ A))

theorem mem_coreList (A : List Int) (s x : Int) :
    x ∈ coreList A s ↔ x ∈ A ∧ s - x ∈ A := by
  simp [coreList]

theorem mem_overlapList (A : List Int) (s t x : Int) :
    x ∈ overlapList A s t ↔ CommonCore (fun u => u ∈ A) s t x := by
  simp [overlapList, CommonCore, and_assoc]

private theorem length_le_two_of_no_three (l : List Int) (hn : l.Nodup)
    (h : ∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ l, x ≠ y → x ≠ z → y ≠ z → False) :
    l.length ≤ 2 := by
  cases l with
  | nil => decide
  | cons x xs =>
    cases xs with
    | nil => decide
    | cons y ys =>
      cases ys with
      | nil => decide
      | cons z zs =>
        exfalso
        have hx := (List.nodup_cons.mp hn).1
        have hy := (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1
        exact h x (by simp) y (by simp) z (by simp)
          (fun he => hx (by simp [he]))
          (fun he => hx (by simp [he]))
          (fun he => hy (by simp [he]))

/-- Exact cardinality obstruction for any finite integer set. -/
theorem overlap_card_le_two (A : List Int) (hnd : A.Nodup) (s t : Int)
    (hst : s < t)
    (honly : ∀ u : Int, RepeatedSum (fun x => x ∈ A) u → u = s ∨ u = t) :
    (overlapList A s t).length ≤ 2 := by
  have hn : (overlapList A s t).Nodup := by
    unfold overlapList
    exact List.Pairwise.filter _ hnd
  apply length_le_two_of_no_three _ hn
  intro x hx y hy z hz hxy hxz hyz
  exact no_three_common (fun u => u ∈ A) hst hxy hxz hyz
    ((mem_overlapList A s t x).mp hx) ((mem_overlapList A s t y).mp hy)
    ((mem_overlapList A s t z).mp hz) honly

/-- Finite union capacity: each element pays for at most one membership
unless it is in both filters. -/
theorem filter_pair_budget (l : List Int) (p q : Int → Bool) :
    (l.filter p).length + (l.filter q).length ≤
      l.length + (l.filter (fun x => p x && q x)).length := by
  induction l with
  | nil => decide
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;>
      simp [List.filter_cons, hp, hq] <;> omega

/-- Main stacked finite theorem: two repeated-sum centers together can
reflect at most |A|+2 elements, counted with membership multiplicity. -/
theorem two_center_packing (A : List Int) (hnd : A.Nodup) (s t : Int)
    (hst : s < t)
    (honly : ∀ u : Int, RepeatedSum (fun x => x ∈ A) u → u = s ∨ u = t) :
    (coreList A s).length + (coreList A t).length ≤ A.length + 2 := by
  have h := filter_pair_budget A (fun x => decide (s - x ∈ A))
    (fun x => decide (t - x ∈ A))
  have hc := overlap_card_le_two A hnd s t hst honly
  change (coreList A s).length + (coreList A t).length ≤
    A.length + (overlapList A s t).length at h
  omega

/-- Sharpness family for the general overlap chain: adjacent central sums
in [0,m] have exactly the common-core points 1,...,m. -/
theorem interval_common_iff (m x : Int) :
    CommonCore (fun u => 0 ≤ u ∧ u ≤ m) m (m+1) x ↔ 1 ≤ x ∧ x ≤ m := by
  unfold CommonCore
  omega

def sharpSet : List Int := [0, 1, 2, 4]

/-- The upper bound is attained with exactly two repeated sums. -/
theorem sharp_two_center_example :
    sharpSet.Nodup ∧
    (∀ u : Int, RepeatedSum (fun x => x ∈ sharpSet) u ↔ u = 2 ∨ u = 4) ∧
    (overlapList sharpSet 2 4).length = 2 ∧
    (coreList sharpSet 2).length + (coreList sharpSet 4).length =
      sharpSet.length + 2 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro s
  constructor
  · intro h
    obtain ⟨x, y, u, v, hx, hy, hu, hv, hxy, huv, hxu, hs, ht⟩ := h
    simp [sharpSet] at hx hy hu hv
    omega
  · intro h
    rcases h with rfl | rfl
    · exact ⟨0, 2, 1, 1, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, 4, 2, 2, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide, by decide⟩

#print axioms common_pair_repeated
#print axioms reflection_overlap_chain
#print axioms gap_exclusion
#print axioms common_pair_complement
#print axioms no_three_common
#print axioms mem_coreList
#print axioms mem_overlapList
#print axioms overlap_card_le_two
#print axioms filter_pair_budget
#print axioms two_center_packing
#print axioms interval_common_iff
#print axioms sharp_two_center_example

end ReflectionCorePacking
