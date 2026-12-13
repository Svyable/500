import Intervals

namespace PrimePatterns.Gain
open Finset Intervals Window

/-- The magnitude of a violation, zero on windows respecting the bound. -/
def extra (z w : ℕ) : ℕ := pi (z+w) - (pi z + pi w)

private theorem one_block {A H : Finset ℕ} {w z : ℕ} (x : ℕ)
    (inside : ∀ a ∈ H, 1 ≤ a ∧ a ≤ w) (sub : ∀ a ∈ H, z+a ∈ A) :
    H.card - pi w ≤ (part (misses A x) (z+1) (z+w+1)).card + extra (x+z) w := by
  let hit := H.filter (fun a => Nat.Prime (x+z+a))
  let fail := H.filter (fun a => ¬ Nat.Prime (x+z+a))
  have split : hit.card + fail.card = H.card :=
    card_filter_add_card_filter_not (fun a => Nat.Prime (x+z+a))
  have miss : fail.card ≤ (part (misses A x) (z+1) (z+w+1)).card := by
    apply card_le_card_of_injOn (z + ·) _ (fun _ _ _ _ h => Nat.add_left_cancel h)
    intro a ha
    obtain ⟨ha', hf⟩ := mem_filter.mp ha
    have := inside _ ha'
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨sub _ ha', by rwa [← Nat.add_assoc]⟩, by change z+1 ≤ z+a ∧ z+a < z+w+1; omega⟩
  let L := (range (x+z+1)).filter Nat.Prime
  let U := (range (x+z+w+1)).filter Nat.Prime
  have hp : hit.card ≤ (U \ L).card := by
    apply card_le_card_of_injOn (x+z + ·) _ (fun _ _ _ _ h => Nat.add_left_cancel h)
    intro a ha
    obtain ⟨ha', hprime⟩ := mem_filter.mp ha
    have := inside _ ha'
    apply mem_sdiff.mpr
    refine ⟨mem_filter.mpr ⟨mem_range.mpr (by change x+z+a < x+z+w+1; omega), hprime⟩, ?_⟩
    intro hin
    have := mem_range.mp (mem_filter.mp hin).1
    change x+z+a < x+z+1 at this
    omega
  have hs : L ⊆ U := by
    intro a ha
    have := mem_range.mp (mem_filter.mp ha).1
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), (mem_filter.mp ha).2⟩
  have hcnt : (U \ L).card + pi (x+z) = pi (x+z+w) := card_sdiff_add_card_eq_card hs
  unfold extra
  omega

private theorem disjoint_sum (A : Finset ℕ) {W w : ℕ} (h : w ≤ W) (m : ℕ) :
    (∑ i ∈ range m, (part A ((i+1)*W+1) ((i+1)*W+w+1)).card) ≤ A.card := by
  suffices (∑ i ∈ range m, (part A ((i+1)*W+1) ((i+1)*W+w+1)).card) ≤
      (pre A ((m+1)*W+1)).card from le_trans this (card_le_card (filter_subset _ _))
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    let S := pre A ((m+1)*W+1)
    let T := part A ((m+1)*W+1) ((m+1)*W+w+1)
    have hd : Disjoint S T := by
      apply disjoint_left.mpr
      intro a ha hb
      exact Nat.not_le_of_gt (mem_filter.mp ha).2.2 (mem_filter.mp hb).2.1
    have hs : S ∪ T ⊆ pre A ((m+1+1)*W+1) := by
      intro a ha
      rw [Nat.succ_mul (m+1)]
      rcases mem_union.mp ha with h' | h' <;>
        obtain ⟨ham, _, hh⟩ := mem_filter.mp h' <;>
        exact mem_filter.mpr ⟨ham, Nat.zero_le _, by omega⟩
    have hh := card_le_card hs
    rw [card_union_of_disjoint hd] at hh
    exact le_trans (Nat.add_le_add_right ih _) hh

/-- The same family forces deletions for every subset obeying the interval
capacities, without any hypothesis about primes in shifted windows. -/
theorem legal_barrier {H : Finset ℕ} {w d : ℕ} (ha : Admissible H)
    (inside : ∀ a ∈ H, 1 ≤ a ∧ a ≤ w) (surplus : d ≤ H.card - pi w)
    (hw : 2 ≤ w) (k : ℕ) :
    ∃ A : Finset ℕ, A.card = k ∧ Admissible A ∧
      ∀ B ⊆ A, Legal cap B → k / H.card * d ≤ A.card - B.card := by
  obtain ⟨A,W,hk,hA,hW,hsub,_⟩ := pack_tests ha w k
  refine ⟨A,hk,hA,?_⟩
  intro B hb hg
  let f := fun i : ℕ => (part (A \ B) ((i+1)*W+1) ((i+1)*W+w+1)).card
  have step : ∀ i ∈ range (k / H.card), d ≤ f i := by
    intro i hi
    let z := (i+1)*W
    let L := part B (z+1) (z+w+1)
    let R := part (A \ B) (z+1) (z+w+1)
    have hL : L.card ≤ pi w := by
      have h := hg (z+1) (z+w+1)
      rw [show z+w+1-(z+1) = w by omega, cap_eq hw] at h
      exact h
    have hle : H.card ≤ (L ∪ R).card := by
      apply card_le_card_of_injOn (z + ·) _ (fun _ _ _ _ h => Nat.add_left_cancel h)
      intro a hat
      have := inside a hat
      have ht : z+1 ≤ z+a ∧ z+a < z+w+1 := by omega
      by_cases h : z+a ∈ B
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨h,ht⟩))
      · have hin : z+a ∈ A := hsub _ (mem_range.mp hi) _ hat
        exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hin,h⟩,ht⟩))
    have hsize := hle.trans (card_union_le L R)
    change d ≤ R.card
    omega
  have hh := sum_le_sum step
  rw [sum_const, card_range, Nat.nsmul_eq_mul] at hh
  rw [← card_sdiff_of_subset hb]
  exact le_trans hh (disjoint_sum _ hW.le _)

/-- Total shortfall over disjoint tests is paid by real nonprimes or
by the actual additive excess of the counting function. -/
theorem amplify {H : Finset ℕ} {w d : ℕ} (ha : Admissible H)
    (inside : ∀ a ∈ H, 1 ≤ a ∧ a ≤ w) (surplus : d ≤ H.card - pi w) (N k : ℕ) :
    ∃ (A : Finset ℕ) (W : ℕ), A.card = k ∧ Admissible A ∧ max N w < W ∧
      ∀ x, k / H.card * d ≤ (misses A x).card +
        ∑ i ∈ range (k / H.card), extra (x+(i+1)*W) w := by
  obtain ⟨A,W,hk,hA,hw,hsub,_⟩ := pack_tests ha (max N w) k
  refine ⟨A,W,hk,hA,hw,?_⟩
  intro x
  let f := fun i : ℕ => (part (misses A x) ((i+1)*W+1) ((i+1)*W+w+1)).card
  let g := fun i : ℕ => extra (x+(i+1)*W) w
  have step : ∀ i ∈ range (k / H.card), d ≤ f i + g i := by
    intro i hi
    exact le_trans surplus (one_block x inside (hsub i (mem_range.mp hi)))
  have hh := sum_le_sum step
  rw [sum_const, card_range, Nat.nsmul_eq_mul, sum_add_distrib] at hh
  exact le_trans hh (Nat.add_le_add_right
    (disjoint_sum _ (le_trans (le_max_right N w) hw.le) _) _)

/-- A universal subadditivity hypothesis forces a deficit at all shifts. -/
theorem barrier {H : Finset ℕ} {w d : ℕ} (ha : Admissible H)
    (inside : ∀ a ∈ H, 1 ≤ a ∧ a ≤ w) (surplus : d ≤ H.card - pi w)
    (hw : 2 ≤ w) (hs : Subadditive) (k : ℕ) :
    ∃ A : Finset ℕ, A.card = k ∧ Admissible A ∧
      ∀ x, k / H.card * d ≤ (misses A x).card := by
  obtain ⟨A,W,hk,hA,hW,ht⟩ := amplify ha inside surplus 2 k
  refine ⟨A,hk,hA,?_⟩
  intro x
  have zero (i : ℕ) : extra (x+(i+1)*W) w = 0 := by
    have : W ≤ (i+1)*W := Nat.le_mul_of_pos_left W (Nat.succ_pos i)
    exact Nat.sub_eq_zero_of_le (hs _ _ (by omega) hw)
  simpa only [zero, sum_const_zero, Nat.add_zero] using ht x

end PrimePatterns.Gain
