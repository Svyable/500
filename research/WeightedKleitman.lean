import Mathlib

/-!
# A uniform lower-bound mechanism at ground size 4m+1

The construction is Chi–Kupavskii–Sokolov–Wang, arXiv:2612.09792,
Equation (1.2), specialized to s=4 and c=1. Svyable/500 #173 uses it at m=4.
This module formalizes its admissibility and a closed-form margin identity.
The no-four lemma is semantic; the tail identity is its numerical margin over
the baseline that ignores the two distinguished points. The cardinality
adapter at the end of the file defines the family as a `Finset` of sets and
proves its exact count, composing it with the margin identities. Neither
asserts an upper bound for arbitrary four-matching-free families.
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

/-!
## Cardinality adapter: the set family itself

The lemmas above certify disjointness for abstract sets and compare
tail counts, but they do not define the two-heavy-point family as a
`Finset` of sets or count it: that double count was written only.
The adapter below closes exactly that gap.  It defines the family,
counts it by splitting each member into its part inside the two
special points and its part outside, and composes the count with
`twoPoint_margin` and `twoPoint_beats_oneTriple`.  The family is the
Chi–Kupavskii–Sokolov–Wang specialization named at the top of this
file, not a new construction, and no upper bound for arbitrary
four-matching-free families is asserted: the exact value of
`e(4m+1, 4)` for general `m` remains open (certified at `m = 3, 4`
by the LP-dual certificates elsewhere in this repository).
-/

/-- The two-heavy-point family on ground set `U` with special points
`B`, at threshold `t`: members `E ⊆ U` with `|E| + |E ∩ B| ≥ t`.
At `|U| = 4m+1`, `|B| = 2`, `t = m+1` this is the construction of
`twoPoint_noFour`. -/
def twoPointFamily {α : Type*} [DecidableEq α] (U B : Finset α) (t : ℕ) :
    Finset (Finset α) :=
  U.powerset.filter (fun E => t ≤ E.card + (E ∩ B).card)

theorem mem_twoPointFamily {α : Type*} [DecidableEq α] {U B E : Finset α}
    {t : ℕ} :
    E ∈ twoPointFamily U B t ↔ E ⊆ U ∧ t ≤ E.card + (E ∩ B).card := by
  simp [twoPointFamily]

/-- Counting ordinary subsets by size: the subsets of `V` with at
least `s` elements number `tail |V| s`. -/
theorem card_filter_powerset_ge {α : Type*} [DecidableEq α]
    (V : Finset α) (s : ℕ) :
    (V.powerset.filter (fun Y => s ≤ Y.card)).card = tail V.card s := by
  have h : V.powerset.filter (fun Y => s ≤ Y.card)
      = (Ico s (V.card + 1)).biUnion (fun i => powersetCard i V) := by
    ext Y
    simp only [mem_filter, mem_powerset, mem_biUnion, mem_Ico,
      mem_powersetCard]
    constructor
    · rintro ⟨hY, hs⟩
      exact ⟨Y.card, ⟨hs, Nat.lt_succ_of_le (card_le_card hY)⟩, hY, rfl⟩
    · rintro ⟨i, ⟨hs, -⟩, hY, rfl⟩
      exact ⟨hY, hs⟩
  rw [h, card_biUnion]
  · unfold tail
    exact sum_congr rfl fun i _ => card_powersetCard i V
  · intro i _ j _ hij
    rw [Function.onFun, disjoint_left]
    intro Y hY1 hY2
    rw [mem_powersetCard] at hY1 hY2
    exact hij (hY1.2.symm.trans hY2.2)

/-- Exact cardinality of the two-heavy-point family, for any ground
set and any two special points inside it.  Splitting a member by how
many special points it contains (`0`, `1`, or `2`, with `1, 2, 1`
choices) gives the three tail terms. -/
theorem twoPointFamily_card {α : Type*} [DecidableEq α]
    (U B : Finset α) (hB : B ⊆ U) (hB2 : B.card = 2) (t : ℕ) :
    (twoPointFamily U B t).card =
      tail (U \ B).card t + 2 * tail (U \ B).card (t - 2) +
        tail (U \ B).card (t - 4) := by
  -- Bijection with pairs (special part, ordinary part).
  have hbij : (twoPointFamily U B t).card =
      (B.powerset.sigma (fun X =>
        (U \ B).powerset.filter (fun Y => t ≤ Y.card + 2 * X.card))).card := by
    apply card_bij' (fun E _ => ⟨E ∩ B, E \ B⟩) (fun p _ => p.1 ∪ p.2)
    · -- left inverse
      intro E _
      show (E ∩ B) ∪ (E \ B) = E
      ext x
      simp only [mem_union, mem_inter, mem_sdiff]
      tauto
    · -- right inverse
      intro p hp
      obtain ⟨X, Y⟩ := p
      rw [mem_sigma, mem_powerset] at hp
      obtain ⟨hX, hp2⟩ := hp
      rw [mem_filter, mem_powerset] at hp2
      obtain ⟨hY, -⟩ := hp2
      have hinter : (X ∪ Y) ∩ B = X := by
        ext x
        simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨hx | hx, hxB⟩
          · exact hx
          · have hxY := hY hx
            rw [mem_sdiff] at hxY
            exact absurd hxB hxY.2
        · intro hx
          exact ⟨Or.inl hx, hX hx⟩
      have hsdiff : (X ∪ Y) \ B = Y := by
        ext x
        simp only [mem_sdiff, mem_union]
        constructor
        · rintro ⟨hx | hx, hxB⟩
          · exact absurd (hX hx) hxB
          · exact hx
        · intro hx
          have hxY := hY hx
          rw [mem_sdiff] at hxY
          exact ⟨Or.inr hx, hxY.2⟩
      show (⟨(X ∪ Y) ∩ B, (X ∪ Y) \ B⟩ : (_ : Finset α) × Finset α) = ⟨X, Y⟩
      rw [hinter, hsdiff]
    · -- forward map lands in the sigma type
      intro E hE
      rw [mem_twoPointFamily] at hE
      rw [mem_sigma]
      refine ⟨mem_powerset.mpr inter_subset_right, ?_⟩
      rw [mem_filter, mem_powerset]
      constructor
      · intro x hx
        rw [mem_sdiff] at hx ⊢
        exact ⟨hE.1 hx.1, hx.2⟩
      · have hdisj : Disjoint (E ∩ B) (E \ B) := by
          rw [disjoint_left]
          intro x hx1 hx2
          rw [mem_inter] at hx1
          rw [mem_sdiff] at hx2
          exact hx2.2 hx1.2
        have hunion : (E ∩ B) ∪ (E \ B) = E := by
          ext x
          simp only [mem_union, mem_inter, mem_sdiff]
          tauto
        have hcard : E.card = (E ∩ B).card + (E \ B).card := by
          conv_lhs => rw [← hunion]
          exact card_union_eq_card_add_card.mpr hdisj
        show t ≤ (E \ B).card + 2 * (E ∩ B).card
        omega
    · -- backward map lands in the family
      intro p hp
      obtain ⟨X, Y⟩ := p
      rw [mem_sigma, mem_powerset] at hp
      obtain ⟨hX, hp2⟩ := hp
      rw [mem_filter, mem_powerset] at hp2
      obtain ⟨hY, hscore⟩ := hp2
      change t ≤ Y.card + 2 * X.card at hscore
      have hdisj : Disjoint X Y := by
        rw [disjoint_left]
        intro x hx1 hx2
        have hxB : x ∈ B := hX hx1
        have hxY := hY hx2
        rw [mem_sdiff] at hxY
        exact hxY.2 hxB
      have hinter : (X ∪ Y) ∩ B = X := by
        ext x
        simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨hx | hx, hxB⟩
          · exact hx
          · have hxY := hY hx
            rw [mem_sdiff] at hxY
            exact absurd hxB hxY.2
        · intro hx
          exact ⟨Or.inl hx, hX hx⟩
      show X ∪ Y ∈ twoPointFamily U B t
      rw [mem_twoPointFamily]
      constructor
      · intro x hx
        rw [mem_union] at hx
        rcases hx with hx | hx
        · exact hB (hX hx)
        · exact (mem_sdiff.mp (hY hx)).1
      · rw [hinter, card_union_eq_card_add_card.mpr hdisj]
        omega
  rw [hbij, card_sigma]
  -- Each fiber is an ordinary tail count.
  have hfiber : ∀ X : Finset α,
      ((U \ B).powerset.filter (fun Y => t ≤ Y.card + 2 * X.card)).card =
        tail (U \ B).card (t - 2 * X.card) := by
    intro X
    have hcong : (U \ B).powerset.filter (fun Y => t ≤ Y.card + 2 * X.card)
        = (U \ B).powerset.filter (fun Y => t - 2 * X.card ≤ Y.card) := by
      apply filter_congr
      intro Y _
      omega
    rw [hcong, card_filter_powerset_ge]
  rw [sum_congr rfl fun X _ => hfiber X]
  -- Sum over the four subsets of the two special points.
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hB2
  have hpow : ({a, b} : Finset α).powerset = {∅, {a}, {b}, {a, b}} := by
    ext X
    simp only [mem_powerset, mem_insert, mem_singleton]
    constructor
    · intro hX
      by_cases ha : a ∈ X <;> by_cases hb : b ∈ X
      · right; right; right
        ext x
        simp only [mem_insert, mem_singleton]
        constructor
        · intro hx
          have := hX hx
          simpa using this
        · rintro (rfl | rfl)
          · exact ha
          · exact hb
      · right; left
        ext x
        simp only [mem_singleton]
        constructor
        · intro hx
          have h := hX hx
          simp only [mem_insert, mem_singleton] at h
          rcases h with rfl | rfl
          · rfl
          · exact absurd hx hb
        · rintro rfl
          exact ha
      · right; right; left
        ext x
        simp only [mem_singleton]
        constructor
        · intro hx
          have h := hX hx
          simp only [mem_insert, mem_singleton] at h
          rcases h with rfl | rfl
          · exact absurd hx ha
          · rfl
        · rintro rfl
          exact hb
      · left
        ext x
        simp only [notMem_empty, iff_false]
        intro hx
        have h := hX hx
        simp only [mem_insert, mem_singleton] at h
        rcases h with rfl | rfl
        · exact ha hx
        · exact hb hx
    · rintro (rfl | rfl | rfl | rfl) <;> simp
  rw [hpow]
  have hne1 : (∅ : Finset α) ∉ ({ {a}, {b}, {a, b} } : Finset (Finset α)) := by
    simp only [mem_insert, mem_singleton, not_or]
    refine ⟨?_, ?_, ?_⟩ <;> intro h
    · have hcard := congrArg Finset.card h
      simp at hcard
    · have hcard := congrArg Finset.card h
      simp at hcard
    · have hcard := congrArg Finset.card h
      simp [card_pair hab] at hcard
  have hne2 : ({a} : Finset α) ∉ ({ {b}, {a, b} } : Finset (Finset α)) := by
    simp only [mem_insert, mem_singleton, not_or]
    constructor
    · intro h
      have hmem : a ∈ ({b} : Finset α) := by
        rw [← h]; exact mem_singleton_self a
      simp only [mem_singleton] at hmem
      exact hab hmem
    · intro h
      have hmem : b ∈ ({a} : Finset α) := by
        rw [h]; simp
      simp only [mem_singleton] at hmem
      exact hab hmem.symm
  have hne3 : ({b} : Finset α) ∉ ({ {a, b} } : Finset (Finset α)) := by
    simp only [mem_singleton]
    intro h
    have hmem : a ∈ ({b} : Finset α) := by
      rw [h]; simp
    simp only [mem_singleton] at hmem
    exact hab hmem
  rw [sum_insert hne1, sum_insert hne2, sum_insert hne3, sum_singleton]
  simp only [card_empty, card_singleton, card_pair hab]
  rw [show t - 2 * 0 = t by omega, show t - 2 * 1 = t - 2 by omega,
    show t - 2 * 2 = t - 4 by omega]
  omega

/-- The count at the construction parameters: ground size `4m+1`,
two special points, threshold `m+1`, for every `m ≥ 1`.  This is
the same closed form as the characteristic-vector count
`KleitmanGeneral.Pvec_length` in `novel/kleitman-general-m`, now for
the set family itself. -/
theorem twoPointFamily_card_construction {α : Type*} [DecidableEq α]
    (U B : Finset α) (m : ℕ) (hm : 1 ≤ m) (hU : U.card = 4 * m + 1)
    (hB : B ⊆ U) (hB2 : B.card = 2) :
    (twoPointFamily U B (m + 1)).card =
      tail (4 * m - 1) (m + 1) + 2 * tail (4 * m - 1) (m - 1) +
        tail (4 * m - 1) (m - 3) := by
  have hsdiff : (U \ B).card = 4 * m - 1 := by
    have h := card_sdiff_add_card_eq_card hB
    omega
  rw [twoPointFamily_card U B hB hB2 (m + 1), hsdiff]
  have e1 : m + 1 - 2 = m - 1 := by omega
  have e2 : m + 1 - 4 = m - 3 := by omega
  rw [e1, e2]

/-- Composition with `twoPoint_margin`: for `m = k + 3 ≥ 3` the
family's cardinality is exactly four copies of the baseline tail
`tail (4m-1) m` plus the margin `C(4m-1, m-2) + C(4m-1, m-3)`.
A lower-bound count, not an upper bound. -/
theorem twoPointFamily_card_margin {α : Type*} [DecidableEq α]
    (U B : Finset α) (k : ℕ) (hU : U.card = 4 * (k + 3) + 1)
    (hB : B ⊆ U) (hB2 : B.card = 2) :
    (twoPointFamily U B (k + 3 + 1)).card =
      4 * tail (4 * k + 11) (k + 3) + (4 * k + 11).choose (k + 1) +
        (4 * k + 11).choose k := by
  have hcount := twoPointFamily_card_construction U B (k + 3) (by omega)
    hU hB hB2
  have hmargin : tail (4 * k + 11) (k + 4) + 2 * tail (4 * k + 11) (k + 2) +
        tail (4 * k + 11) k =
      4 * tail (4 * k + 11) (k + 3) + (4 * k + 11).choose (k + 1) +
        (4 * k + 11).choose k := twoPoint_margin k
  rw [hcount]
  have e1 : 4 * (k + 3) - 1 = 4 * k + 11 := by omega
  rw [e1]
  have e2 : k + 3 + 1 = k + 4 := by omega
  have e3 : k + 3 - 1 = k + 2 := by omega
  have e4 : k + 3 - 3 = k := by omega
  rw [e2, e3, e4]
  exact hmargin

/-- Composition with `twoPoint_beats_oneTriple`: for `m = k + 3`
the family strictly beats the single-triple-weight tail count.
Again a comparison of constructions, not an upper bound. -/
theorem twoPointFamily_card_beats_oneTriple {α : Type*} [DecidableEq α]
    (U B : Finset α) (k : ℕ) (hU : U.card = 4 * (k + 3) + 1)
    (hB : B ⊆ U) (hB2 : B.card = 2) :
    tail (4 * k + 11) (k + 4) + tail (4 * k + 11) (k + 3) +
        tail (4 * k + 11) (k + 1) + tail (4 * k + 11) k <
      (twoPointFamily U B (k + 3 + 1)).card := by
  have hcount := twoPointFamily_card_construction U B (k + 3) (by omega)
    hU hB hB2
  have hbeats : tail (4 * k + 11) (k + 4) + tail (4 * k + 11) (k + 3) +
        tail (4 * k + 11) (k + 1) + tail (4 * k + 11) k <
      tail (4 * k + 11) (k + 4) + 2 * tail (4 * k + 11) (k + 2) +
        tail (4 * k + 11) k := twoPoint_beats_oneTriple k
  rw [hcount]
  have e1 : 4 * (k + 3) - 1 = 4 * k + 11 := by omega
  rw [e1]
  have e2 : k + 3 + 1 = k + 4 := by omega
  have e3 : k + 3 - 1 = k + 2 := by omega
  have e4 : k + 3 - 3 = k := by omega
  rw [e2, e3, e4]
  exact hbeats

/-- The family itself, as a `Finset` of sets, contains no four
pairwise disjoint members: `twoPoint_noFour` applied to members. -/
theorem twoPointFamily_noFour {α : Type*} [DecidableEq α]
    (U B : Finset α) (m : ℕ) (hU : U.card = 4 * m + 1)
    (_hB : B ⊆ U) (hB2 : B.card = 2)
    (A : Fin 4 → Finset α)
    (hmem : ∀ i, A i ∈ twoPointFamily U B (m + 1))
    (hpair : (↑(univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint A) :
    False := by
  apply twoPoint_noFour U B m hU (le_of_eq hB2) A _ hpair
  · intro i
    exact (mem_twoPointFamily.mp (hmem i)).2
  · intro i
    exact (mem_twoPointFamily.mp (hmem i)).1

/-- Positive controls: the formula reproduces the certified rungs
`m = 3` (`e(13,4) = 7936`) and `m = 4` (`e(17,4) = 128888`), and
gives the `m = 5` candidate count `2078148` at `n = 21`.  The last
is a construction count only; `e(21,4)` is not asserted. -/
theorem twoPointFamily_card_m3 :
    (twoPointFamily (Finset.range 13) {0, 1} 4).card = 7936 := by
  rw [twoPointFamily_card_construction _ _ 3 (by omega) (by decide)
    (by decide) (by decide)]
  decide

theorem twoPointFamily_card_m4 :
    (twoPointFamily (Finset.range 17) {0, 1} 5).card = 128888 := by
  rw [twoPointFamily_card_construction _ _ 4 (by omega) (by decide)
    (by decide) (by decide)]
  decide

theorem twoPointFamily_card_m5 :
    (twoPointFamily (Finset.range 21) {0, 1} 6).card = 2078148 := by
  rw [twoPointFamily_card_construction _ _ 5 (by omega) (by decide)
    (by decide) (by decide)]
  decide

/-- Boundary control: the closed form already holds at `m = 1`
(ground size `5`), where the truncated tail indices are `0`. -/
theorem twoPointFamily_card_m1 :
    (twoPointFamily (Finset.range 5) {0, 1} 2).card = 28 := by
  rw [twoPointFamily_card_construction _ _ 1 (by omega) (by decide)
    (by decide) (by decide)]
  decide

/-- Falsifier control: the threshold is sharp.  Lowering it from
`m + 1 = 4` to `m = 3` at `m = 3` admits four pairwise disjoint
members, so no count at the lowered threshold can be the
four-matching-free extremal value. -/
theorem twoPointFamily_threshold_sharp :
    ∃ A : Fin 4 → Finset ℕ,
      (∀ i, A i ∈ twoPointFamily (Finset.range 13) {0, 1} 3) ∧
      (↑(univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint A := by
  refine ⟨![{0, 2}, {1, 3}, {4, 5, 6}, {7, 8, 9}], ?_, ?_⟩
  · intro i
    fin_cases i <;> rw [mem_twoPointFamily] <;> decide
  · intro i _ j _ hij
    fin_cases i <;> fin_cases j <;> simp_all [Function.onFun, disjoint_left]

#print axioms WeightedKleitman.twoPointFamily_card
#print axioms WeightedKleitman.twoPointFamily_card_construction
#print axioms WeightedKleitman.twoPointFamily_card_margin
#print axioms WeightedKleitman.twoPointFamily_card_beats_oneTriple
#print axioms WeightedKleitman.twoPointFamily_noFour
#print axioms WeightedKleitman.twoPointFamily_card_m5
#print axioms WeightedKleitman.twoPointFamily_threshold_sharp

#print axioms WeightedKleitman.twoPoint_beats_oneTriple
#print axioms WeightedKleitman.noFour_of_weight
#print axioms WeightedKleitman.twoPoint_noFour
#print axioms WeightedKleitman.twoPoint_margin

end WeightedKleitman
