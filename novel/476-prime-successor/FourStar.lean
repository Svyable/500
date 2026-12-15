import SecondGain

/-! Rank four. A set of at most seven permutations satisfying two-mark coverage
and triple exchange forces a unique geometric pattern up to relabeling. -/
namespace Branching
open Finset Equiv
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]
set_option maxHeartbeats 1000000

/-- Every label misses a slot under the seven-permutation ceiling.
Every missed pair has transition weight one. A single negative entry
then forces a whole row and column of ones. -/
theorem eight_or_star
    (size : Fintype.card I = 4) (three : (3 : K) = 0) (two : (2 : K) ≠ 0)
    (D : I → I → K) (row : ∀ x, ∑ i, D x i = 1) (S : Finset (Perm I))
    (cover : ∀ x i y j : I, x ≠ y → i ≠ j → D x j + D y i ≠ 0 →
      ∃ r ∈ S, r i = x ∧ r j = y)
    (exchange : ∀ r ∈ S, ∀ U : Finset I, 2 < U.card →
      ∃ t ∈ S, t ≠ r ∧ ∀ j ∉ U, t j = r j) :
    8 ≤ S.card ∨ ∃ x i : I, ∀ y j, D y j = if y = x ∨ j = i then 1 else -1 := by
  by_cases small : 8 ≤ S.card
  · exact Or.inl small
  right
  let F := fun x i => S.filter fun r => r.symm x = i
  let miss := fun x i => ∀ r ∈ S, r i ≠ x
  have erased (i : I) : (univ.erase i).card = 3 := by
    rw [card_erase_of_mem (mem_univ i), card_univ, size]
  have lower (x : I) (T : Finset I) (n : ℕ)
      (h : ∀ i ∈ T, n ≤ (F x i).card) : T.card * n ≤ S.card := by
    have w := sum_le_sum h
    unfold F at w
    rw [sum_const, smul_eq_mul, sum_card_fiberwise_eq_card_filter] at w
    exact w.trans (card_filter_le _ _)
  have gap (x : I) : ∃ i, miss x i := by
    by_contra! all
    have bound := lower x univ 2 (by
      intro i _
      have hit : ¬ ∀ r ∈ S, r i ≠ x := all i
      push Not at hit
      obtain ⟨r, hr, hri⟩ := hit
      obtain ⟨t, ht, ne, fix⟩ := exchange r hr (univ.erase i) (by rw [erased]; decide)
      have ti : t i = x := (fix i (notMem_erase i univ)).trans hri
      exact one_lt_card.mpr
        ⟨t, mem_filter.mpr ⟨ht, t.symm_apply_eq.mpr ti.symm⟩,
         r, mem_filter.mpr ⟨hr, r.symm_apply_eq.mpr hri.symm⟩, ne⟩)
    rw [card_univ, size] at bound
    exact small bound
  have cross {x i : I} (m : miss x i) {y j : I} (xy : x ≠ y) (ij : i ≠ j) :
      D x j = -D y i := by
    apply eq_neg_of_add_eq_zero_left
    by_contra h
    obtain ⟨r, hr, e, _⟩ := cover x i y j xy ij h
    exact m r hr e
  have at_gap {x i : I} (m : miss x i) : D x i = 1 := by
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (univ.erase x).card by rw [erased]; decide)
    have outside := sum_congr (s₁ := univ.erase i) (s₂ := univ.erase i)
      (f := D x) (g := fun _ => -D y i) rfl
      (fun _ hj => cross m (mem_erase.mp hy).1.symm (mem_erase.mp hj).1.symm)
    have h := row x
    rw [← sum_erase_add _ _ (mem_univ i), outside, sum_const, erased, nsmul_eq_mul,
      Nat.cast_ofNat, three, zero_mul, zero_add] at h
    exact h
  have minus : ∃ u v, D u v = -1 := by
    by_contra! no
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
    obtain ⟨i, mi⟩ := gap x
    have bound := lower x (univ.erase i) 3 (by
      intro j hj
      rw [← erased x]
      apply card_le_card_of_surjOn (fun r : Perm I => r i)
      intro y hy
      have nz : D x i + D y j ≠ 0 := by
        rw [at_gap mi, add_comm]
        exact fun h => no y j (eq_neg_of_add_eq_zero_left h)
      obtain ⟨r, hr, e, f⟩ := cover x j y i (mem_erase.mp hy).1.symm (mem_erase.mp hj).1 nz
      exact ⟨r, mem_filter.mpr ⟨hr, r.symm_apply_eq.mpr e.symm⟩, f⟩)
    rw [erased] at bound
    omega
  obtain ⟨u, v, neg⟩ := minus
  have distinct : (1 : K) ≠ -1 :=
    fun h => two (by rw [← one_add_one_eq_two]; exact eq_neg_iff_add_eq_zero.mp h)
  have hit : ¬ ∀ r ∈ S, r v ≠ u := fun h => distinct ((at_gap h).symm.trans neg)
  push Not at hit
  obtain ⟨r, hr, _⟩ := hit
  obtain ⟨i, mi⟩ := gap u
  have iv : i ≠ v := fun e => distinct ((at_gap mi).symm.trans (e.symm ▸ neg))
  have column (y : I) : D y i = 1 := by
    by_cases yu : u = y
    · exact yu ▸ at_gap mi
    exact neg_injective ((cross mi yu iv).symm.trans neg)
  let x := r i
  obtain ⟨l, ml⟩ := gap x
  have li : l ≠ i := fun e => ml r hr (congrArg r e)
  have outside (y : I) (yx : y ≠ x) : D y l = -1 := by
    rw [← column x, cross ml yx.symm li, neg_neg]
  have line (j : I) : D x j = 1 := by
    by_cases lj : l = j
    · exact lj ▸ at_gap ml
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (univ.erase x).card by rw [erased]; decide)
    rw [cross ml (mem_erase.mp hy).1.symm lj, outside y (mem_erase.mp hy).1, neg_neg]
  refine ⟨x, i, ?_⟩
  intro y j
  split
  · rename_i h
    rcases h with h | h
    · exact h.symm ▸ line j
    · exact h.symm ▸ column y
  · rename_i h
    obtain ⟨yx, ji⟩ := not_or.mp h
    obtain ⟨k, mk⟩ := gap y
    have ki : k = i := by
      by_contra ne
      exact distinct ((column y).symm.trans ((cross mk yx ne).trans
        (congrArg Neg.neg (line k))))
    subst k
    rw [cross mk yx (Ne.symm ji), line]


/-- Over the three-element field, every nonzero scalar equals its inverse.
The two off-diagonal entries of B Y connecting the special row to another
row cancel termwise away from the special column, and cannot cancel there. -/
theorem no_star_ternary (size : Fintype.card I = 4) (B Y : I → I → ZMod 3)
    (off : ∀ x y, x ≠ y → ∑ j, B x j * Y j y = 0)
    (x i : I) (star : ∀ y j, B y j * Y j y = if y = x ∨ j = i then 1 else -1) : False := by
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (univ.erase x).card by
    rw [card_erase_of_mem (mem_univ x), card_univ, size]; decide)
  have yx := (mem_erase.mp hy).1
  have cancel : ∀ a b c d : ZMod 3, a*b = 1 → c*d = -1 → a*d + c*b = 0 := by decide
  have survive : ∀ a b c d : ZMod 3, a*b = 1 → c*d = 1 → a*d + c*b ≠ 0 := by decide
  have special (j : I) : B x j * Y j x = 1 := by rw [star, ite_eq_left (Or.inl rfl)]
  have rest : ∑ j ∈ univ.erase i, (B x j * Y j y + B y j * Y j x) = 0 := by
    apply sum_eq_zero
    intro j hj
    apply cancel _ _ _ _ (special j)
    rw [star, ite_eq_right (not_or.mpr ⟨yx, (mem_erase.mp hj).1⟩)]
  apply survive _ _ _ _ (special i) (show B y i * Y i y = 1 by rw [star, ite_eq_left (Or.inr rfl)])
  rw [← zero_add (B x i * Y i y + B y i * Y i x), ← rest,
    sum_erase_add _ _ (mem_univ i), sum_add_distrib, off x y yx.symm, off y x yx, add_zero]
  exact rest.symm

end Branching
#print axioms Branching.eight_or_star
#print axioms Branching.no_star_ternary
