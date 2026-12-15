module

public import FourStar

@[expose] public section
/-! Two-mark coverage and the capacity of a fiber over the three-element field. -/

namespace Branching
open Finset Equiv
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I]
local notation "K" => ZMod 3
set_option maxHeartbeats 2000000

omit [DecidableEq I] in
private lemma triline (size : Fintype.card I = 4) (f : I → K)
    (sum : ∑ i, f i = 1) (hit : ∃ i, f i = 1) :
    ((∀ j, f j = 1) ∨ (∃ i, f i = 1 ∧ ∀ j, j ≠ i → f j = 0) ∨
    (∃ i, f i = -1 ∧ ∀ j, j ≠ i → f j ≠ -1) ∨
    (∃ i, f i = 1 ∧ ∀ j, j ≠ i → f j = -1)) := by
  let e : Fin 4 ≃ I := Fintype.equivOfCardEq (by simp [size])
  have w : ∀ g : Fin 4 → K, (∑ i, g i) = 1 → (∃ i, g i = 1) →
      ((∀ j, g j = 1) ∨ (∃ i, g i = 1 ∧ ∀ j, j ≠ i → g j = 0) ∨
      (∃ i, g i = -1 ∧ ∀ j, j ≠ i → g j ≠ -1) ∨
      (∃ i, g i = 1 ∧ ∀ j, j ≠ i → g j = -1)) := by decide
  rw [← e.sum_comp f] at sum
  rw [e.surjective.exists] at hit
  simpa only [ne_eq, e.injective.eq_iff, e.surjective.forall, e.surjective.exists] using
    w (fun i => f (e i)) sum hit

private structure Shape (D : I → I → K) (N : I → I → ℕ) : Prop where
  row : ∀ x, ∑ i, D x i = 1
  col : ∀ i, ∑ x, D x i = 1
  cap : ∀ x, ∑ i, N x i ≤ 8
  gap : ∀ x i, N x i < 2 → D x i = 1 ∧ ∀ j, j ≠ i → ∀ y, y ≠ x → D x j = -D y i
  left : ∀ x i, N x i ≤ 2 → ∀ j, j ≠ i → ∃ y, y ≠ x ∧ D y i = -D x j
  right : ∀ x i, N x i ≤ 2 → ∀ y, y ≠ x → ∃ j, j ≠ i ∧ D y i = -D x j

private lemma narrow {N : I → ℕ} (size : Fintype.card I = 4) (cap : ∑ i, N i ≤ 8)
    (i : I) : ∃ j, j ≠ i ∧ N j ≤ 2 := by
  by_contra! h
  have b : (∑ _j ∈ univ.erase i, (3 : ℕ)) ≤ ∑ j ∈ univ.erase i, N j :=
    sum_le_sum fun j hj => h j (mem_erase.mp hj).1
  rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ i), card_univ, size] at b
  rw [← sum_erase_add _ _ (mem_univ i)] at cap
  omega

private lemma tight {N : I → ℕ} (size : Fintype.card I = 4) (cap : ∑ i, N i ≤ 8)
    (all : ∀ i, 2 ≤ N i) (i : I) : N i ≤ 2 := by
  have b : (∑ _j ∈ univ.erase i, (2 : ℕ)) ≤ ∑ j ∈ univ.erase i, N j :=
    sum_le_sum fun j _ => all j
  rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ i), card_univ, size] at b
  rw [← sum_erase_add _ _ (mem_univ i)] at cap
  omega

private lemma plus_everywhere {D : I → I → K} {N : I → I → ℕ}
    (size : Fintype.card I = 4) (q : Shape D N) (x : I) : ∃ i, D x i = 1 := by
  by_contra! no
  have low := tight size (q.cap x) (fun i => le_of_not_gt fun h => no i (q.gap x i h).1)
  have nm (y : I) (yx : y ≠ x) (i : I) : D y i ≠ -1 := by
    obtain ⟨j, _, e⟩ := q.right x i (low i) y yx
    exact fun h => no j (neg_injective (e.symm.trans h))
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (univ.erase x).card by
    rw [card_erase_of_mem (mem_univ x), card_univ, size]; decide)
  have yx := (mem_erase.mp hy).1
  have zero : ∀ a : K, a ≠ 1 → a ≠ -1 → a = 0 := by decide
  obtain ⟨i, hi⟩ : ∃ i, D y i = 1 := by
    by_contra! bad
    have z := q.row y
    simp [fun i => zero _ (bad i) (nm y yx i)] at z
  obtain ⟨j, ji, lowj⟩ := narrow size (q.cap y) i
  obtain ⟨u, uy, e⟩ := q.left y j lowj i ji.symm
  rw [hi] at e
  have ux : u = x := by by_contra ne; exact nm u ne j e
  subst u
  have rest : ∑ z ∈ (univ.erase x).erase y, D z j = 0 := by
    apply sum_eq_zero
    intro z hz
    obtain ⟨zy, h⟩ := mem_erase.mp hz
    obtain ⟨k, _, eq⟩ := q.right y j lowj z zy
    apply zero _ _ (nm z (mem_erase.mp h).1 j)
    intro p
    exact nm y yx k (neg_injective (by rw [← eq, p, neg_neg]))
  have c := q.col j
  rw [← sum_erase_add _ _ (mem_univ x), ← sum_erase_add _ _ hy, rest, zero_add, e] at c
  exact nm y yx j ((by decide : ∀ a : K, a + -1 = 1 → a = -1) _ c)

private lemma dichotomy {D : I → I → K} {N : I → I → ℕ}
    (size : Fintype.card I = 4) (q : Shape D N) (plus : ∀ i, ∃ y, D y i = 1) (x : I) :
    (∀ j, D x j = 1) ∨ (∃ i, D x i = 1 ∧ ∀ j, j ≠ i → D x j = -1) := by
  have high (i : I) (hi : D x i ≠ 1) (h : ∀ j, j ≠ i → D x j ≠ -1) : 2 < N x i := by
    by_contra! low
    obtain ⟨y, hy⟩ := plus i
    obtain ⟨j, ji, e⟩ := q.right x i low y (fun eq => hi (eq ▸ hy))
    exact h j ji (neg_injective (by rw [← e, hy, neg_neg]))
  have diff : (1 : K) ≠ -1 := by decide
  rcases triline size _ (q.row x) (plus_everywhere size q x) with h | ⟨i, hi, rest⟩ |
    ⟨i, hi, rest⟩ | h
  · exact .inl h
  · obtain ⟨j, ji, lo⟩ := narrow size (q.cap x) i
    exfalso
    apply (not_lt_of_ge lo) (high j (by rw [rest j ji]; decide) ?_)
    intro k _
    by_cases ki : k = i
    · rw [ki, hi]; exact diff
    rw [rest k ki]; decide
  · have all (k : I) : 2 ≤ N x k := by
      by_contra! low
      obtain ⟨e, f⟩ := q.gap x k low
      have ik : i ≠ k := fun eq => diff (e.symm.trans (eq ▸ hi))
      obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (univ.erase x).card by
        rw [card_erase_of_mem (mem_univ x), card_univ, size]; decide)
      obtain ⟨j, hj⟩ := card_pos.mp (show 0 < ((univ.erase k).erase i).card by
        rw [card_erase_of_mem (mem_erase.mpr ⟨ik, mem_univ i⟩),
          card_erase_of_mem (mem_univ k), card_univ, size]; decide)
      exact rest j (mem_erase.mp hj).1 ((f j (mem_erase.mp (mem_erase.mp hj).2).1 y
        (mem_erase.mp hy).1).trans ((f i ik y (mem_erase.mp hy).1).symm.trans hi))
    exact False.elim ((not_lt_of_ge (tight size (q.cap x) all i))
      (high i (by rw [hi]; exact diff.symm) rest))
  · exact .inr h

private lemma star_of_shape {D : I → I → K} {N : I → I → ℕ}
    (size : Fintype.card I = 4) (q : Shape D N)
    (p : Shape (fun i x => D x i) (fun i x => N x i)) :
    ∃ x i : I, ∀ y j, D y j = if y = x ∨ j = i then 1 else -1 := by
  have row := dichotomy size q (plus_everywhere size p)
  have col := dichotomy size p (plus_everywhere size q)
  have diff : (1 : K) ≠ -1 := by decide
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  have uniform (x : I) (hx : ∀ j, D x j = 1) (y : I) (yx : y ≠ x) :
      ¬ ∀ j, D y j = 1 := by
    intro hy
    obtain ⟨j, _, lo⟩ := narrow size (q.cap x) a
    obtain ⟨k, _, e⟩ := q.right x j lo y yx
    rw [hx, hy] at e
    exact diff e
  obtain ⟨x, hx⟩ : ∃ x, ∀ j, D x j = 1 := by
    by_cases has : ∃ x, ∀ j, D x j = 1
    · exact has
    have other (x : I) := (row x).resolve_left (fun h => has ⟨x,h⟩)
    obtain ⟨i, hi, rest⟩ := other a
    have lo : N a i ≤ 2 := by
      by_contra! gt
      have all (j : I) : 2 ≤ N a j := by
        by_cases ji : j = i
        · rw [ji]; omega
        exact le_of_not_gt fun h => diff ((q.gap a j h).1.symm.trans (rest j ji))
      exact (not_lt_of_ge (tight size (q.cap a) all i)) gt
    obtain ⟨j, hj⟩ := card_pos.mp (show 0 < (univ.erase i).card by
      rw [card_erase_of_mem (mem_univ i), card_univ, size]; decide)
    obtain ⟨y, hy⟩ := plus_everywhere size p j
    have yi : D y i = 1 := by
      by_cases ya : y = a
      · exact ya.symm ▸ hi
      obtain ⟨k, ki, e⟩ := q.right a i lo y ya
      rw [e, rest k ki, neg_neg]
    obtain ⟨l, _, r⟩ := other y
    have il : i = l := by by_contra ne; exact diff (yi.symm.trans (r i ne))
    exact False.elim (diff (hy.symm.trans (r j (il ▸ (mem_erase.mp hj).1))))
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (univ.erase x).card by
    rw [card_erase_of_mem (mem_univ x), card_univ, size]; decide)
  obtain ⟨i, hi, _⟩ := (row u).resolve_left (uniform x hx u (mem_erase.mp hu).1)
  have all : ∀ y, D y i = 1 := by
    rcases col i with h | ⟨y, _, r⟩
    · exact h
    have xy : x = y := by by_contra ne; exact diff ((hx i).symm.trans (r x ne))
    subst y
    exact False.elim (diff (hi.symm.trans (r u (mem_erase.mp hu).1)))
  refine ⟨x, i, ?_⟩
  intro y j
  split
  · rename_i h
    rcases h with h | h
    · exact h.symm ▸ hx j
    · exact h.symm ▸ all y
  · rename_i h
    obtain ⟨yx, ji⟩ := not_or.mp h
    obtain ⟨l, _, r⟩ := (row y).resolve_left (uniform x hx y yx)
    have il : i = l := by by_contra ne; exact diff ((all y).symm.trans (r i ne))
    subst l
    exact r j ji

/-- In rank four over the prime field, the only two-mark patterns compatible
with at most eight supported permutations are stars. -/
theorem nine_or_star
    (size : Fintype.card I = 4) (D : I → I → K)
    (row : ∀ x, ∑ i, D x i = 1) (col : ∀ i, ∑ x, D x i = 1) (S : Finset (Perm I))
    (cover : ∀ x i y j : I, x ≠ y → i ≠ j → D x j + D y i ≠ 0 →
      ∃ r ∈ S, r i = x ∧ r j = y)
    (exchange : ∀ r ∈ S, ∀ U : Finset I, 2 < U.card →
      ∃ t ∈ S, t ≠ r ∧ ∀ j ∉ U, t j = r j) :
    9 ≤ S.card ∨ ∃ x i : I, ∀ y j, D y j = if y = x ∨ j = i then 1 else -1 := by
  by_cases big : 9 ≤ S.card
  · exact .inl big
  right
  let F := fun x i => S.filter fun r => r i = x
  let N := fun x i => (F x i).card
  have small : S.card ≤ 8 := by omega
  have erased (i : I) : (univ.erase i).card = 3 := by
    rw [card_erase_of_mem (mem_univ i), card_univ, size]
  have hrow (x : I) : ∑ i, N x i ≤ 8 := by
    have eq (i : I) : F x i = S.filter fun r => r.symm x = i := by
      ext r
      simp only [F, mem_filter, symm_apply_eq, eq_comm (a := x)]
    unfold N
    simp only [eq, sum_card_fiberwise_eq_card_filter]
    exact (card_filter_le _ _).trans small
  have hcol (i : I) : ∑ x, N x i ≤ 8 := by
    unfold N F
    rw [sum_card_fiberwise_eq_card_filter]
    exact (card_filter_le _ _).trans small
  have gap (x i : I) (lo : N x i < 2) :
      D x i = 1 ∧ ∀ j, j ≠ i → ∀ y, y ≠ x → D x j = -D y i := by
    have cross (j : I) (ji : j ≠ i) (y : I) (yx : y ≠ x) : D x j = -D y i := by
      apply eq_neg_of_add_eq_zero_left
      by_contra h
      obtain ⟨r, hr, e, _⟩ := cover x i y j yx.symm ji.symm h
      obtain ⟨t, ht, ne, fix⟩ := exchange r hr (univ.erase i) (by rw [erased]; decide)
      have ti : t i = x := (fix i (notMem_erase i univ)).trans e
      exact (not_le_of_gt lo) (one_lt_card.mpr
        ⟨t, mem_filter.mpr ⟨ht,ti⟩, r, mem_filter.mpr ⟨hr,e⟩, ne⟩)
    refine ⟨?_, cross⟩
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (univ.erase x).card by rw [erased]; decide)
    have outside := sum_congr (s₁ := univ.erase i) (s₂ := univ.erase i)
      (f := D x) (g := fun _ => -D y i) rfl
      (fun j hj => cross j (mem_erase.mp hj).1 y (mem_erase.mp hy).1)
    have h := row x
    rw [← sum_erase_add _ _ (mem_univ i), outside, sum_const, erased, nsmul_eq_mul,
      Nat.cast_ofNat, show (3 : K) = 0 by decide, zero_mul, zero_add] at h
    exact h
  have left (x i : I) (lo : N x i ≤ 2) (j : I) (ji : j ≠ i) :
      ∃ y, y ≠ x ∧ D y i = -D x j := by
    by_contra! bad
    have bound : 3 ≤ N x i := by
      rw [← erased x]
      apply card_le_card_of_surjOn (fun r : Perm I => r j)
      intro y hy
      have yx := (mem_erase.mp hy).1
      obtain ⟨r, hr, e, f⟩ := cover x i y j yx.symm ji.symm
        (fun t => bad y yx (eq_neg_of_add_eq_zero_left ((add_comm _ _).trans t)))
      exact ⟨r, mem_filter.mpr ⟨hr,e⟩, f⟩
    omega
  have right (x i : I) (lo : N x i ≤ 2) (y : I) (yx : y ≠ x) :
      ∃ j, j ≠ i ∧ D y i = -D x j := by
    by_contra! bad
    have bound : 3 ≤ N x i := by
      rw [← erased i]
      apply card_le_card_of_surjOn (fun r : Perm I => r.symm y)
      intro j hj
      have ji := (mem_erase.mp hj).1
      obtain ⟨r, hr, e, f⟩ := cover x i y j yx.symm ji.symm
        (fun t => bad j ji (eq_neg_of_add_eq_zero_left ((add_comm _ _).trans t)))
      exact ⟨r, mem_filter.mpr ⟨hr,e⟩, r.symm_apply_eq.mpr f.symm⟩
    omega
  apply star_of_shape (D := D) (N := N) size ⟨row,col,hrow,gap,left,right⟩
  refine ⟨col, row, hcol, ?_, ?_, ?_⟩
  · intro i x lo
    refine ⟨(gap x i lo).1, ?_⟩
    intro y yx j ji
    rw [(gap x i lo).2 j ji y yx, neg_neg]
  · intro i x lo y yx
    obtain ⟨j, ji, e⟩ := right x i lo y yx
    exact ⟨j, ji, by rw [e, neg_neg]⟩
  · intro i x lo j ji
    obtain ⟨y, yx, e⟩ := left x i lo j ji
    exact ⟨y, yx, by rw [e, neg_neg]⟩

end Branching
