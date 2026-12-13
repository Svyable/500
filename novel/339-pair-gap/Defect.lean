module

public import Hall

@[expose] public section

namespace MatchingGap.Hall
open Finset Frame
open scoped Classical

variable {T : Edge} {x y k : ℕ} {A U S : Layer}

private theorem two {a b c : Edge} {p q : ℕ}
    (ab : Disjoint a b) (ac : Disjoint a c) (bc : Disjoint b c)
    (pb : p ∉ b) (pc : p ∉ c) (qa : q ∉ a) (qc : q ∉ c) (ne : p ≠ q) :
    flag (insert p a ∈ A) + flag (insert q b ∈ A) ≤ 2 - flag (Safe A c) := by
  have z (ha : insert p a ∈ A) (hb : insert q b ∈ A) (s : Safe A c) : False :=
    s _ ha _ hb (extend_apart ab pb qa ne) (disjoint_insert_left.mpr ⟨pc,ac⟩)
      (disjoint_insert_left.mpr ⟨qc,bc⟩)
  unfold flag
  split_ifs <;> first | omega | tauto

/-- The complement of a safe core supports at most half of its r-sets.
Averaging gives an unconditional nonnegative allowance for Hall defects. -/
theorem safe_count (size : T.card = 3*(k+1)+2) (sub : A ⊆ T.powersetCard (k+2)) :
    A.card + (avail T (k+1) A).card ≤ 2 * T.card.choose (k+1) := by
  have z := tail_average size (fun e => flag (e ∈ A)) (fun c => 2 - flag (Safe A c)) (by
    intro a b c p q h _ _ _ _ _
    have hp := h.pfree
    have hq := h.qfree
    simp only [mem_union,not_or] at hp hq
    have := two (A := A) h.ab h.ac h.bc hp.1.2 hp.2 hq.1.1 hq.2 h.diff
    have := two (A := A) h.bc h.ab.symm h.ac.symm hp.2 hp.1.1 hq.1.2 hq.1.1 h.diff
    have := two (A := A) h.ac.symm h.bc.symm h.ab hp.1.1 hp.1.2 hq.2 hq.1.2 h.diff
    omega)
  have cnt : (∑ e ∈ T.powersetCard (k+2), flag (e ∈ A)) = A.card := by
    have h : (T.powersetCard (k+2)).filter (· ∈ A) = A := by
      ext e
      exact mem_filter.trans (and_iff_right_of_imp (fun h => sub h))
    have w := sum_boole (R := ℕ) (· ∈ A) (T.powersetCard (k+2))
    rw [Nat.cast_id,h] at w
    refine Eq.trans ?_ w
    apply sum_congr rfl
    intro e _
    by_cases he : e ∈ A <;> simp [flag,he]
  have cnt' : (∑ c ∈ T.powersetCard (k+1), flag (Safe A c)) = (avail T (k+1) A).card := by
    simp only [avail,flag,sum_boole,Nat.cast_id]
  rw [← cnt,← cnt']
  refine (Nat.add_le_add_right z _).trans ?_
  rw [← sum_add_distrib]
  have aux (c : Edge) : 2 - flag (Safe A c) + flag (Safe A c) = 2 :=
    Nat.sub_add_cancel ((flag_le _).trans (by decide))
  simp_rw [aux]
  simp [Nat.mul_comm]

def target (k : ℕ) := (3*(k+2)+1).choose (k+2) - (3*(k+2)-1).choose (k+2)

theorem target_eq (size : T.card = 3*(k+1)+2) :
    target k = 2 * T.card.choose (k+1) + T.card.choose k := by
  unfold target
  rw [show 3*(k+2)+1 = T.card+2 by omega, show 3*(k+2)-1 = T.card by omega,
    Nat.choose_succ_succ',Nat.choose_succ_succ',Nat.choose_succ_succ']
  rw [show k+1+1 = k+2 by rfl]
  omega

theorem start_le (size : T.card = 3*(k+1)+2) (sub : A ⊆ T.powersetCard (k+2)) :
    start T k A ≤ target k := by
  rw [target_eq size]
  apply Nat.add_le_add (safe_count size sub)
  exact (card_le_card (filter_subset _ _)).trans (card_powersetCard _ _).le

/-- An exact test for all completions of A, with no preliminary size check. -/
theorem sharp (hx : x ∉ T) (hy : y ∉ T) (ne : x ≠ y)
    (size : T.card = 3*(k+1)+2) (sub : A ⊆ T.powersetCard (k+2)) :
    Bound T x y k A (target k) ↔
    Assignment (avail T (k+1) A) A (target k - start T k A) := by
  rw [bound_iff_assignment hx hy ne size sub,and_iff_right (start_le size sub)]

/-- All ranks r=k+2. The right side involves only arbitrary r-uniform
families on 3r-1 vertices and systems of distinct representatives. -/
theorem layer_iff (hx : x ∉ T) (hy : y ∉ T) (ne : x ≠ y)
    (size : T.card = 3*(k+1)+2) :
    (∀ F : Edge → Prop, Free F (insert x (insert y T)) (k+2) →
      (takeLayer (insert x (insert y T)) (k+2) F).card ≤ target k) ↔
    ∀ B ⊆ T.powersetCard (k+2),
      Assignment (avail T (k+1) B) B (target k - start T k B) := by
  constructor
  · exact fun h _ sub => (sharp hx hy ne size sub).mp (fun F hf _ => h F hf)
  · intro h F hf
    have sub : takeLayer T (k+2) F ⊆ T.powersetCard (k+2) := filter_subset _ _
    exact (sharp hx hy ne size sub).mpr (h _ sub) F hf rfl

end MatchingGap.Hall
