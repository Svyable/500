module

public import Compress

@[expose] public section

namespace MatchingGap.Hall
open Finset Frame
open scoped Classical

variable {T : Edge} {x y k : ℕ} {A : Layer}

/-- The (r-1)-sets complementary to unions of two disjoint tail edges. -/
noncomputable def blocked (T : Edge) (k : ℕ) (A : Layer) :=
  T.powersetCard (k+1) \ avail T (k+1) A

noncomputable def lower (T : Edge) (k : ℕ) (Z : Layer) :=
  (T.powersetCard k).filter fun d => ∃ u ∈ Z, d ⊆ u

theorem blocked_iff {u : Edge} (size : T.card = 3*(k+1)+2)
    (sub : A ⊆ T.powersetCard (k+2)) :
    u ∈ blocked T k A ↔ ∃ a ∈ A, ∃ b ∈ A, Disjoint a b ∧ u = T \ (a ∪ b) := by
  have count {a b : Edge} (ha : a ∈ A) (hb : b ∈ A) (ab : Disjoint a b) :
      (T \ (a ∪ b)).card = k+1 := by
    obtain ⟨ta,ca⟩ := mem_powersetCard.mp (sub ha)
    obtain ⟨tb,cb⟩ := mem_powersetCard.mp (sub hb)
    rw [card_sdiff_of_subset (union_subset ta tb),card_union_of_disjoint ab]
    omega
  constructor
  · intro h
    obtain ⟨hu,ns⟩ := mem_sdiff.mp h
    have no : ¬ Safe A u := fun s => ns (mem_filter.mpr ⟨hu,s⟩)
    unfold Safe at no
    push Not at no
    obtain ⟨a,ha,b,hb,ab,au,bu,_⟩ := no
    obtain ⟨tu,cu⟩ := mem_powersetCard.mp hu
    exact ⟨a,ha,b,hb,ab,eq_of_subset_of_card_le (subset_sdiff.mpr
      ⟨tu,(disjoint_union_left.mpr ⟨au,bu⟩).symm⟩) ((count ha hb ab).trans cu.symm).le⟩
  · rintro ⟨a,ha,b,hb,ab,rfl⟩
    have d : Disjoint (a ∪ b) (T \ (a ∪ b)) := disjoint_sdiff
    exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset,count ha hb ab⟩,
      fun h => (mem_filter.mp h).2 a ha b hb ab (disjoint_union_left.mp d).1
        (disjoint_union_left.mp d).2⟩

theorem shadow_eq (size : T.card = 3*(k+1)+2) (sub : A ⊆ T.powersetCard (k+2)) :
    lower T k (blocked T k A) = T.powersetCard k \ avail T k A := by
  ext d
  constructor
  · intro h
    obtain ⟨hd,u,hu,du⟩ := mem_filter.mp h
    obtain ⟨a,ha,b,hb,ab,rfl⟩ := (blocked_iff size sub).mp hu
    obtain ⟨ad,bd⟩ := disjoint_union_left.mp (disjoint_of_subset_right du disjoint_sdiff)
    exact mem_sdiff.mpr ⟨hd,fun z => (mem_filter.mp z).2 a ha b hb ab ad bd⟩
  · intro h
    obtain ⟨hd,ns⟩ := mem_sdiff.mp h
    have no : ¬ Safe A d := fun s => ns (mem_filter.mpr ⟨hd,s⟩)
    unfold Safe at no
    push Not at no
    obtain ⟨a,ha,b,hb,ab,ad,bd,_⟩ := no
    exact mem_filter.mpr ⟨hd,_,(blocked_iff size sub).mpr ⟨a,ha,b,hb,ab,rfl⟩,
      subset_sdiff.mpr ⟨(mem_powersetCard.mp hd).1,(disjoint_union_left.mpr ⟨ad,bd⟩).symm⟩⟩

theorem count_identity (size : T.card = 3*(k+1)+2) (sub : A ⊆ T.powersetCard (k+2)) :
    total T k A + 2*(blocked T k A).card + (lower T k (blocked T k A)).card =
      target k + A.card := by
  have part (j : ℕ) : (T.powersetCard j \ avail T j A).card + (avail T j A).card =
      T.card.choose j := by
    have le : avail T j A ⊆ T.powersetCard j := filter_subset _ _
    rw [card_sdiff_of_subset le,Nat.sub_add_cancel (card_le_card le),card_powersetCard]
  rw [shadow_eq size sub,target_eq size]
  have := part k
  have := part (k+1)
  unfold total start blocked
  omega

/-- The only remaining inequality, expressed on a single tail layer. -/
theorem shadow_iff (hx : x ∉ T) (hy : y ∉ T) (ne : x ≠ y)
    (size : T.card = 3*(k+1)+2) :
    (∀ F : Edge → Prop, Free F (insert x (insert y T)) (k+2) →
      (takeLayer (insert x (insert y T)) (k+2) F).card ≤ target k) ↔
    ∀ B ⊆ T.powersetCard (k+2), ClosedTail T k B →
      B.card ≤ 2*(blocked T k B).card + (lower T k (blocked T k B)).card := by
  rw [closed_iff hx hy ne size]
  constructor <;> intro h B sub cl <;> have := count_identity size sub <;> have := h B sub cl <;> omega

theorem safe_mono {u v : Edge} (h : Safe A u) (uv : u ⊆ v) : Safe A v :=
  fun a ha b hb ab av bv => h a ha b hb ab
    (disjoint_of_subset_right uv av) (disjoint_of_subset_right uv bv)

/-- The double extensions also form a matching-free family, two ranks down. -/
theorem lower_free (size : T.card = 3*(k+1)+2) (cl : ClosedTail T k A) :
    Free (Safe A) T k := by
  intro a b c sa sb sc fa fb fc ab ac bc
  obtain ⟨ta,ca⟩ := mem_powersetCard.mp sa
  obtain ⟨tb,cb⟩ := mem_powersetCard.mp sb
  obtain ⟨tc,cc⟩ := mem_powersetCard.mp sc
  let D := T \ (a ∪ b ∪ c)
  have z : D.card = 5 := by
    unfold D
    rw [card_sdiff_of_subset (union_subset (union_subset ta tb) tc),
      card_union_of_disjoint (disjoint_union_left.mpr ⟨ac,bc⟩),card_union_of_disjoint ab]
    omega
  obtain ⟨p,hp,q,hq,pq⟩ := one_lt_card.mp (show 1 < D.card by omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < ((D.erase p).erase q).card by
    rw [card_erase_of_mem (mem_erase.mpr ⟨pq.symm,hq⟩),card_erase_of_mem hp,z]; decide)
  obtain ⟨jq,hj'⟩ := mem_erase.mp hj
  obtain ⟨jp,hj''⟩ := mem_erase.mp hj'
  simp only [D,mem_sdiff,mem_union,not_or] at hp hq hj''
  exact safe_free size cl (insert p a) (insert q b) (insert j c)
    (mem_powersetCard.mpr ⟨insert_subset hp.1 ta,by rw [card_insert_of_notMem hp.2.1.1,ca]⟩)
    (mem_powersetCard.mpr ⟨insert_subset hq.1 tb,by rw [card_insert_of_notMem hq.2.1.2,cb]⟩)
    (mem_powersetCard.mpr ⟨insert_subset hj''.1 tc,by rw [card_insert_of_notMem hj''.2.2,cc]⟩)
    (safe_mono fa (subset_insert _ _)) (safe_mono fb (subset_insert _ _))
    (safe_mono fc (subset_insert _ _))
    (extend_apart ab hp.2.1.2 hq.2.1.1 pq)
    (extend_apart ac hp.2.2 hj''.2.1.1 jp.symm)
    (extend_apart bc hq.2.2 hj''.2.1.2 jq.symm)


/-- Separate the lower-rank bound from an estimate involving just A
and the complements of its disjoint pairs. Both inputs are explicit. -/
theorem rank_step (hx : x ∉ T) (hy : y ∉ T) (ne : x ≠ y)
    (size : T.card = 3*(k+1)+2)
    (smaller : ∀ P : Edge → Prop, Free P T k →
      (takeLayer T k P).card ≤ T.card.choose k - (T.card-2).choose k)
    (estimate : ∀ B ⊆ T.powersetCard (k+2), ClosedTail T k B →
      B.card ≤ 2*(blocked T k B).card + (T.card-2).choose k) :
    ∀ F : Edge → Prop, Free F (insert x (insert y T)) (k+2) →
      (takeLayer (insert x (insert y T)) (k+2) F).card ≤ target k := by
  apply (shadow_iff hx hy ne size).mpr
  intro B sub cl
  have lo := smaller _ (lower_free size cl)
  change (avail T k B).card ≤ _ at lo
  have mono : (T.card-2).choose k ≤ T.card.choose k := Nat.choose_le_choose k (by omega)
  have le : avail T k B ⊆ T.powersetCard k := filter_subset _ _
  rw [shadow_eq size sub,card_sdiff_of_subset le,card_powersetCard]
  have := estimate B sub cl
  omega

end MatchingGap.Hall
