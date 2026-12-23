module

public import Erdos589Midpoint

/-! A fixed-size sampling criterion for the planar extremum. -/

@[expose] public section
open Finset EuclideanGeometry
open scoped Classical
namespace Erdos589

namespace Sample

variable {α : Type} [DecidableEq α] {S : Finset α} {k l : ℕ}

noncomputable def inside (B : Finset (Finset α)) (U : Finset α) :=
  B.filter fun e => e ⊆ U

/-- Count incidences by first fixing a forbidden set, then choosing
the remaining points of the sample without replacement. -/
lemma count (B : Finset (Finset α)) (hb : B ⊆ S.powersetCard k) (l : ℕ) :
    ∑ U ∈ S.powersetCard l, (inside B U).card ≤ B.card * (S.card-k).choose (l-k) := by
  have bound (e) (he : e ∈ B) :
      ((S.powersetCard l).filter fun U => e ⊆ U).card ≤ (S.card-k).choose (l-k) := by
    obtain ⟨hes,hek⟩ := mem_powersetCard.mp (hb he)
    rw [← hek, ← card_sdiff_of_subset hes, ← card_powersetCard]
    apply card_le_card_of_injOn (fun U => U \ e)
    · intro U hu
      obtain ⟨hl,heU⟩ := mem_filter.mp hu
      obtain ⟨hus,hul⟩ := mem_powersetCard.mp hl
      exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff hus Subset.rfl,
        (card_sdiff_of_subset heU).trans (by rw [hul])⟩
    · intro U hu V hv heq
      have hu' := (mem_filter.mp hu).2
      have hv' := (mem_filter.mp hv).2
      exact (sdiff_union_of_subset hu').symm.trans
        ((congrArg (fun W => W ∪ e) heq).trans (sdiff_union_of_subset hv'))
  calc
    _ = ∑ e ∈ B, ((S.powersetCard l).filter fun U => e ⊆ U).card := by
      simp only [inside, card_filter]
      rw [sum_comm]
    _ ≤ _ := by simpa using sum_le_card_nsmul B _ _ bound

/-- Pay at most one vertex per surviving forbidden set. -/
lemma clean {B : Finset (Finset α)} (hp : ∀ e ∈ B, e.Nonempty) (U : Finset α) :
    ∃ T ⊆ U, U.card ≤ T.card + (inside B U).card ∧ ∀ e ∈ B, ¬ e ⊆ T := by
  let pick := fun e : ↥(inside B U) => (hp e.val (mem_filter.mp e.property).1).choose
  let D := (inside B U).attach.image pick
  refine ⟨U \ D,sdiff_subset,?_,?_⟩
  · have hsub : U ⊆ U \ D ∪ D := by
      intro a ha
      by_cases h : a ∈ D
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_sdiff.mpr ⟨ha,h⟩)
    have hd : D.card ≤ (inside B U).card := card_image_le.trans (by simp)
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hd _))
  · intro e he hsub
    have hi : e ∈ inside B U := mem_filter.mpr ⟨he,hsub.trans sdiff_subset⟩
    have h : pick ⟨e,hi⟩ ∈ e := (hp e he).choose_spec
    exact (mem_sdiff.mp (hsub h)).2 (mem_image.mpr ⟨⟨e,hi⟩,mem_attach _ _,rfl⟩)

theorem alter {B D : Finset (Finset α)} {t n : ℕ}
    (hb : B ⊆ S.powersetCard k) (hd : D ⊆ S.powersetCard t)
    (hk : 0 < k) (ht : 0 < t) (hn : n ≤ l) (hl : l ≤ S.card)
    (h : B.card * (S.card-k).choose (l-k) + D.card * (S.card-t).choose (l-t) <
      S.card.choose l * (l+1-n)) :
    ∃ T ⊆ S, T.card = n ∧ ∀ e ∈ B ∪ D, ¬ e ⊆ T := by
  let L := S.powersetCard l
  let cost := fun U => (inside B U).card + (inside D U).card
  have hsum : ∑ U ∈ L, cost U < L.card * (l+1-n) := by
    unfold L cost
    rw [sum_add_distrib,card_powersetCard]
    exact lt_of_le_of_lt (Nat.add_le_add (count B hb l) (count D hd l)) h
  obtain ⟨U,hu,hmin⟩ := exists_min_image L cost (by
    obtain ⟨U,hu,hc⟩ := exists_subset_card_eq hl
    exact ⟨U,mem_powersetCard.mpr ⟨hu,hc⟩⟩)
  have hcost : cost U < l+1-n := by
    by_contra! hle
    apply hsum.not_ge
    calc
      _ = ∑ _V ∈ L, (l+1-n) := by simp
      _ ≤ _ := sum_le_sum fun V hv => hle.trans (hmin V hv)
  have hp : ∀ e ∈ B ∪ D, e.Nonempty := by
    intro e he
    apply card_pos.mp
    rcases mem_union.mp he with h'|h'
    · rwa [(mem_powersetCard.mp (hb h')).2]
    · rwa [(mem_powersetCard.mp (hd h')).2]
  obtain ⟨V,hv,hc,hgood⟩ := clean hp U
  have hle : (inside (B ∪ D) U).card ≤ cost U := by
    unfold inside cost
    rw [filter_union]
    exact card_union_le _ _
  obtain ⟨hus,hul⟩ := mem_powersetCard.mp hu
  obtain ⟨T,hT,he⟩ := exists_subset_card_eq (show n ≤ V.card by omega)
  exact ⟨T,hT.trans (hv.trans hus),he,fun e he' hs => hgood e he' (hs.trans hT)⟩

end Sample

noncomputable def fours (S : Finset ℝ²) :=
  (S.powersetCard 4).filter fun e : Finset ℝ² => Collinear ℝ (e : Set ℝ²)

noncomputable def freeSets (S : Finset ℝ²) (t : ℕ) :=
  (S.powersetCard t).filter fun e : Finset ℝ² => NonCollinearFor 3 (e : Set ℝ²)

/-- One inequality on the ambient set suffices. Both kinds of forbidden
sets are charged before removing any point. -/
theorem sample_upper (S : Finset ℝ²) {t l n : ℕ}
    (ht : 0 < t) (hn : n ≤ l) (hl : l ≤ S.card)
    (h : (fours S).card * (S.card-4).choose (l-4) +
      (freeSets S t).card * (S.card-t).choose (l-t) <
      S.card.choose l * (l+1-n)) :
    ∃ T ⊆ S, T.card = n ∧ NonCollinearFor 4 (T : Set ℝ²) ∧
      Capped T (t-1) ∧ g n < t := by
  obtain ⟨T,hts,hc,hgood⟩ := Sample.alter (S := S) (B := fours S) (D := freeSets S t)
    (filter_subset _ _) (filter_subset _ _) (by decide : 0 < 4) ht hn hl h
  have h4 : NonCollinearFor 4 (T : Set ℝ²) := by
    intro A ha hf hcard hcol
    have hs : hf.toFinset ⊆ T := fun _ hx => mem_coe.mp (ha (hf.mem_toFinset.mp hx))
    refine hgood hf.toFinset (mem_union_left _ (mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨hs.trans hts,?_⟩,?_⟩)) hs
    · rwa [← Set.ncard_eq_toFinset_card A hf]
    · rwa [Set.Finite.coe_toFinset]
  have hb : Capped T (t-1) := by
    intro I hi h3
    by_contra! hlt
    obtain ⟨J,hj,hjc⟩ := exists_subset_card_eq (show t ≤ I.card by omega)
    refine hgood J (mem_union_right _ (mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨hj.trans (hi.trans hts),hjc⟩,?_⟩)) (hj.trans hi)
    exact fun A ha => h3 A (ha.trans (coe_subset.mpr hj))
  refine ⟨T,hts,hc,h4,hb,?_⟩
  let A : Set ℕ := {m | m ≤ n ∧ ∀ U : Finset ℝ², U.card = n →
    NonCollinearFor 4 (U : Set ℝ²) →
    ∃ I ⊆ U, I.card = m ∧ NonCollinearFor 3 (I : Set ℝ²)}
  have ha : A.Nonempty := by
    refine ⟨0, Nat.zero_le _, fun U _ _ => ⟨∅, empty_subset _, rfl, ?_⟩⟩
    intro B hB _ hc' _
    have he : B = ∅ := Set.eq_empty_of_subset_empty (by simpa using hB)
    simp [he] at hc'
  have hg : g n ∈ A := Nat.sSup_mem ha ⟨n, fun _ h' => h'.1⟩
  obtain ⟨I,hi,hic,h3⟩ := hg.2 T hc h4
  have := hb I hi h3
  omega

#print axioms sample_upper

end Erdos589
