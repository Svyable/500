import Charge

open Finset
namespace Atlas213
variable {α : Type} [DecidableEq α]

/-- F e columns have zero set e. Only subsets of the row set s are read. -/
abbrev MatrixCounts (α : Type) := Finset α → ℤ

def cols (s : Finset α) (F : MatrixCounts α) := ∑ e ∈ s.powerset, F e
def ones (s : Finset α) (F : MatrixCounts α) :=
  ∑ e ∈ s.powerset, ((s.card:ℤ) - e.card) * F e
def gain (s : Finset α) (F : MatrixCounts α) :=
  ∑ e ∈ s.powerset, (3 - (e.card:ℤ)) * F e

/-- At most 3a+1 columns are all ones off any triple of rows. -/
def Free (s : Finset α) (a : ℤ) (F : MatrixCounts α) : Prop :=
  (∀ e, 0 ≤ F e) ∧ ∀ t ∈ s.powersetCard 3, cols t F ≤ 3*a+1

def base (s : Finset α) (a : ℤ) : ℤ := a * s.card.choose 2
def peak (s : Finset α) (a : ℤ) : ℤ := base s a + (s.card:ℤ)/2
def budget (s : Finset α) (a : ℤ) : ℤ := (3*a+1) * s.card.choose 3

omit [DecidableEq α] in
theorem count_ones (s : Finset α) (F : MatrixCounts α) :
    ones s F = ((s.card:ℤ)-3)*cols s F + gain s F := by
  unfold ones cols gain
  rw [mul_sum,← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

omit [DecidableEq α] in
theorem layer (s : Finset α) (k : ℕ) (F : MatrixCounts α) :
    (∑ e ∈ s.powerset, if e.card = k then F e else 0) = ∑ e ∈ s.powersetCard k, F e := by
  rw [powersetCard_eq_filter,sum_filter]

omit [DecidableEq α] in
theorem singles (s : Finset α) (F : MatrixCounts α) :
    (∑ e ∈ s.powerset, if e.card = 1 then F e else 0) = ∑ i ∈ s, F {i} := by
  rw [layer,powersetCard_one,sum_map]
  rfl

omit [DecidableEq α] in
theorem small (s : Finset α) (F : MatrixCounts α) (nn : ∀ e, 0 ≤ F e) :
    gain s F ≤ 3*F ∅ + 2*(∑ i ∈ s, F {i}) + pairs s F ∧
    gain s F ≤ cols s F + 2*F ∅ + (∑ i ∈ s, F {i}) := by
  have h : (∑ e ∈ s.powerset, if e.card = 0 then F e else 0) = F ∅ := by
    rw [layer,powersetCard_zero,sum_singleton]
  have h2 : (∑ e ∈ s.powerset, if e.card = 2 then F e else 0) = pairs s F := layer _ _ _
  unfold gain cols
  rw [← h,← singles,← h2]
  simp only [mul_sum,← sum_add_distrib]
  constructor <;> apply sum_le_sum <;> intro e _
  all_goals
    have he := nn e
    by_cases l : e.card = 0
    · solve | norm_num [l] | norm_num [l]; linarith
    by_cases m : e.card = 1
    · solve | norm_num [m] | norm_num [m]; linarith
    by_cases n : e.card = 2
    · norm_num [n]
    simp only [ite_eq_right l,ite_eq_right m,ite_eq_right n]
    have := mul_nonpos_of_nonpos_of_nonneg (show 3-(e.card:ℤ) ≤ 0 by omega) he
    linarith

omit [DecidableEq α] in
theorem cols_three (t : Finset α) (ht : t.card = 3) (F : MatrixCounts α) :
    cols t F = F ∅ + (∑ i ∈ t, F {i}) + pairs t F + F t := by
  have z : (∑ e ∈ t.powerset, if e.card = 0 then F e else 0) = F ∅ := by
    rw [layer,powersetCard_zero,sum_singleton]
  have e3 : (∑ e ∈ t.powerset, if e.card = 3 then F e else 0) = F t := by
    rw [layer, ← ht, powersetCard_self,sum_singleton]
  have e2 : (∑ e ∈ t.powerset, if e.card = 2 then F e else 0) = pairs t F := layer _ _ _
  unfold cols
  rw [← z, ← singles, ← e2, ← e3, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  have := card_le_card (mem_powerset.mp he)
  have : e.card = 0 ∨ e.card = 1 ∨ e.card = 2 ∨ e.card = 3 := by omega
  rcases this with h|h|h|h <;> simp [h]

/-- Count the triples that contain a prescribed zero set. -/
theorem extensions (s e : Finset α) (he : e ⊆ s) (le : e.card ≤ 3) :
    ((s.powersetCard 3).filter (e ⊆ ·)).card = (s.card-e.card).choose (3-e.card) := by
  rw [← card_sdiff_of_subset he, ← card_powersetCard]
  apply card_bij (fun t _ => t \ e)
  · intro t ht
    obtain ⟨ht,sub⟩ := mem_filter.mp ht
    obtain ⟨ts,sz⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff ts (Subset.refl _), by rw [card_sdiff_of_subset sub,sz]⟩
  · intro t ht u hu eq
    rw [← sdiff_union_of_subset (mem_filter.mp ht).2,eq,sdiff_union_of_subset (mem_filter.mp hu).2]
  · intro u hu
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hu
    have dj : Disjoint u e := disjoint_left.mpr (fun _ h => (mem_sdiff.mp (sub h)).2)
    refine ⟨u ∪ e,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset
      (sub.trans sdiff_subset) he,?_⟩,subset_union_right⟩,?_⟩
    · rw [card_union_of_disjoint dj,sz]; omega
    · exact union_sdiff_cancel_right dj

theorem exchange (s : Finset α) (F : MatrixCounts α) :
    ∑ t ∈ s.powersetCard 3, cols t F =
    ∑ e ∈ s.powerset, ((((s.powersetCard 3).filter (e ⊆ ·)).card:ℤ) * F e) := by
  calc
    _ = ∑ t ∈ s.powersetCard 3, ∑ e ∈ s.powerset, if e ⊆ t then F e else 0 := by
      apply sum_congr rfl
      intro t ht
      rw [← sum_filter]
      have sub := (mem_powersetCard.mp ht).1
      have eq : s.powerset.filter (· ⊆ t) = t.powerset := by
        ext e
        simp only [mem_filter,mem_powerset]
        exact ⟨And.right, fun h => ⟨h.trans sub,h⟩⟩
      rw [eq]; rfl
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      rw [← sum_filter, sum_const, nsmul_eq_mul]

end Atlas213
