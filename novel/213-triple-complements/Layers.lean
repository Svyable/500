import Matrix
open Finset
namespace Atlas213

private theorem diag (d j : ℕ) : 1+d*j ≤ (d+j).choose j := by
  induction j generalizing d with
  | zero => simp
  | succ j ih =>
    induction d with
    | zero => simp
    | succ d h =>
      rw [show d+1+(j+1) = (d+(j+1)).succ by omega, Nat.choose_succ_succ]
      have u := ih (d+1)
      rw [show d+1+j = d+(j+1) by omega] at u
      nlinarith

variable {α : Type} [DecidableEq α]
theorem extK (k : ℕ) (s e : Finset α) (he : e ⊆ s) (le : e.card ≤ k) :
    ((s.powersetCard k).filter (e ⊆ ·)).card = (s.card-e.card).choose (k-e.card) := by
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

theorem exchangeK (k : ℕ) (s : Finset α) (F : MatrixCounts α) :
    ∑ t ∈ s.powersetCard k, cols t F =
    ∑ e ∈ s.powerset, ((((s.powersetCard k).filter (e ⊆ ·)).card:ℤ) * F e) := by
  calc
    _ = ∑ t ∈ s.powersetCard k, ∑ e ∈ s.powerset, if e ⊆ t then F e else 0 := by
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

end Atlas21k
def Feasible (s : Finset α) (k : ℕ) (b : ℤ) (F : MatrixCounts α) :=
  (∀ e, 0 ≤ F e) ∧ ∀ t ∈ s.powersetCard k, cols t F ≤ b

omit [DecidableEq α] in
theorem incidence (s : Finset α) (k : ℕ) (hk : k < s.card)
    (b : ℤ) (F : MatrixCounts α) (ok : Feasible s k b F)
    (d : ℤ) (hd : 1 ≤ d) (h : d ≤ (s.card:ℤ)-k) :
    d*(ones s F - ((s.card:ℤ)-k)*cols s F) + cols s F ≤ b * s.card.choose k := by
  classical
  have up : ∑ t ∈ s.powersetCard k, cols t F ≤ ∑ _t ∈ s.powersetCard k, b :=
    sum_le_sum ok.2
  rw [exchangeK,sum_const,nsmul_eq_mul,card_powersetCard,mul_comm _ b] at up
  apply le_trans _ up
  unfold ones cols
  rw [mul_sum,← sum_sub_distrib,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro e he
  have l : 1 + d*((k:ℤ)-e.card) ≤ (((s.powersetCard k).filter (e ⊆ ·)).card:ℤ) := by
    by_cases u : e.card ≤ k
    · rw [extK k s e (mem_powerset.mp he) u]
      have z := Int.ofNat_le.mpr (diag (s.card-k) (k-e.card))
      rw [show s.card-k+(k-e.card) = s.card-e.card by omega] at z
      push_cast [Nat.cast_sub u,Nat.cast_sub hk.le] at z
      exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_right h (by omega)) _) z
    · have := mul_le_mul_of_nonneg_left (show (k:ℤ)-e.card ≤ -1 by omega) (show 0 ≤ d by omega)
      omega
  linarith only [mul_le_mul_of_nonneg_right l (ok.1 e)]

def level (s : Finset α) (k : ℕ) (P : MatrixCounts α) :=
  ∑ e ∈ s.powersetCard k, P e

theorem usage (s : Finset α) (k : ℕ) (hk : k+1 < s.card) (P : MatrixCounts α) :
    ∑ t ∈ s.powersetCard (k+1), level t k P = ((s.card:ℤ)-k)*level s k P := by
  let f := fun e : Finset α => if e.card = k then P e else 0
  have h (t : Finset α) : cols t f = level t k P := layer _ _ _
  simp_rw [← h]
  rw [exchangeK]
  unfold cols
  rw [mul_sum]
  apply sum_congr rfl
  intro e he
  by_cases eq : e.card = k
  · rw [extK _ s e (mem_powerset.mp he) (by omega),eq,show k+1-k = 1 by omega,
      Nat.choose_one_right,Nat.cast_sub (by omega)]
  · simp [f,eq]

omit [DecidableEq α] in
theorem weigh (s : Finset α) (k : ℕ) (P : MatrixCounts α) :
    ∑ e ∈ s.powerset, ((s.card:ℤ)-e.card)*(if e.card = k then P e else 0) =
      ((s.card:ℤ)-k)*level s k P := by
  unfold level
  rw [← layer,mul_sum]
  apply sum_congr rfl
  intro e _
  split <;> simp_all

end Atlas213
