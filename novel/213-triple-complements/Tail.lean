import Matrix
open Finset
namespace Atlas213
variable {α : Type} [DecidableEq α]

theorem last_bound (s : Finset α) (hs : 10 ≤ s.card) (a : ℤ) (F : MatrixCounts α)
    (ok : Free s a F) : gain s F + cols s F ≤ budget s a := by
  have up : ∑ t ∈ s.powersetCard 3, cols t F ≤ ∑ _t ∈ s.powersetCard 3, (3*a+1) :=
    sum_le_sum ok.2
  rw [exchange,sum_const,nsmul_eq_mul,card_powersetCard,mul_comm _ (3*a+1)] at up
  apply le_trans _ up
  unfold gain cols
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro e he
  have b : 4 - (e.card:ℤ) ≤ (((s.powersetCard 3).filter (e ⊆ ·)).card:ℤ) := by
    by_cases h : e.card ≤ 3
    · rw [extensions s e (mem_powerset.mp he) h]
      have : e.card = 0 ∨ e.card = 1 ∨ e.card = 2 ∨ e.card = 3 := by omega
      have t := Nat.choose_le_choose (3-e.card) (show 4-e.card ≤ s.card-e.card by omega)
      rcases this with k|k|k|k <;> rw [k] at t ⊢ <;> norm_num [Nat.choose] at t ⊢ <;> omega
    · omega
  linarith only [mul_le_mul_of_nonneg_right b (ok.1 e)]

theorem last_build (s : Finset α) (hs : 10 ≤ s.card) (a : ℤ) (ha : 0 ≤ a)
    (n : ℤ) (hn : budget s a ≤ n) :
    ∃ F : MatrixCounts α, Free s a F ∧ cols s F = n ∧ gain s F = budget s a - n := by
  obtain ⟨e,sub,sz⟩ := exists_subset_card_eq (show 4 ≤ s.card by omega)
  let F := fun t : Finset α =>
    (if t.card = 3 then 3*a+1 else 0) + (if t = e then n-budget s a else 0)
  have nn (t) : 0 ≤ F t := by unfold F; split_ifs <;> omega
  refine ⟨F,⟨nn,?_⟩,?_,?_⟩
  · intro t ht
    obtain ⟨_,k⟩ := mem_powersetCard.mp ht
    unfold cols
    rw [sum_eq_single t]
    · have ne : t ≠ e := by rintro rfl; omega
      simp [F,k,ne]
    · intro u hu hne
      have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hu,hne⟩)
      have ne : u ≠ e := by rintro rfl; omega
      simp [F,ne,show u.card ≠ 3 by omega]
    · simp
  · unfold cols F
    rw [sum_add_distrib, layer s 3 (fun _ => 3*a+1),sum_const,nsmul_eq_mul,card_powersetCard]
    simp [sub,budget,mul_comm]
  · unfold gain
    have eq (t : Finset α) :
        (3 - (t.card:ℤ)) * F t = if t = e then budget s a - n else 0 := by
      by_cases h : t = e
      · subst t; norm_num [F,sz]
      by_cases k : t.card = 3
      · norm_num [F,k,h]
      · simp [F,k,h]
    simp_rw [eq]
    simp [sub]

end Atlas213
