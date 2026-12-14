import Upper
open Finset
namespace Atlas213

private theorem choose2 (m : ℕ) (h : 5 ≤ m) : 2*m ≤ m.choose 2 := by
  rw [Nat.choose_two_right]
  have := Nat.mul_le_mul_left m (show 4 ≤ m-1 by omega)
  omega

private theorem choose3 (m : ℕ) (h : 6 ≤ m) : 3*m ≤ m.choose 3 := by
  induction m, h using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [Nat.choose_succ_succ _ 2,show Nat.succ 2 = 3 by rfl]
    have := choose2 m (by omega)
    omega

variable {α : Type} [DecidableEq α]

theorem roman (s : Finset α) (hs : 10 ≤ s.card) (a : ℤ) (F : MatrixCounts α)
    (ok : Free s a F) : ((s.card:ℤ)-3)*gain s F + cols s F ≤ budget s a := by
  have up : ∑ t ∈ s.powersetCard 3, cols t F ≤ ∑ _t ∈ s.powersetCard 3, (3*a+1) :=
    sum_le_sum ok.2
  rw [exchange,sum_const,nsmul_eq_mul,card_powersetCard,mul_comm _ (3*a+1)] at up
  apply le_trans _ up
  unfold gain cols
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro e he
  have bound : ((s.card:ℤ)-3)*(3-e.card)+1 ≤
      (((s.powersetCard 3).filter (e ⊆ ·)).card:ℤ) := by
    by_cases h : e.card ≤ 3
    · rw [extensions s e (mem_powerset.mp he) h]
      have : e.card = 0 ∨ e.card = 1 ∨ e.card = 2 ∨ e.card = 3 := by omega
      rcases this with k|k|k|k <;> rw [k]
      · simpa only [Nat.sub_zero] using (show ((s.card:ℤ)-3)*(3-↑(0:ℕ))+1 ≤
          (s.card.choose 3:ℤ) by have := choose3 s.card (by omega); omega)
      · have := choose2 (s.card-1) (by omega)
        change _ ≤ ((s.card-1).choose 2:ℤ)
        omega
      · simp only [show 3-(2:ℕ) = 1 by decide,Nat.choose_one_right]; omega
      · simp
    · have l := mul_le_mul_of_nonneg_left (show (3:ℤ) - e.card ≤ -1 by omega)
        (show 0 ≤ (s.card:ℤ)-3 by omega)
      omega
  linarith only [mul_le_mul_of_nonneg_right bound (ok.1 e)]

omit [DecidableEq α] in
/-- An integer load can be thinned to any smaller nonnegative size. -/
theorem thin {β : Type} [DecidableEq β] (s : Finset β) (f : β → ℤ)
    (hn : ∀ i ∈ s, 0 ≤ f i) (p : ℤ) (hp : 0 ≤ p) (ub : p ≤ ∑ i ∈ s, f i) :
    ∃ g : β → ℤ, (∀ i, 0 ≤ g i) ∧ (∀ i ∈ s, g i ≤ f i) ∧ ∑ i ∈ s, g i = p := by
  induction s using Finset.induction_on generalizing p with
  | empty =>
    rw [sum_empty] at ub
    exact ⟨fun _ => 0,by simp,by simp,by simp; omega⟩
  | @insert x s hx ih =>
    rw [sum_insert hx] at ub
    have fx := hn x (by simp)
    have fs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hn i (mem_insert_of_mem hi)
    have su := sum_nonneg fs
    obtain ⟨g,nn,b,h⟩ := ih fs (p-min p (f x)) (by omega) (by omega)
    let r i := if i = x then min p (f x) else g i
    refine ⟨r,?_,?_,?_⟩
    · intro i
      unfold r; split
      · omega
      · exact nn _
    · intro i hi
      rcases mem_insert.mp hi with rfl|his
      · simp [r]
      · simpa [r, show i ≠ x by rintro rfl; contradiction] using b i his
    · have eq : ∑ i ∈ s, r i = ∑ i ∈ s, g i := by
        apply sum_congr rfl
        intro i hi
        simp [r, show i ≠ x by rintro rfl; contradiction]
      rw [sum_insert hx,eq,h]
      simp [r]

end Atlas213
