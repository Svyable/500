import Triangle

open Finset
namespace Atlas213
variable {α : Type} [DecidableEq α]

def shift (v : α → ℤ) (e : Finset α) : ℤ := (∑ i ∈ e, v i) / 2

private theorem shift2 (v : α → ℤ) {i j : α} (ne : i ≠ j) :
    shift v {i,j} = (v i + v j)/2 := by simp [shift, ne]

private theorem shift_sum (s : Finset α) (v : α → ℤ) :
    2 * pairs s (shift v) =
      2*((s.card:ℤ)-1)*(∑ i ∈ s, v i / 2) +
      (∑ i ∈ s, v i % 2) * ((∑ i ∈ s, v i % 2)-1) := by
  induction s using Finset.induction_on with
  | empty =>
    have e : powersetCard 2 (∅ : Finset α) = ∅ := by rw [powersetCard_eq_empty]; simp
    simp [pairs,e]
  | @insert x s hx ih =>
    have step : ∑ j ∈ s, shift v {x,j} =
        ∑ j ∈ s, (v x / 2 + v j / 2 + v x % 2 * (v j % 2)) := by
      apply sum_congr rfl
      intro j hj
      rw [shift2 v (show x ≠ j by rintro rfl; contradiction)]
      rcases show v x % 2 = 0 ∨ v x % 2 = 1 by omega with h|h <;> rw [h] <;> omega
    rw [pairs_insert hx,step,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
        ← mul_sum,card_insert_of_notMem hx,sum_insert hx,sum_insert hx,mul_add,ih]
    push_cast
    have e : v x % 2 * (v x % 2) = v x % 2 := by
      rcases show v x % 2 = 0 ∨ v x % 2 = 1 by omega with h|h <;> rw [h] <;> decide
    nlinarith only [e]

theorem shift_pay (s : Finset α) (hs : 5 ≤ s.card) (v : α → ℤ) (hv : ∀ i, 0 ≤ v i) :
    2 * (∑ i ∈ s, v i) ≤ pairs s (shift v) + 3 := by
  have iden : ∑ i ∈ s, v i = 2*(∑ i ∈ s, v i / 2) + ∑ i ∈ s, v i % 2 := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by omega)
  have t : (0:ℤ) ≤ ∑ i ∈ s, v i / 2 := sum_nonneg (fun i _ => by have := hv i; omega)
  have h := mul_nonneg (show 0 ≤ (s.card:ℤ)-5 by omega) t
  have sq : 0 ≤ ((∑ i ∈ s, v i % 2)-2)*((∑ i ∈ s, v i % 2)-3) := by
    by_cases l : (∑ i ∈ s, v i % 2) ≤ 2
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  linarith only [shift_sum s v,iden,t,h,sq]

/-- One positive vertex charge eliminates the entire matching surplus.
The remaining vertex charges cost at most five pairs in total. -/
theorem charged (s : Finset α) (hs : 5 ≤ s.card)
    (f : Finset α → ℤ) (v : α → ℤ) (hv : ∀ i, 0 ≤ v i)
    (cap : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → i ≠ k → j ≠ k →
      f {i,j} + f {i,k} + f {j,k} + v i + v j + v k ≤ 1) :
    pairs s f + 2 * (∑ i ∈ s, v i) ≤ max ((s.card:ℤ)/2) 5 ∧
    ((∃ i ∈ s, 0 < v i) → pairs s f + 2 * (∑ i ∈ s, v i) ≤ 5) := by
  by_cases h : ∃ i ∈ s, 0 < v i
  · obtain ⟨x,hx,hv'⟩ := h
    let m := fun i => if i = x then (1:ℤ) else 0
    let u := fun i => v i - m i
    have hu (i) : 0 ≤ u i := by
      dsimp [u,m]
      split
      · subst i; omega
      · simpa using hv i
    let g := fun e => f e + shift u e
    have hh : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → i ≠ k → j ≠ k →
        g {i,j} + g {i,k} + g {j,k} + m i + m j + m k ≤ 1 := by
      intro i hi j hj k hk ij ik jk
      have p := cap i hi j hj k hk ij ik jk
      dsimp only [g]
      rw [shift2 u ij,shift2 u ik,shift2 u jk]
      dsimp only [u]
      omega
    have mm (i) : 0 ≤ m i := by unfold m; split <;> decide
    have c := (triangle g m mm s (by omega) hh).2 ⟨x,hx,by simp [m]⟩
    have eq : pairs s g = pairs s f + pairs s (shift u) := by simp [pairs,g,sum_add_distrib]
    have us : ∑ i ∈ s, u i = (∑ i ∈ s, v i)-1 := by simp [u,m,sum_sub_distrib,hx]
    have := shift_pay s hs u hu
    constructor
    · exact le_trans (by omega : pairs s f + 2 * (∑ i ∈ s, v i) ≤ 5) (le_max_right _ _)
    · intro _; omega
  · have e : ∑ i ∈ s, v i = 0 := by
      apply sum_eq_zero
      intro i hi
      have := hv i
      exact le_antisymm (le_of_not_gt (fun l => h ⟨i,hi,l⟩)) this
    have := (triangle f v hv s (by omega) cap).1
    exact ⟨le_trans (by omega : pairs s f + 2 * (∑ i ∈ s, v i) ≤ (s.card:ℤ)/2)
      (le_max_left _ _), fun t => (h t).elim⟩

end Atlas213
