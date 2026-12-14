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

private theorem uniform_calc (m t z k p : ℤ) (hm : 6 ≤ m) (ht : 0 ≤ t)
    (hk : k = 0 ∨ k = 1) (hn : 0 < z)
    (hz : z = 2*t + m*k)
    (hf : 2*p = 2*(m-1)*t + m*k*(m*k-1)) : m/2 + 2*z ≤ p + 3 := by
  have d : 2*(m/2) ≤ m := by omega
  rcases hk with rfl|rfl
  · have h := mul_nonneg (show 0 ≤ m-3 by omega) (show 0 ≤ t-1 by omega)
    nlinarith only [h,hm,hz,hf,d]
  · have h := mul_nonneg (show 0 ≤ m-3 by omega) ht
    nlinarith only [h,hm,hz,hf,d,mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ m by omega)]

private theorem uniform (s : Finset α) (hs : 6 ≤ s.card)
    (v : α → ℤ) (hv : ∀ i, 0 ≤ v i) (nz : ∃ i ∈ s, 0 < v i)
    (same : ¬ mixed s (fun i => v i % 2)) :
    (s.card:ℤ)/2 + 2*(∑ i ∈ s, v i) ≤ pairs s (shift v) + 3 := by
  obtain ⟨x,hx,hp⟩ := nz
  have eq (j) (hj : j ∈ s) : v j % 2 = v x % 2 :=
    Classical.byContradiction (fun h => same ⟨j,hj,x,hx,h⟩)
  have eq' := sum_eq_card_nsmul eq
  rw [nsmul_eq_mul] at eq'
  have iden : ∑ i ∈ s, v i = 2*(∑ i ∈ s, v i / 2) + ∑ i ∈ s, v i % 2 := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by omega)
  have t (i) : 0 ≤ v i / 2 := by have := hv i; omega
  have f := shift_sum s v
  rw [eq'] at f iden
  have nz' := single_le_sum (f := v) (fun i _ => hv i) hx
  exact uniform_calc _ _ _ _ _ (by omega) (sum_nonneg (fun i _ => t i))
    (by omega) (hp.trans_le nz') iden f

/-- Floor half of the two vertex charges onto each pair. Every triple
of mixed parity now has a stricter cap, which kills the matching surplus. -/
theorem charged (s : Finset α) (hs : 6 ≤ s.card)
    (f : Finset α → ℤ) (v : α → ℤ) (hv : ∀ i, 0 ≤ v i)
    (cap : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → i ≠ k → j ≠ k →
      f {i,j} + f {i,k} + f {j,k} + v i + v j + v k ≤ 1) :
    pairs s f + 2 * (∑ i ∈ s, v i) ≤ (s.card:ℤ)/2 ∧
    ((∃ i ∈ s, 0 < v i) → pairs s f + 2 * (∑ i ∈ s, v i) ≤ 3) := by
  let g := fun e => f e + shift v e
  let u := fun i => v i % 2
  have h : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → i ≠ k → j ≠ k →
      g {i,j} + g {i,k} + g {j,k} + cut u i j k ≤ 1 := by
    intro i hi j hj k hk ij ik jk
    have p := cap i hi j hj k hk ij ik jk
    dsimp only [g,cut,u]
    rw [shift2 v ij,shift2 v ik,shift2 v jk]
    split <;> omega
  obtain ⟨plain,strict⟩ := triangle g u s (by omega) h
  have eq : pairs s g = pairs s f + pairs s (shift v) := by simp [pairs,g,sum_add_distrib]
  by_cases nz : ∃ i ∈ s, 0 < v i
  · have l : pairs s f + 2 * (∑ i ∈ s, v i) ≤ 3 := by
      by_cases mix : mixed s u
      · have := strict mix
        have := shift_pay s (by omega) v hv
        omega
      · have := uniform s hs v hv nz mix
        omega
    exact ⟨by omega,fun _ => l⟩
  · have z : ∑ i ∈ s, v i = 0 := by
      apply sum_eq_zero
      intro i hi
      exact le_antisymm (le_of_not_gt (fun ht => nz ⟨i,hi,ht⟩)) (hv i)
    have t : 0 ≤ pairs s (shift v) := sum_nonneg (fun e _ =>
      Int.ediv_nonneg (sum_nonneg (fun i _ => hv i)) (by decide))
    exact ⟨by omega,fun t => (nz t).elim⟩

end Atlas213
