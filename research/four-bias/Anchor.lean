import Equality

namespace FourBias
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : Finset ι → Bool}

/-- Count an opposite failure and each failed pair through this coordinate. -/
def marks (f : Finset ι → Bool) (i : ι) : ℤ :=
  (∑ j, if i ≠ j ∧ f {i,j} = false then (1:ℤ) else 0) +
    if f (univ.erase i) = false then 1 else 0

/-- Four times the local cost. Each level-k term contributes 12/k times
its slack to each of its k coordinates. -/
def load (w : Finset ι → ℤ) (i : ι) : ℤ :=
  ∑ s, if i ∈ s then (12 / (s.card : ℤ)) * slack w s else 0

theorem loads {w : Finset ι → ℤ} (d : ∀ s, 4 < s.card → w s = 0)
    (n : Fintype.card ι = 9) : ∑ i, load w i = 12 * ∑ s, slack w s := by
  unfold load
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro s _
  rw [← sum_filter, show univ.filter (· ∈ s) = s by ext; simp, sum_const,nsmul_eq_mul]
  by_cases a : s.card = 0
  · obtain rfl := card_eq_zero.mp a
    norm_num [slack,K,eps,n]; ring
  by_cases b : 4 < s.card
  · simp [slack,d s b,show s ≠ ∅ by intro t; simp [t] at b,show s.card ≠ 4 by omega]
  have cases : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 4 := by omega
  rcases cases with k|k|k|k <;> norm_num [k] <;> ring

set_option maxHeartbeats 800000

/-- The exhaustive search only needs a coordinate with no defects and
local cost at most 12 times the total budget divided by the guaranteed
number of clean coordinates. The bound is valid for every support size. -/
theorem anchor (h : Full f) (p : Degree 4 f) (n : Fintype.card ι = 9)
    {w : Finset ι → ℤ} (d : ∀ s, 4 < s.card → w s = 0)
    (e : ∀ x, g f x = ∑ t, w t * chi t x) :
    ∃ i, marks f i = 0 ∧
      (9 - ∑ j, marks f j) * load w i ≤
        12 * (4 * count f - 72 - 4*pairs f - 2*w ∅ * (w ∅ + 1)) := by
  have m (i : ι) : 0 ≤ marks f i := by
    refine add_nonneg (sum_nonneg fun _ _ => ?_) ?_ <;> split <;> decide
  have up : ∑ j, marks f j ≤ defects f := by
    simp only [marks,defects,sum_add_distrib]
    have : 0 ≤ ∑ i, if f (univ.erase i) = false then (1:ℤ) else 0 :=
      sum_nonneg fun _ _ => by split <;> decide
    omega
  obtain ⟨b,s,t⟩ := nine h p n
  have pos : 0 < 9 - ∑ j, marks f j := by omega
  have nz : ∃ i, marks f i = 0 := by
    by_contra! bad
    have q := sum_le_sum (s:=univ) (fun i _ => show (1:ℤ) ≤ marks f i by
      have := m i; have := bad i; omega)
    simp only [sum_const,card_univ,n,nsmul_eq_mul] at q
    omega
  obtain ⟨x,hx⟩ := nz
  obtain ⟨i,hi,least⟩ := exists_min_image (univ.filter fun j => marks f j = 0)
    (load w) ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  refine ⟨i,(mem_filter.mp hi).2,?_⟩
  have nn (j : ι) : 0 ≤ load w j := by
    apply sum_nonneg
    intro y _
    split
    · exact mul_nonneg (Int.ediv_nonneg (by decide) (Int.natCast_nonneg _)) (zeroShape d n y).1
    · exact le_rfl
  have pt (j : ι) (_ : j ∈ (univ : Finset ι)) :
      (1 - marks f j) * load w i ≤ load w j := by
    by_cases z : marks f j = 0
    · simpa [z] using least j (mem_filter.mpr ⟨mem_univ _,z⟩)
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by have := m j; omega) (nn i)) (nn j)
  have r := sum_le_sum pt
  rw [← sum_mul,sum_sub_distrib,sum_const,card_univ,n,loads d n,ledger h e d n b] at r
  simpa using r

#print axioms anchor
end FourBias
