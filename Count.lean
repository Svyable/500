module
public import Slice
@[expose] public section
open Finset
namespace Piles.Slice
variable {k : ℕ} {w X Y : Idx k → ℤ} {S B T : ℤ}

/-- Compress the gaps into bins of width k. Every bin contains at most B+T lines. -/
theorem bin_count (hk : 0 < k) (g : ℤ → ℤ) (u : Finset ℤ)
    (hn : ∀ y, 0 ≤ g y) (hb : 0 < B+T)
    (step : ∀ y ∈ u, ∀ z ∈ u, y+B+T ≤ z → g y+k ≤ g z) :
    (k:ℤ)^2*u.card - (B+T)*k*(tri k+k) ≤ ∑ y ∈ u, g y := by
  classical
  let small := fun y : ℤ => g y / k < k
  let f : ℤ → Fin k := fun y => if h : small y then
    ⟨(g y / k).toNat,by unfold small at h; omega⟩ else ⟨0,hk⟩
  let fee := fun i : Fin k => (k:ℤ)*(k-i.val)
  have kp : 0 < (k:ℤ) := by omega
  have hq (y : ℤ) := Int.ediv_nonneg (hn y) kp.le
  have eq (y : ℤ) (hy : small y) : ((f y).val:ℤ) = g y / k := by
    simp [f,hy,Int.toNat_of_nonneg (hq y)]
  have bins (i : Fin k) :
      (((u.filter small).filter (fun y => f y = i)).card:ℤ) ≤ B+T := by
    let s := (u.filter small).filter (fun y => f y = i)
    rcases s.eq_empty_or_nonempty with h|h
    · change (s.card:ℤ) ≤ _
      rw [h,card_empty]; omega
    let a := s.min' h
    have ha : a ∈ s := min'_mem _ _
    have sub : s ⊆ Ico a (a+(B+T)) := by
      intro y hy
      refine mem_Ico.mpr ⟨min'_le _ _ hy,?_⟩
      by_contra! bad
      obtain ⟨ha',fa⟩ := mem_filter.mp ha
      obtain ⟨hy',fy⟩ := mem_filter.mp hy
      have hstep := step a (mem_filter.mp ha').1 y (mem_filter.mp hy').1 (by omega)
      have e : g a / k = g y / k := by
        rw [← eq a (mem_filter.mp ha').2,← eq y (mem_filter.mp hy').2,fa,fy]
      have hv := Int.emod_add_mul_ediv (g a) k
      have hw := Int.emod_add_mul_ediv (g y) k
      rw [e] at hv
      have := Int.emod_nonneg (g a) kp.ne'
      have := Int.emod_lt_of_pos (g y) kp
      omega
    have bound := card_le_card sub
    have := length a (a+(B+T)) (by omega)
    change (s.card:ℤ) ≤ _
    omega
  have aux (y) (_ : y ∈ u) : (k:ℤ)^2 - g y ≤
      ∑ i : Fin k, if small y ∧ f y = i then fee i else 0 := by
    by_cases hy : small y
    · simp only [hy,true_and,Finset.sum_ite_eq,mem_univ,↓reduceIte,fee,eq y hy]
      linarith only [Int.emod_nonneg (g y) kp.ne',Int.emod_add_mul_ediv (g y) k]
    · simp only [hy,false_and,↓reduceIte,sum_const_zero]
      have h : (k:ℤ) ≤ g y / k := le_of_not_gt hy
      linarith only [mul_le_mul_of_nonneg_left h kp.le,Int.emod_nonneg (g y) kp.ne',
        Int.emod_add_mul_ediv (g y) k]
  have h := sum_le_sum aux
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sum_comm] at h
  have hi (i : Fin k) (_ : i ∈ univ) :
      (∑ y ∈ u, if small y ∧ f y = i then fee i else 0) ≤ (B+T)*fee i := by
    rw [← sum_filter,← filter_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (bins i) (by unfold fee; exact mul_nonneg kp.le (by omega))
  have ht := h.trans (sum_le_sum hi)
  rw [← mul_sum] at ht
  have hfee : ∑ i, fee i = (k:ℤ)*(tri k+k) := by
    unfold fee
    rw [← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    change (k:ℤ)*((k:ℤ)*k-tri k : ℤ) = _
    have he : (k:ℤ)*k-tri k = tri k+k := by linarith only [twice hk]
    rw [he]
  rw [hfee] at ht
  linarith only [ht]

#print axioms bin_count
end Piles.Slice
