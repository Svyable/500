import OddGap
namespace FourBias
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : Finset ι → Bool} {w : Finset ι → ℤ}

theorem allPairs (pf : pairs f = 0) (i j : ι) (ne : i ≠ j) : f {i,j} = true := by
  unfold pairs at pf
  have each (x y : ι) (_ : y ∈ (univ : Finset ι)) :
      0 ≤ (if x ≠ y ∧ f {x,y} = false then (1:ℤ) else 0) := by split <;> decide
  have r := (sum_eq_zero_iff_of_nonneg (fun x _ => sum_nonneg (each x))).mp pf i (mem_univ _)
  have t := (sum_eq_zero_iff_of_nonneg (each i)).mp r j (mem_univ _)
  simpa [ne] using t

theorem topCap (pf : pairs f = 0) (s : Finset ι) (k : s.card = 4) : top f s ≤ 2 := by
  let val (t : Finset ι) : ℤ := (-1:ℤ)^t.card * (if f t then 1 else 0)
  let low (m : ℕ) : ℤ := if m = 2 then 1 else if m = 1 ∨ m = 3 then -1 else 0
  have each (m) (hm : m ∈ range (s.card+1)) (t) (ht : t ∈ s.powersetCard m) :
      low m ≤ val t := by
    have sz := (mem_powersetCard.mp ht).2
    rw [mem_range,k] at hm
    by_cases a : m = 2
    · rw [a] at sz ⊢
      obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp sz
      norm_num [val,allPairs pf i j ne,sz,low]
    unfold val
    rw [sz]
    interval_cases m <;> first | contradiction | (split <;> norm_num [low])
  have r := sum_le_sum (fun m hm => sum_le_sum (each m hm))
  rw [← sum_powerset] at r
  simp only [sum_const,card_powersetCard,k,nsmul_eq_mul] at r
  have a : ∑ m ∈ range (4+1), ((4:ℕ).choose m : ℤ) * low m = -2 := by decide +kernel
  rw [a] at r
  change -(∑ t ∈ s.powerset, val t) ≤ 2
  omega

def row (w : Finset ι → ℤ) (i : ι) (m : ℕ) (s : Finset ι) : ℤ :=
  if i ∈ s ∧ s.card = m then w s else 0

set_option maxHeartbeats 900000

theorem rowSums (h : Full f) (e : ∀ x, g f x = ∑ t, w t * chi t x)
    (d : ∀ s, 4 < s.card → w s = 0) (n : Fintype.card ι = 9) (pf : pairs f = 0)
    (odd : ∀ s, s.card = 1 ∨ s.card = 3 → w s = 0) (i : ι) :
    (∑ s, row w i 2 s) = -4 ∧ (∑ s, row w i 4 s) = 12 := by
  have step (j : ι) : (∑ s, w s * chi s {i} * chi s {j}) =
      (if i = j then (16:ℤ) else 0) - 8 := by
    have val (s : Finset ι) : chi s (two i j) = chi s {i} * chi s {j} := by
      by_cases t : i = j
      · subst j
        simp only [two,ite_true,chi,prod_empty,prod_singleton,sign]
        split <;> norm_num
      simp only [two,ite_eq_right t,chi,prod_insert (show i ∉ ({j} : Finset ι) by simpa),
        prod_singleton]
    have a := e (two i j)
    simp only [val,← mul_assoc] at a
    rw [← a,g,two]
    by_cases t : i = j
    · norm_num [t,h.1]
    norm_num [t,allPairs pf i j t]
  have v := sum_congr (s₁:=univ) rfl (fun j _ => step j)
  rw [sum_comm] at v
  simp only [← mul_sum,oneSum,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,sum_const,
    card_univ,n,nsmul_eq_mul] at v
  have faces (s : Finset ι) :
      w s - w s * chi s {i} = 2 * row w i 2 s + 2 * row w i 4 s ∧
      w s * K s - w s * chi s {i} * K s = 10 * row w i 2 s + 2 * row w i 4 s := by
    by_cases a : i ∈ s
    · have pos := card_pos.mpr (show s.Nonempty from ⟨i,a⟩)
      by_cases z : w s = 0
      · simp [row,z]
      have l : s.card ≤ 4 := by by_contra! r; exact z (d s r)
      have u : ¬(s.card = 1 ∨ s.card = 3) := fun r => z (odd s r)
      rcases show s.card = 2 ∨ s.card = 4 by omega with q|q <;>
        constructor <;> simp only [row,chi,prod_singleton,sign,K,n,q] <;> norm_num [a] <;> ring
    simp only [row,chi,prod_singleton,sign,ite_eq_right a]
    simp [a]
  have a := sum_congr (s₁:=univ) rfl (fun s _ => (faces s).1)
  have c := sum_congr (s₁:=univ) rfl (fun s _ => (faces s).2)
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,atZero h e,← e,firstMoment h e,n,v] at a c
  norm_num [g,h.2] at a c
  constructor <;> linarith

end FourBias
