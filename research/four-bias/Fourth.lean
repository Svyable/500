import Walsh
namespace FourBias
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The number of ordered pairs of different coordinates that give zero. -/
def pairs (f : Finset ι → Bool) : ℤ :=
  ∑ i, ∑ j, if i ≠ j ∧ f {i,j} = false then 1 else 0

/-- Minus the fourth mixed difference at zero on s, for s of size four. -/
def top (f : Finset ι → Bool) (s : Finset ι) : ℤ :=
  -∑ x ∈ s.powerset, (-1 : ℤ)^x.card * (if f x then 1 else 0)

def count (f : Finset ι → Bool) : ℤ :=
  ∑ s, if s.card = 4 ∧ top f s ≠ 0 then 1 else 0

variable {f : Finset ι → Bool} {w : Finset ι → ℤ}

omit [Fintype ι] in
theorem alternating (s t : Finset ι) :
    ∑ x ∈ s.powerset, (-1 : ℤ)^x.card * chi t x =
    if s ⊆ t then (2:ℤ)^s.card else 0 := by
  simpa only [swap t] using mono s t

theorem top_eq (e : ∀ x, g f x = ∑ t, w t * chi t x)
    (d : ∀ t, 4 < t.card → w t = 0) (s : Finset ι) (k : s.card = 4) :
    top f s = w s := by
  have a : ∑ x ∈ s.powerset, (-1:ℤ)^x.card * g f x = 16 * top f s := by
    have z := alternating s ∅
    have l : ¬ s ⊆ ∅ := by simp; intro r; simp [r] at k
    rw [ite_eq_right l] at z
    have eq (x : Finset ι) : (-1:ℤ)^x.card * g f x =
        8*((-1:ℤ)^x.card * chi ∅ x) -
          16*((-1:ℤ)^x.card * (if f x then 1 else 0)) := by
      rw [swap,show chi x ∅ = 1 by simp [chi]]
      unfold g
      split <;> ring
    simp only [eq,sum_sub_distrib,← mul_sum,z,top]
    ring
  have r (x : Finset ι) : (-1:ℤ)^x.card * g f x =
      ∑ t, w t * ((-1:ℤ)^x.card * chi t x) := by
    rw [e,mul_sum]
    apply sum_congr rfl
    intros
    ring
  simp only [r] at a
  rw [sum_comm] at a
  simp only [← mul_sum,alternating] at a
  rw [sum_eq_single s] at a
  · rw [ite_eq_left (Subset.refl _),k] at a
    linarith
  · intro t _ ne
    split
    · rename_i h
      have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h,Ne.symm ne⟩)
      rw [d t (by omega),zero_mul]
    · ring
  · simp

theorem fourthSum (h : Full f) (e : ∀ x, g f x = ∑ t, w t * chi t x)
    (d : ∀ t, 4 < t.card → w t = 0) (n : Fintype.card ι = 9) (b : f univ = false) :
    (∑ s, if s.card = 4 then w s else 0) = 26 - w ∅ + pairs f := by
  have eq (s : Finset ι) :
      w s * K s ^ 2 - 10 * (w s * K s) + 23 * w s + 2 * (w s * eps s) =
      16 * (if s = ∅ then w ∅ else 0) + 16 * (if s.card = 4 then w s else 0) := by
    by_cases u : s = ∅
    · subst s
      norm_num [K,eps,n]
      ring
    rw [ite_eq_right u]
    by_cases t : 4 < s.card
    · simp [d s t]
    have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr u)
    have cases : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 4 := by omega
    rcases cases with z|z|z|z <;> norm_num [K,eps,n,z] <;> ring
  have v := sum_congr (s₁ := univ) rfl (fun s _ => eq s)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,secondMoment h e,
    firstMoment h e,atZero h e,atTop e,sum_ite_eq',mem_univ,ite_true] at v
  rw [n,b] at v
  norm_num at v
  norm_num [pairs]
  linarith only [v]

theorem sparse (h : Full f) (e : ∀ x, g f x = ∑ t, w t * chi t x)
    (d : ∀ t, 4 < t.card → w t = 0) (n : Fintype.card ι = 9) (b : f univ = false) :
    36 + 2*pairs f + w ∅ * (w ∅ + 1) ≤ 2 * count f := by
  have q (v : ℤ) : v ≤ v^2 ∧ -v ≤ v^2 := by
    rcases le_or_gt 0 v with l|l
    · by_cases a : v = 0
      · simp [a]
      have : 1 ≤ v := by omega
      constructor <;> nlinarith
    · have : v ≤ -1 := by omega
      constructor <;> nlinarith
  have eq (s : Finset ι) : 4*w s - w s * K s - w s * eps s +
      (if s = ∅ then 2*(w ∅ ^ 2 + 3*w ∅) else 0) +
      4*(if s.card = 4 then w s else 0) ≤
      2*w s ^ 2 + 4*(if s.card = 4 ∧ top f s ≠ 0 then 1 else 0) := by
    by_cases u : s = ∅
    · subst s
      norm_num [K,eps,n]
      exact le_of_eq (by ring)
    rw [ite_eq_right u]
    by_cases t : 4 < s.card
    · simp [d s t,show s.card ≠ 4 by omega]
    by_cases k : s.card = 4
    · rw [top_eq e d s k]
      by_cases j : w s = 0
      · simp [j]
      norm_num [n,K,eps,k,j]
      rcases le_or_gt (w s) 1 with a|a
      · nlinarith
      · have : 2 ≤ w s := by omega
        nlinarith
    have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr u)
    have cases : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
    rcases cases with z|z|z <;> norm_num [K,eps,n,z] <;> linarith only [(q (w s)).1,(q (w s)).2]
  have v := sum_le_sum (s := univ) (fun s _ => eq s)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,firstMoment h e,atZero h e,atTop e,
    sum_ite_eq',mem_univ,ite_true,energy e,fourthSum h e d n b] at v
  rw [n,b] at v
  norm_num at v
  norm_num [count]
  linarith only [v]

/-- The two defect counts determine both the Hamming weight and the signed
quartic sum, and give an unconditional lower bound on the quartic support. -/
theorem quartic (h : Full f) (p : Degree 4 f) (n : Fintype.card ι = 9) :
    let z : ℤ := 8 - mass f / 32
    (∑ s, if s.card = 4 then top f s else 0) = 26 - z + pairs f ∧
    36 + 2*pairs f + z*(z+1) ≤ 2 * count f ∧ 18 ≤ count f := by
  obtain ⟨w,d,e⟩ := spectrum p
  have b := (nine h p n).1
  have a := total e
  rw [n] at a
  norm_num at a
  dsimp only
  rw [show 8 - mass f / 32 = w ∅ by omega]
  have t := sparse h e d n b
  refine ⟨?_,t,?_⟩
  · rw [← fourthSum h e d n b]
    apply sum_congr rfl
    intro s _
    split
    · exact top_eq e d s (by assumption)
    · rfl
  · have pos : 0 ≤ pairs f := sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => by split <;> decide
    have u : 0 ≤ w ∅ * (w ∅ + 1) := by
      rcases le_or_gt 0 (w ∅) with l|l
      · exact mul_nonneg l (by omega)
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    omega

#print axioms quartic
end FourBias
