import Fourth
namespace FourBias
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : Finset ι → Bool} {w : Finset ι → ℤ}

def slack (w : Finset ι → ℤ) (s : Finset ι) : ℤ :=
  2*w s ^ 2 + 4*(if s.card = 4 ∧ w s ≠ 0 then 1 else 0) -
  (4*w s - w s * K s - w s * eps s +
    (if s = ∅ then 2*(w ∅ ^ 2 + 3*w ∅) else 0) +
    4*(if s.card = 4 then w s else 0))

theorem zeroShape (d : ∀ s, 4 < s.card → w s = 0) (n : Fintype.card ι = 9)
    (s : Finset ι) :
    0 ≤ slack w s ∧ (slack w s = 0 →
      (s.card = 1 ∨ s.card = 2 → w s = -1 ∨ w s = 0) ∧
      (s.card = 3 → w s = 0 ∨ w s = 1) ∧
      (s.card = 4 → w s = 0 ∨ w s = 1 ∨ w s = 2)) := by
  by_cases u : s = ∅
  · subst s; norm_num [slack,K,eps,n]; linarith
  by_cases t : 4 < s.card
  · simp [slack,d s t,u]
  have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr u)
  have int (a : ℤ) : 0 ≤ 2*a^2+2*a ∧ (2*a^2+2*a=0 → a = -1 ∨ a=0) := by
    rcases le_or_gt 0 a with l|l
    · constructor
      · nlinarith
      · intro eq; right; nlinarith
    · have : a ≤ -1 := by omega
      constructor
      · nlinarith
      · intro eq; left; nlinarith
  have cases : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 4 := by omega
  rcases cases with z|z|z|z <;> norm_num [slack,K,eps,n,z,u]
  · obtain ⟨a,b⟩ := int (w s); exact ⟨by linarith,fun g => b (by linarith)⟩
  · obtain ⟨a,b⟩ := int (w s); exact ⟨by linarith,fun g => b (by linarith)⟩
  · obtain ⟨a,b⟩ := int (w s-1)
    exact ⟨by linarith,fun h => by specialize b (by linarith); omega⟩
  · by_cases h : w s = 0
    · simp [h]
    simp only [h,ite_false]
    obtain ⟨a,b⟩ := int (w s-2)
    exact ⟨by linarith,fun g => by specialize b (by linarith); omega⟩

theorem ledger (h : Full f) (e : ∀ x, g f x = ∑ t, w t * chi t x)
    (d : ∀ t, 4 < t.card → w t = 0) (n : Fintype.card ι = 9) (b : f univ = false) :
    ∑ s, slack w s = 4 * count f - 72 - 4*pairs f - 2*w ∅ * (w ∅ + 1) := by
  have c : count f = ∑ s, if s.card = 4 ∧ w s ≠ 0 then 1 else 0 := by
    apply sum_congr rfl
    intro s _
    by_cases k : s.card = 4
    · rw [top_eq e d s k]
    · simp [k]
  simp only [slack,sum_add_distrib,sum_sub_distrib,← mul_sum,firstMoment h e,atZero h e,atTop e,
    sum_ite_eq',mem_univ,ite_true,energy e,fourthSum h e d n b,← c]
  rw [n,b]
  norm_num
  ring

def oddTerm (w : Finset ι → ℤ) (s : Finset ι) := if s.card = 3 then w s else 0

theorem odds (h : Full f) (e : ∀ x, g f x = ∑ t, w t * chi t x)
    (d : ∀ t, 4 < t.card → w t = 0) (n : Fintype.card ι = 9) (b : f univ = false) :
    ∑ s, oddTerm w s = 2 * ∑ i, if f (univ.erase i) = false then (1:ℤ) else 0 := by
  have eq (s : Finset ι) :
      8*oddTerm w s = 7*w s - 7*(w s * eps s) - w s * K s + w s * (eps s * K s) := by
    by_cases t : 4 < s.card
    · simp [oddTerm,d s t]
    have cases : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 4 := by omega
    rcases cases with z|z|z|z|z <;> norm_num [oddTerm,K,eps,n,z] <;> ring
  have r := sum_congr (s₁:=univ) rfl (fun s _ => eq s)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,atZero h e,atTop e,firstMoment h e,
    oppMoment e,b,Bool.false_eq_true,ite_false] at r
  linarith

set_option maxHeartbeats 800000

theorem evenSpectrum (h : Full f) (e : ∀ x, g f x = ∑ t, w t * chi t x)
    (d : ∀ t, 4 < t.card → w t = 0) (n : Fintype.card ι = 9) (b : f univ = false)
    (q : count f ≤ 18) :
    pairs f = 0 ∧ w ∅ = -1 ∧
    (∀ s, s ≠ ∅ → w s ≠ 0 → (s.card = 2 ∧ w s = -1) ∨
      (s.card = 4 ∧ (w s = 1 ∨ w s = 2))) := by
  have eq := ledger h e d n b
  have pn : 0 ≤ pairs f := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> decide
  have zn : 0 ≤ w ∅ * (w ∅+1) := by
    rcases le_or_gt 0 (w ∅) with a|a
    · exact mul_nonneg a (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have nn := fun s (_ : s ∈ (univ : Finset (Finset ι))) => (zeroShape d n s).1
  have tot := sum_nonneg nn
  have pf : pairs f = 0 := by linarith
  have sz : ∑ s, slack w s = 0 := by linarith
  have shape (s) := (zeroShape d n s).2 ((sum_eq_zero_iff_of_nonneg nn).mp sz s (mem_univ s))
  have v := identity h e d
  dsimp only at v
  rw [n,b] at v
  norm_num [defects,show (∑ i, ∑ j, if i ≠ j ∧ f {i,j} = false then (1:ℤ) else 0) = pairs f from rfl] at v
  have pf2 := pf
  norm_num [pairs] at pf2
  rw [pf2] at v
  have od := odds h e d n b
  have bound : w ∅ ≤ 0 := by
    by_contra! a
    have : 1 ≤ w ∅ := by omega
    nlinarith
  have no (i : ι) : f (univ.erase i) = true := by
    by_contra! a
    have test (s : Finset ι) :
        w s * chi s (univ.erase i) - w s * chi s {i} ≤
        4 * oddTerm w s - (w s - w s * eps s) := by
      rw [penult]
      by_cases r : 4 < s.card
      · simp [d s r,oddTerm]
      have cases : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 4 := by omega
      have ch : chi s {i} = 1 ∨ chi s {i} = -1 := by
        rw [chi,prod_singleton,sign]; split <;> simp
      have a1 := shape s
      rcases ch with c|c <;> rcases cases with z|z|z|z|z <;>
        norm_num [c,eps,z,oddTerm] at a1 ⊢ <;> omega
    have r := sum_le_sum (s:=univ) (fun s _ => test s)
    simp only [sum_sub_distrib,← mul_sum,← e,atZero h e,atTop e,od] at r
    norm_num [g,h.2,a,b] at r
    omega
  simp [no] at od v
  have nonneg (s : Finset ι) (_ : s ∈ (univ : Finset (Finset ι))) : 0 ≤ oddTerm w s := by
    unfold oddTerm
    split
    · have := (shape s).2.1 (by assumption); omega
    · exact le_rfl
  have three (s : Finset ι) (k : s.card = 3) : w s = 0 := by
    simpa [oddTerm,k] using (sum_eq_zero_iff_of_nonneg nonneg).mp od s (mem_univ s)
  have test (s : Finset ι) (_ : s ∈ (univ : Finset (Finset ι))) :
      w s ≤ w s * eps s := by
    by_cases r : 4 < s.card
    · simp [d s r]
    have cases : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 4 := by omega
    rcases cases with z|z|z|z|z <;> norm_num [eps,z]
    · have := (shape s).1 (.inl z); omega
    · rw [three s z]
  have equal := (sum_eq_sum_iff_of_le test).mp (by rw [atZero h e,atTop e,b]; decide)
  refine ⟨pf,by omega,?_⟩
  intro s ne u
  have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ne)
  have up : s.card ≤ 4 := by by_contra! r; exact u (d s r)
  have cases : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 4 := by omega
  have a := equal s (mem_univ s)
  have r := shape s
  rcases cases with z|z|z|z <;> norm_num [eps,z] at a r ⊢ <;> omega
end FourBias
